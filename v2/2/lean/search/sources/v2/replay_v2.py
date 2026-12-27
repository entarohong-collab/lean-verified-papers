"""Exact-rational certificate replay for finite-depth, ray-closed, and Farkas-sharp criteria.
Zero external dependencies; pure Python standard library (fractions.Fraction)."""
from fractions import Fraction as F


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def num(t):
    check(type(t) in (int, str, F), "expected integer or rational string")
    return F(t)


def vec(xs, n):
    check(type(xs) in (tuple, list) and len(xs) == n, "vector dimensions")
    return tuple(map(num, xs))


def read_problem(problem):
    """Read linear or multi-output (optionally affine) system.
    Returns (steps, outputs, initial_or_None)."""
    A = problem["steps"]
    check(type(A) == list and len(A) > 0, "empty steps")
    if "outputs" in problem:
        outs_raw = problem["outputs"]
        check(type(outs_raw) == list and len(outs_raw) > 0, "empty outputs")
        n = len(outs_raw[0])
        outputs = [vec(g, n) for g in outs_raw]
    else:
        g = problem["output"]
        n = len(g)
        outputs = [vec(g, n)]
    check(n > 0, "zero dimension")
    check(all(type(a) == list and len(a) == n for a in A), "square matrices required")
    steps = [tuple(vec(row, n) for row in a) for a in A]

    if "affine_biases" in problem or "output_offsets" in problem:
        biases = problem.get("affine_biases", [[0] * n for _ in A])
        offsets = problem.get("output_offsets", [0 for _ in outputs])
        check(len(biases) == len(steps) and len(offsets) == len(outputs), "affine length mismatch")
        h_steps = []
        for mat, b_raw in zip(steps, biases, strict=True):
            b = vec(b_raw, n)
            rows = [mat[i] + (b[i],) for i in range(n)]
            rows.append((F(0),) * n + (F(1),))
            h_steps.append(tuple(rows))
        h_outputs = [g + (num(off),) for g, off in zip(outputs, offsets, strict=True)]
        init = vec(problem["initial"], n) + (F(1),) if "initial" in problem else None
        return h_steps, h_outputs, init

    init = vec(problem["initial"], n) if "initial" in problem else None
    return steps, outputs, init


def dot(row, x):
    return sum((a * b for a, b in zip(row, x, strict=True)), F(0))


def extend(row, a):
    return tuple(dot(row, c) for c in zip(*a, strict=True))


def pull(steps, g, w):
    check(type(w) == list and all(type(j) == int and 0 <= j < len(steps) for j in w), "invalid word")
    for j in reversed(w):
        g = extend(g, steps[j])
    return g


def vec_add(u, v):
    return tuple(a + b for a, b in zip(u, v, strict=True))


def vec_sub(u, v):
    return tuple(a - b for a, b in zip(u, v, strict=True))


def vec_scale(s, u):
    return tuple(s * a for a in u)


def replay_v2(problem, cert):
    """Independently verify any v2 certificate:
      - kind == 'witness': exact failing word for initial state -> 'REFUTED'
      - kind == 'ray_refutation': exact certified ray failing on initial state -> 'REFUTED'
      - kind == 'closed': finite-depth exact criterion (with optional Farkas sharpness check) -> 'CRITERION' / 'PROVED'
      - kind == 'closed_with_rays': exact criterion using finite words + certified Jordan/Eigen rays -> 'CRITERION_RAYS' / 'PROVED'
    """
    steps, outputs, init = read_problem(problem)
    n = len(outputs[0])
    kind = cert.get("kind")

    if kind == "witness":
        check(init is not None, "witness requires initial state")
        out_idx = cert.get("output_index", 0)
        check(type(out_idx) == int and 0 <= out_idx < len(outputs), "invalid output_index")
        v = dot(pull(steps, outputs[out_idx], cert["word"]), init)
        check(v == num(cert["value"]) and v < 0, "not a counterexample")
        return "REFUTED"

    def build_ray_row(ray_spec, certified_rows):
        rtype = ray_spec["type"]
        w = ray_spec["word"]
        src_idx = ray_spec["source_row"]
        check(type(src_idx) == int and 0 <= src_idx < len(certified_rows), "invalid ray source_row")
        u = certified_rows[src_idx]
        r = vec(ray_spec["row"], n)
        check(any(r), "zero ray row")
        if rtype == "jordan":
            uM = pull(steps, u, w)
            rM = pull(steps, r, w)
            check(uM == vec_add(u, r), "invalid Jordan ray step uM != u + r")
            check(rM == r, "invalid Jordan ray invariance rM != r")
            return r
        elif rtype == "eigen":
            lam = num(ray_spec["lambda"])
            mu = num(ray_spec["mu"])
            e = vec(ray_spec["residual"], n)
            check(lam > 0 and abs(mu) < lam, "eigenray requires lambda > |mu|")
            check(u == vec_add(r, e), "eigenray decomposition u != r + e")
            check(pull(steps, r, w) == vec_scale(lam, r), "eigenray rM != lambda*r")
            check(pull(steps, e, w) == vec_scale(mu, e), "eigenray eM != mu*e")
            return r
        else:
            raise ValueError(f"unknown ray type: {rtype}")

    if kind == "ray_refutation":
        check(init is not None, "ray_refutation requires initial state")
        word_specs = cert["word_rows"]
        rows = []
        for ws in word_specs:
            oi = ws.get("output_index", 0)
            check(0 <= oi < len(outputs), "invalid output_index")
            rows.append(pull(steps, outputs[oi], ws["word"]))
        ray_row = build_ray_row(cert["ray"], rows)
        v = dot(ray_row, init)
        check(v == num(cert["value"]) and v < 0, "ray does not refute initial state")
        return "REFUTED"

    check(kind in ("closed", "closed_with_rays"), "unsupported certificate kind")

    # Build all certified rows (word rows first, then optional asymptotic rays)
    rows = []
    word_entries = cert["word_rows"]
    check(len(word_entries) > 0, "empty word_rows")
    for ws in word_entries:
        oi = ws.get("output_index", 0)
        check(type(oi) == int and 0 <= oi < len(outputs), "invalid output_index")
        rows.append(pull(steps, outputs[oi], ws["word"]))

    # Verify every system output is nonnegatively covered by certified rows
    out_covers = cert["output_covers"]
    check(len(out_covers) == len(outputs), "missing output_covers")
    ray_specs = cert.get("rays", [])
    if kind == "closed":
        check(len(ray_specs) == 0, "closed cert must not have rays")
        check(cert["depth"] == max(len(ws["word"]) for ws in word_entries), "depth mismatch")
    else:
        check(len(ray_specs) > 0, "closed_with_rays requires at least one ray")
        for rspec in ray_specs:
            rows.append(build_ray_row(rspec, rows))

    for g, weights in zip(outputs, out_covers, strict=True):
        c = vec(weights, len(rows))
        check(min(c) >= 0, "negative output cover weight")
        check(g == extend(c, rows), "output not covered by cone")

    # Verify R A_j = C_j R with C_j >= 0
    coeffs = cert["coefficients"]
    check(len(coeffs) == len(rows), "coefficient row count mismatch")
    for row, arcs in zip(rows, coeffs, strict=True):
        check(len(arcs) == len(steps), "missing transition")
        for a, weights in zip(steps, arcs, strict=True):
            c = vec(weights, len(rows))
            check(min(c) >= 0, "negative multiplier")
            check(extend(row, a) == extend(c, rows), "false closure")

    # Verify optional Farkas sharpness certificate (proving depth D - 1 is insufficient)
    if "sharpness" in cert and cert["sharpness"] is not None:
        sh = cert["sharpness"]
        d_prev = sh["depth_insufficient"]
        check(kind == "closed" and d_prev == cert["depth"] - 1 and d_prev >= 0, "invalid sharpness depth")
        x_sh = vec(sh["witness_state"], n)
        if "affine_biases" in problem or "output_offsets" in problem:
            check(x_sh[-1] == 1, "sharpness witness must lie on affine slice u=1")
        # Check ALL words of length <= d_prev across ALL outputs are >= 0 on x_sh
        frontier = [(outputs[oi], oi) for oi in range(len(outputs))]
        for depth in range(d_prev + 1):
            for r, _ in frontier:
                check(dot(r, x_sh) >= 0, "sharpness witness fails at depth <= D-1")
            if depth < d_prev:
                frontier = [(extend(r, a), oi) for r, oi in frontier for a in steps]
        # Check failing word of length D gives strictly negative value
        fw = sh["failing_word"]
        fo = sh.get("output_index", 0)
        check(len(fw) == cert["depth"], "sharpness failing word wrong length")
        val = dot(pull(steps, outputs[fo], fw), x_sh)
        check(val == num(sh["value"]) and val < 0, "sharpness witness does not fail at depth D")

    if init is None:
        return "CRITERION" if kind == "closed" else "CRITERION_RAYS"
    check(all(dot(r, init) >= 0 for r in rows), "unsafe initial point")
    return "PROVED"
