"""Upgraded v2 exact-rational finite-criteria engine:
  1. Exact Rational Phase-I Bland Simplex for cone membership + automatic Farkas dual witness.
  2. Minimal irredundant cone pruning (removes redundant inequalities after closure).
  3. Automatic Farkas sharpness certificate proving depth D - 1 is strictly insufficient.
  4. Automatic Asymptotic Ray Discovery (Type-J Jordan rays & Type-E Dominant Eigenrays)
     closing systems with NO uniform finite depth (such as Drift and ExpDrift).
  5. Multi-output & affine system support.
  6. Exact whole-shape & tip staircase chromatic calculator + MICP non-representability verdict.
Zero external dependencies; pure Python standard library (fractions.Fraction)."""
import json
import math
from fractions import Fraction as F
from pathlib import Path
from replay_v2 import (
    check,
    dot,
    extend,
    num,
    pull,
    read_problem,
    replay_v2,
    vec_add,
    vec_scale,
    vec_sub,
)


def _int_scale_vector(v):
    """Scale a rational vector to a clean primitive integer tuple (positive multiplier)."""
    den_lcm = 1
    for x in v:
        den_lcm = math.lcm(den_lcm, x.denominator)
    ints = [int(x * den_lcm) for x in v]
    g = 0
    for val in ints:
        g = math.gcd(g, abs(val))
    if g > 1:
        ints = [val // g for val in ints]
    return tuple(F(val) for val in ints)


def _rational_sqrt(q):
    """Return exact rational sqrt(q) if q >= 0 is a square in Q, else None."""
    if q < 0:
        return None
    if q == 0:
        return F(0)
    sn = math.isqrt(q.numerator)
    sd = math.isqrt(q.denominator)
    if sn * sn == q.numerator and sd * sd == q.denominator:
        return F(sn, sd)
    return None


def exact_conic_decompose(rows, target, max_pivots=20000):
    """Exact Rational Phase-I Simplex with Bland's anti-cycling rule.
    Tests whether target in cone(rows), i.e. exists c >= 0 with sum_i c_i * rows[i] == target.

    Returns:
      (coeffs_dict, None)     if target is in cone(rows), where coeffs_dict = {i: F} with c_i > 0.
      (None, farkas_vec)      if target NOT in cone(rows), where farkas_vec satisfies
                              dot(r, farkas_vec) >= 0 for all r in rows AND dot(target, farkas_vec) < 0.
    """
    d = len(target)
    m = len(rows)
    if not any(target):
        return {}, None
    for idx, r in enumerate(rows):
        if r == target:
            return {idx: F(1)}, None
    if m == 0:
        v = _int_scale_vector(tuple(-x for x in target))
        return None, v

    # Normalize signs so b_j = s_j * target[j] >= 0
    signs = [F(-1) if target[j] < 0 else F(1) for j in range(d)]
    # Variables: c_0..c_{m-1} (cols 0..m-1), artificial a_0..a_{d-1} (cols m..m+d-1), rhs (col m+d)
    total_vars = m + d
    tab = []
    for j in range(d):
        row_j = [signs[j] * rows[i][j] for i in range(m)]
        row_j += [F(1) if k == j else F(0) for k in range(d)]
        row_j.append(signs[j] * target[j])
        tab.append(row_j)

    # Objective: minimize sum_{j=0}^{d-1} a_j.
    # Reduced cost row rc = c_obj - sum_{j} tab[j] (since initial basis is a_0..a_{d-1} with cost 1).
    rc = [F(0)] * m + [F(1)] * d + [F(0)]
    for j in range(d):
        for col in range(total_vars + 1):
            rc[col] -= tab[j][col]
    # Note: rc[total_vars] holds (-objective_value). Optimal when rc[col] >= 0 for all col < total_vars.

    basis = [m + j for j in range(d)]

    for _ in range(max_pivots):
        # Bland's rule: smallest variable index with rc[col] < 0
        enter = None
        for col in range(total_vars):
            if rc[col] < 0:
                enter = col
                break
        if enter is None:
            break

        # Minimum ratio test with Bland's tie-breaking (smallest basic variable index)
        leave_row = None
        best_ratio = None
        for j in range(d):
            a_je = tab[j][enter]
            if a_je > 0:
                ratio = tab[j][total_vars] / a_je
                if (
                    leave_row is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and basis[j] < basis[leave_row])
                ):
                    leave_row = j
                    best_ratio = ratio
        if leave_row is None:
            raise RuntimeError("Phase-I LP unbounded (impossible for nonnegative objective)")

        # Pivot on (leave_row, enter)
        piv = tab[leave_row][enter]
        tab[leave_row] = [x / piv for x in tab[leave_row]]
        for j in range(d):
            if j != leave_row and tab[j][enter] != 0:
                factor = tab[j][enter]
                tab[j] = [tab[j][c] - factor * tab[leave_row][c] for c in range(total_vars + 1)]
        if rc[enter] != 0:
            factor = rc[enter]
            rc = [rc[c] - factor * tab[leave_row][c] for c in range(total_vars + 1)]
        basis[leave_row] = enter
    else:
        raise RuntimeError("Phase-I Simplex pivot budget exceeded")

    obj_val = -rc[total_vars]
    if obj_val == 0:
        coeffs = {}
        for j in range(d):
            var = basis[j]
            val = tab[j][total_vars]
            if var < m and val > 0:
                coeffs[var] = val
        # Sanity check exact equality
        rebuilt = tuple(
            sum((c * rows[i][k] for i, c in coeffs.items()), F(0)) for k in range(d)
        )
        check(rebuilt == target, "simplex primal reconstruction mismatch")
        return coeffs, None

    # Infeasible => extract exact Farkas dual vector!
    # Dual optimal y_j = 1 - rc[m + j]; since rc[c] = c_obj[c] - y^T A_c >= 0:
    #   for c < m:  -y^T A_c >= 0  =>  y^T A_c <= 0
    #   for a_j:    1 - y_j = rc[m + j] >= 0  =>  y_j = 1 - rc[m + j]
    #   and y^T b = obj_val > 0.
    # Setting v_j = -signs[j] * y_j gives:
    #   rows[i] . v = -y^T A_i >= 0,  target . v = -y^T b = -obj_val < 0.
    y_dual = [F(1) - rc[m + j] for j in range(d)]
    v_raw = tuple(-signs[j] * y_dual[j] for j in range(d))
    v = _int_scale_vector(v_raw)
    check(all(dot(r, v) >= 0 for r in rows) and dot(target, v) < 0, "Farkas certificate check failed")
    return None, v


def _discover_asymptotic_rays(steps, rows, max_source=8):
    """Attempt to certify Type-J (Jordan) or Type-E (Dominant Eigenray) asymptotic rays
    from existing certified rows along single-step operators A_j."""
    found = []
    n = len(rows[0])
    for src_idx in range(min(len(rows), max_source)):
        u = rows[src_idx]
        for j, a in enumerate(steps):
            u1 = extend(u, a)
            # 1. Type-J Jordan ray: r = u*A - u satisfies r != 0 and r*A = r
            r_cand = vec_sub(u1, u)
            if any(r_cand) and extend(r_cand, a) == r_cand:
                found.append(
                    dict(
                        type="jordan",
                        word=[j],
                        source_row=src_idx,
                        row=[str(x) for x in r_cand],
                        vec=r_cand,
                    )
                )
                continue

            # 2. Type-E Dominant Eigenray (degree-2 Krylov): u*A^2 = s*(u*A) - p*u
            u2 = extend(u1, a)
            # Solve u2 = s*u1 - p*u (2 equations from two independent coordinates)
            pair = None
            for c1 in range(n):
                for c2 in range(c1 + 1, n):
                    det = u1[c1] * (-u[c2]) - (-u[c1]) * u1[c2]
                    if det != 0:
                        s_val = (u2[c1] * (-u[c2]) - (-u[c1]) * u2[c2]) / det
                        p_val = (u1[c1] * u2[c2] - u2[c1] * u1[c2]) / det
                        pair = (s_val, p_val)
                        break
                if pair is not None:
                    break
            if pair is None:
                continue
            s_val, p_val = pair
            if u2 != vec_sub(vec_scale(s_val, u1), vec_scale(p_val, u)):
                continue
            disc = s_val * s_val - F(4) * p_val
            sq = _rational_sqrt(disc)
            if sq is None or sq == 0:
                continue
            lam1 = (s_val + sq) / F(2)
            lam2 = (s_val - sq) / F(2)
            # Pick strictly dominant positive root lam > |mu|
            if lam1 > 0 and abs(lam2) < lam1:
                lam, mu = lam1, lam2
            elif lam2 > 0 and abs(lam1) < lam2:
                lam, mu = lam2, lam1
            else:
                continue
            # u = r + e, u1 = lam*r + mu*e => r = (u1 - mu*u) / (lam - mu), e = u - r
            denom = lam - mu
            r_eig = vec_scale(F(1) / denom, vec_sub(u1, vec_scale(mu, u)))
            e_res = vec_sub(u, r_eig)
            if any(r_eig) and extend(r_eig, a) == vec_scale(lam, r_eig) and extend(e_res, a) == vec_scale(mu, e_res):
                found.append(
                    dict(
                        type="eigen",
                        word=[j],
                        source_row=src_idx,
                        row=[str(x) for x in r_eig],
                        residual=[str(x) for x in e_res],
                        lambda_=str(lam),
                        mu=str(mu),
                        vec=r_eig,
                    )
                )
    return found


def _prune_redundant_rows(rows, words_or_rays, is_ray_flags, outputs):
    """Remove redundant non-required rows while preserving exact cone equivalence."""
    # Keep track of active indices; never prune a ray's source_row if rays exist
    active = list(range(len(rows)))
    if any(is_ray_flags):
        return active  # keep exact dependency indices intact when rays are present

    changed = True
    while changed:
        changed = False
        for idx in list(active):
            if len(active) <= 1:
                break
            others = [k for k in active if k != idx]
            c, _ = exact_conic_decompose([rows[k] for k in others], rows[idx])
            if c is not None:
                active = others
                changed = True
                break
    return active


def _affine_witness(prev_rows, r):
    """Find Bx >= 0, r.x < 0 on x[-1] = 1, using two homogeneous alternatives."""
    e = (F(0),) * (len(r) - 1) + (F(1),)
    rows = prev_rows + [e, tuple(-q for q in r)]
    # On the same cone, require each of two weak inequalities to be strict.
    # A positive sum of the two witnesses then makes both inequalities strict.
    _, first = exact_conic_decompose(rows, r)
    if first is None:
        return None
    if first[-1] == 0:
        _, second = exact_conic_decompose(rows, tuple(-q for q in e))
        if second is None:
            return None
        first = tuple(x + y for x, y in zip(first, second, strict=True))
    check(first[-1] > 0, "affine normalization failed")
    v = tuple(x / first[-1] for x in first)
    check(dot(r, v) < 0 and all(dot(b, v) >= 0 for b in prev_rows), "invalid slice witness")
    return v


def _build_sharpness(steps, outputs, depth, affine=False):
    """Automatically build an exact Farkas sharpness certificate proving depth - 1 is insufficient."""
    if depth <= 0:
        return None
    # Enumerate all rows at depths 0 .. depth - 1
    prev_rows = []
    seen = set()
    frontier = [(outputs[oi], [], oi) for oi in range(len(outputs))]
    for d in range(depth):
        for r, w, oi in frontier:
            if r not in seen:
                seen.add(r)
                prev_rows.append(r)
        frontier = [(extend(r, a), [j] + w, oi) for r, w, oi in frontier for j, a in enumerate(steps)]
    # frontier now holds all words of exact length == depth
    for r, w, oi in frontier:
        if affine:
            farkas = _affine_witness(prev_rows, r)
        else:
            _, farkas = exact_conic_decompose(prev_rows, r)
        if farkas is not None:
            val = dot(r, farkas)
            return dict(
                depth_insufficient=depth - 1,
                witness_state=[str(x) for x in farkas],
                failing_word=w,
                output_index=oi,
                value=str(val),
            )
    return None


def search_v2(problem, max_rows=40, enable_rays=True, prune=True, compute_sharpness=True):
    """Upgraded v2 solver: exact Phase-I Simplex + Farkas sharpness + automatic ray closure + pruning."""
    steps, outputs, init = read_problem(problem)

    def check_bad(r, w, oi):
        if init is not None and dot(r, init) < 0:
            return dict(kind="witness", word=w, output_index=oi, value=str(dot(r, init)))
        return None

    rows = []
    word_entries = []
    for oi, g in enumerate(outputs):
        if b := check_bad(g, [], oi):
            return b
        c, _ = exact_conic_decompose(rows, g)
        if c is None:
            rows.append(g)
            word_entries.append(dict(word=[], output_index=oi))

    # A nonempty all-zero output family has a depth-zero certificate.
    # Keep one actual zero row so that both the depth and the row format are defined.
    if not rows:
        rows.append(outputs[0])
        word_entries.append(dict(word=[], output_index=0))

    # Phase 1: Standard finite-word BFS with exact Simplex decomposition
    def try_close(cur_rows, cur_word_entries, cur_rays):
        all_rows = list(cur_rows)
        all_words = list(cur_word_entries)
        all_rays = list(cur_rays)
        arcs = []
        i = 0
        while i < len(all_rows):
            row = all_rows[i]
            is_ray = i >= len(all_words)
            edges = []
            for j, a in enumerate(steps):
                q = extend(row, a)
                if not is_ray:
                    w_new = [j] + all_words[i]["word"]
                    oi = all_words[i]["output_index"]
                    if b := check_bad(q, w_new, oi):
                        return b
                c, _ = exact_conic_decompose(all_rows, q)
                if c is None:
                    if is_ray or len(all_rows) >= max_rows:
                        return None  # failed to close within budget
                    c = {len(all_rows): F(1)}
                    all_rows.append(q)
                    all_words.append(dict(word=[j] + all_words[i]["word"], output_index=all_words[i]["output_index"]))
                edges.append(c)
            arcs.append(edges)
            i += 1
        return (all_rows, all_words, all_rays, arcs)

    res = try_close(rows, word_entries, [])
    if isinstance(res, dict):
        return res

    if res is not None:
        all_rows, all_words, _, _ = res
        if prune:
            keep = _prune_redundant_rows(all_rows, all_words, [False] * len(all_rows), outputs)
            all_rows = [all_rows[k] for k in keep]
            all_words = [all_words[k] for k in keep]
        # Recompute exact coefficients and output covers on final rows
        coeff = []
        for row in all_rows:
            arcs = []
            for a in steps:
                c, _ = exact_conic_decompose(all_rows, extend(row, a))
                check(c is not None, "closure lost after prune")
                arcs.append([str(c.get(k, 0)) for k in range(len(all_rows))])
            coeff.append(arcs)
        out_covers = []
        for g in outputs:
            c, _ = exact_conic_decompose(all_rows, g)
            check(c is not None, "output cover lost")
            out_covers.append([str(c.get(k, 0)) for k in range(len(all_rows))])
        depth = max(len(ws["word"]) for ws in all_words)
        sharp = _build_sharpness(steps, outputs, depth, "affine_biases" in problem or "output_offsets" in problem) if (compute_sharpness and depth > 0 and len(steps) ** depth <= 4096) else None
        return dict(
            kind="closed",
            word_rows=all_words,
            depth=depth,
            output_covers=out_covers,
            coefficients=coeff,
            sharpness=sharp,
        )

    # Phase 2: Asymptotic Ray Discovery (Type-J Jordan & Type-E Dominant Eigenrays)
    if enable_rays:
        # First expand a small shallow word basis (up to 6 rows) to seed ray discovery
        seed_rows = list(rows)
        seed_words = list(word_entries)
        for i in range(min(4, len(seed_rows))):
            for j, a in enumerate(steps):
                q = extend(seed_rows[i], a)
                w_new = [j] + seed_words[i]["word"]
                oi = seed_words[i]["output_index"]
                if b := check_bad(q, w_new, oi):
                    return b
                c, _ = exact_conic_decompose(seed_rows, q)
                if c is None and len(seed_rows) < 8:
                    seed_rows.append(q)
                    seed_words.append(dict(word=w_new, output_index=oi))

        cand_rays = _discover_asymptotic_rays(steps, seed_rows)
        added_rays = []
        aug_rows = list(seed_rows)
        for rinfo in cand_rays:
            rvec = rinfo["vec"]
            ray_cert = {k: v for k, v in rinfo.items() if k != "vec"}
            if "lambda_" in ray_cert:
                ray_cert["lambda"] = ray_cert.pop("lambda_")
            # Immediate refutation check if initial state violates certified asymptotic ray!
            if init is not None and dot(rvec, init) < 0:
                return dict(
                    kind="ray_refutation",
                    word_rows=seed_words,
                    ray=ray_cert,
                    value=str(dot(rvec, init)),
                )
            c, _ = exact_conic_decompose(aug_rows, rvec)
            if c is None:
                aug_rows.append(rvec)
                added_rays.append(ray_cert)

        if added_rays:
            # Try closing with the augmented cone (word rows + certified rays)
            all_rows = list(aug_rows)
            all_words = list(seed_words)
            closed_ok = True
            for i in range(len(all_rows)):
                for a in steps:
                    c, _ = exact_conic_decompose(all_rows, extend(all_rows[i], a))
                    if c is None:
                        closed_ok = False
                        break
                if not closed_ok:
                    break
            if closed_ok:
                coeff = []
                for row in all_rows:
                    arcs = []
                    for a in steps:
                        c, _ = exact_conic_decompose(all_rows, extend(row, a))
                        arcs.append([str(c.get(k, 0)) for k in range(len(all_rows))])
                    coeff.append(arcs)
                out_covers = []
                for g in outputs:
                    c, _ = exact_conic_decompose(all_rows, g)
                    out_covers.append([str(c.get(k, 0)) for k in range(len(all_rows))])
                return dict(
                    kind="closed_with_rays",
                    word_rows=all_words,
                    rays=added_rays,
                    output_covers=out_covers,
                    coefficients=coeff,
                )

    return dict(kind="unknown", rows=len(rows), reason="search budget exhausted")


def staircase_v2(h, L, k=None, geometric=None):
    """Exact tip AND whole-shape chromatic analysis + MICP non-representability verdict."""
    h, L = num(h), num(L)
    check(0 < h <= 1 and F(1, 2) <= L < 1, "outside theorem assumptions")

    def q_at(m):
        if geometric is None:
            a, b = 9, 209
            for _ in range(m):
                a, b = b, 34 * b - a - 128
            return F(9, a)
        r = num(geometric)
        check(0 < r <= F(1, 2), "expected contraction in (0,1/2]")
        return r ** m

    def F_L(q):
        return (L + (1 - L) * q) ** 2 / (L + (1 - L) * q * q)

    finite = h > L
    min_tip = None
    min_whole = None
    if h == 1:
        min_tip = 1
        min_whole = 1
    elif finite:
        m = 1
        while True:
            if h >= F_L(q_at(m)):
                min_tip = m
                min_whole = m + 1  # Exact Whole-Shape Chromatic Shift Theorem (whole_succ_iff)!
                break
            m += 1

    out = dict(
        height=str(h),
        weight_L=str(L),
        some_finite_coloring=finite,
        min_tip_colors=min_tip,
        min_whole_shape_colors=min_whole,
        micp_representable=(h == 1),
    )
    if k is not None:
        check(type(k) == int and k > 0, "k must be positive int")
        q = q_at(k)
        thr = F_L(q)
        out["k"] = k
        out["ratio_t_k"] = str(q)
        out["critical_height_k"] = str(thr)
        out["tips_k_paintable"] = h >= thr
        out["whole_k_paintable"] = (h == 1) if k == 1 else (h >= F_L(q_at(k - 1)))
    return out
