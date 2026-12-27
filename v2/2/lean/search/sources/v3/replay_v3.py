"""Independent exact-rational certificate replayer for ALL v3 layers:
  - Layer 1: Finite-depth polyhedral cones + Farkas sharpness (via replay_v2)
  - Layer 2: Higher-order (order m >= 1) polynomial Jordan rays & dominant eigenrays
  - Layer 2+3 Hybrid: Complex-conjugate-root quadratic-residual necessity & curved-cone sufficiency
  - Layer 3: Exact rational SOS Ellipsoidal Lyapunov (single & switched CQLF) + Homogeneous Quadratic Cones
  - Layer 4: Exact orbit / ray counterexample witnesses
Zero external dependencies; pure Python standard library."""
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "finite_criteria_v2"))
from replay_v2 import check, dot, extend, num, pull, read_problem, replay_v2, vec, vec_sub
from sos_engine import mat_add, mat_mul, mat_T, mat_vec, quad_eval, vec_dot


def _read_mat(raw, n):
    check(type(raw) == list and len(raw) == n, "matrix dimension mismatch")
    return [[num(x) for x in row] for row in raw]


def _check_sos_matrix(M, sos_terms, n):
    """Independently verify x^T M x == sum_k w_k * (lv . x)^2 with w_k >= 0."""
    rebuilt = [[F(0)] * n for _ in range(n)]
    for w_str, lv_raw in sos_terms:
        w = num(w_str)
        check(w >= 0, "negative SOS weight")
        lv = [num(x) for x in lv_raw]
        check(len(lv) == n, "SOS linear form dimension mismatch")
        for i in range(n):
            if lv[i] != 0:
                for j in range(n):
                    if lv[j] != 0:
                        rebuilt[i][j] += w * lv[i] * lv[j]
    check(rebuilt == M, "SOS polynomial identity mismatch")


def _check_affine_sos(P, g, offset, R2, lam, slack, out_sos, n):
    """Independently verify:
       (g . x + offset) - lam * (R^2 - x^T P x) == sum_k w_k * (lv . x + c_k)^2 + slack
       identically in all quadratic, linear, and constant terms, with w_k >= 0, slack >= 0, lam > 0."""
    check(lam > 0, "non-positive Schur multiplier")
    check(slack >= 0, "negative Schur slack")
    # LHS quadratic matrix = lam * P, LHS linear = g, LHS const = offset - lam * R2
    q_mat = [[F(0)] * n for _ in range(n)]
    lin = [F(0)] * n
    cst = slack
    for w_str, lv_raw, c_str in out_sos:
        w = num(w_str)
        c = num(c_str)
        check(w >= 0, "negative output SOS weight")
        lv = [num(x) for x in lv_raw]
        check(len(lv) == n, "output SOS dim mismatch")
        cst += w * c * c
        for i in range(n):
            lin[i] += F(2) * w * c * lv[i]
            for j in range(n):
                q_mat[i][j] += w * lv[i] * lv[j]
    lhs_q = [[lam * P[i][j] for j in range(n)] for i in range(n)]
    check(q_mat == lhs_q, "output SOS quadratic mismatch")
    check(lin == list(g), "output SOS linear mismatch")
    check(cst == offset - lam * R2, "output SOS constant mismatch")


def replay_v3(problem, cert):
    """Independently verify any v3 multi-layer certificate."""
    kind = cert.get("kind")

    # Delegate standard v2 kinds cleanly
    if kind in ("witness", "closed", "closed_with_rays", "ray_refutation"):
        return replay_v2(problem, cert)

    # Layer 2 (Upgraded): Higher-order (order m >= 2) Polynomial Jordan Ray refutation
    if kind == "poly_jordan_refutation":
        steps, outputs, init = read_problem(problem)
        check(init is not None, "poly_jordan_refutation requires initial state")
        oi = cert.get("output_index", 0)
        w = cert["word"]
        order = cert["order"]
        check(type(order) == int and order >= 1, "invalid Jordan order")
        chain = [vec(row, len(outputs[0])) for row in cert["diff_chain"]]
        check(len(chain) == order + 1, "diff_chain length mismatch")
        check(chain[0] == pull(steps, outputs[oi], cert.get("base_word", [])), "chain base mismatch")
        for k in range(order):
            stepped = pull(steps, chain[k], w)
            check(vec_sub(stepped, chain[k]) == chain[k + 1], f"finite difference mismatch at order {k}")
        check(pull(steps, chain[order], w) == chain[order], "leading Jordan ray not invariant")
        val = dot(chain[order], init)
        check(val == num(cert["value"]) and val < 0, "leading Jordan ray does not refute initial state")
        return "REFUTED"

    # Layer 3a: Exact SOS Ellipsoidal Lyapunov Safety (single or switched CQLF)
    if kind == "sos_ellipsoid":
        A_raw = problem["steps"]
        n = len(problem["output"])
        steps = [_read_mat(a, n) for a in A_raw]
        g = [num(x) for x in problem["output"]]
        offset = num(problem.get("output_offset", 0))
        P = _read_mat(cert["P"], n)
        R2 = num(cert["R2"])
        lam = num(cert["lambda_"])
        slack = num(cert["slack"])
        check(R2 > 0, "R2 must be positive")
        _check_sos_matrix(P, cert["P_sos"], n)
        check(len(cert["step_sos"]) == len(steps), "step_sos length mismatch")
        for A, s_terms in zip(steps, cert["step_sos"], strict=True):
            AtPA = mat_mul(mat_mul(mat_T(A), P), A)
            diff = mat_add(P, AtPA, F(-1))
            _check_sos_matrix(diff, s_terms, n)
        _check_affine_sos(P, g, offset, R2, lam, slack, cert["output_sos"], n)
        if "initial" in problem:
            x0 = [num(x) for x in problem["initial"]]
            check(quad_eval(P, x0) <= R2, "initial point outside certified ellipsoid")
            return "PROVED_SOS_ELLIPSOID"
        return "CRITERION_SOS_ELLIPSOID"

    # Layer 3b: Exact Homogeneous Quadratic Cone Invariance (S-procedure)
    if kind == "sos_quadratic_cone":
        A_raw = problem["steps"]
        Q_prob = problem["quadratic_output"]
        n = len(Q_prob)
        steps = [_read_mat(a, n) for a in A_raw]
        Q = _read_mat(Q_prob, n)
        check(any(Q[r][c] != -Q[c][r] for r in range(n) for c in range(n)), "quadratic_output form cannot be identically zero")
        check(Q == _read_mat(cert["Q"], n), "Q mismatch")
        alphas = [num(a) for a in cert["alphas"]]
        check(len(alphas) == len(steps) and len(cert["step_sos"]) == len(steps), "step count mismatch")
        for A, alpha, s_terms in zip(steps, alphas, cert["step_sos"], strict=True):
            check(alpha >= 0, "negative S-procedure multiplier")
            AtQA = mat_mul(mat_mul(mat_T(A), Q), A)
            diff = mat_add(AtQA, Q, -alpha)
            _check_sos_matrix(diff, s_terms, n)
        if "initial" in problem:
            x0 = [num(x) for x in problem["initial"]]
            check(quad_eval(Q, x0) >= 0, "initial point outside quadratic cone")
            return "PROVED_SOS_CONE"
        return "CRITERION_SOS_CONE"

    # Layer 2+3 Hybrid: Complex-Conjugate-Root Recurrence
    if kind in ("hybrid_complex_cone", "hybrid_complex_proved", "hybrid_complex_refutation"):
        check(len(problem["steps"]) == 1, "hybrid complex requires single matrix")
        n = len(problem["output"])
        check(n == 3, "hybrid complex currently 3D")
        A = _read_mat(problem["steps"][0], n)
        g = [num(x) for x in problem["output"]]
        lam = num(cert["lambda_"])
        s = num(cert["quad_s"])
        p = num(cert["quad_p"])
        r_vec = [num(x) for x in cert["r_vec"]]
        e0 = [num(x) for x in cert["e0"]]
        e1 = [num(x) for x in cert["e1"]]
        scale_c = num(cert["scale_c"])
        check(lam > 0 and F(4) * p > s * s and p < lam * lam, "invalid spectral gap")
        check(scale_c == F(4) / (F(4) * p - s * s), "scale_c mismatch")
        check([r_vec[i] + e0[i] for i in range(n)] == g, "g != r + e0")
        check(mat_vec(mat_T(A), r_vec) == [lam * x for x in r_vec], "r*A != lam*r")
        check(mat_vec(mat_T(A), e0) == e1, "e0*A != e1")
        e2 = mat_vec(mat_T(A), e1)
        check(e2 == [s * e1[i] - p * e0[i] for i in range(n)], "e0 does not satisfy quadratic recurrence")
        if kind == "hybrid_complex_cone":
            return "CRITERION_HYBRID_COMPLEX"
        x0 = [num(x) for x in problem["initial"]]
        if kind == "hybrid_complex_refutation":
            rv = vec_dot(r_vec, x0)
            check(rv == num(cert["r_value"]) and rv < 0, "dominant mode not negative")
            return "REFUTED"
        # hybrid_complex_proved: verify all iterates 0..entry_step-1 are >= 0 AND iterate entry_step enters curved cone!
        k_entry = cert.get("entry_step", 0)
        check(type(k_entry) == int and k_entry >= 0, "invalid entry_step")
        cur = list(x0)
        for _ in range(k_entry):
            check(vec_dot(g, cur) >= 0, "negative term before curved-cone entry")
            cur = mat_vec(A, cur)
        rv = vec_dot(r_vec, cur)
        v0, v1 = vec_dot(e0, cur), vec_dot(e1, cur)
        Ev = v1 * v1 - s * v1 * v0 + p * v0 * v0
        check(rv >= 0 and scale_c * Ev <= rv * rv, "state did not enter curved invariant cone")
        return "PROVED_HYBRID_COMPLEX"

    raise ValueError(f"unknown certificate kind: {kind}")
