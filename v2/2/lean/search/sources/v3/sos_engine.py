"""Exact rational Sum-of-Squares (SOS) via pivoted LDL^T factorization,
Common Quadratic Lyapunov Function (CQLF) synthesis, Schur-complement safety,
homogeneous quadratic S-procedure, and universal complex-conjugate-root decomposition.
Zero external dependencies; pure Python standard library (fractions.Fraction)."""
import math
from fractions import Fraction as F


def mat_mul(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), F(0)) for j in range(n)] for i in range(m)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_add(A, B, scale_b=F(1)):
    return [[A[i][j] + scale_b * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def mat_vec(A, x):
    return [sum((A[i][j] * x[j] for j in range(len(x))), F(0)) for i in range(len(A))]


def vec_dot(u, v):
    return sum((a * b for a, b in zip(u, v, strict=True)), F(0))


def quad_eval(P, x):
    return vec_dot(x, mat_vec(P, x))


def solve_linear(A, b):
    """Exact rational Gaussian elimination solving A x = b. Returns list[F] or None if singular."""
    n = len(A)
    aug = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def mat_inv(A):
    """Exact rational inverse of square matrix A, or None if singular."""
    n = len(A)
    aug = [list(A[i]) + [F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def exact_ldlt_psd(M):
    """Exact rational pivoted LDL^T positive semidefinite test & SOS decomposition.
    Input: symmetric n x n matrix M of Fractions.
    Returns: list of (weight: F > 0, linear_form: list[F]) such that
             x^T M x = sum_k weight_k * (linear_form_k . x)^2  identically,
             or None if M is not positive semidefinite."""
    n = len(M)
    for i in range(n):
        for j in range(n):
            if M[i][j] != M[j][i]:
                return None
    R = [list(row) for row in M]
    terms = []
    remaining = list(range(n))
    while remaining:
        # Check for any negative diagonal entry -> immediately not PSD
        for idx in remaining:
            if R[idx][idx] < 0:
                return None
        # Pick largest positive diagonal pivot
        pos_pivs = [idx for idx in remaining if R[idx][idx] > 0]
        if not pos_pivs:
            # All remaining diagonals are 0 -> PSD iff all remaining entries are 0
            for i in remaining:
                for j in remaining:
                    if R[i][j] != 0:
                        return None
            break
        p = max(pos_pivs, key=lambda idx: R[idx][idx])
        d = R[p][p]
        # Linear form l[j] = R[p][j] / d for j in remaining, 0 elsewhere
        l_vec = [F(0)] * n
        for j in remaining:
            l_vec[j] = R[p][j] / d
        terms.append((d, l_vec))
        # Schur complement update: R <- R - d * l * l^T
        for i in remaining:
            for j in remaining:
                R[i][j] -= d * l_vec[i] * l_vec[j]
        remaining.remove(p)

    # Exact verification: rebuild M from SOS terms
    rebuilt = [[F(0)] * n for _ in range(n)]
    for w, lv in terms:
        for i in range(n):
            if lv[i] != 0:
                for j in range(n):
                    if lv[j] != 0:
                        rebuilt[i][j] += w * lv[i] * lv[j]
    if rebuilt != M:
        return None
    return terms


def solve_discrete_lyapunov(A_list, weights=None, Q=None):
    """Solve P - sum_j w_j A_j^T P A_j = Q for symmetric n x n rational P."""
    n = len(A_list[0])
    if weights is None:
        weights = [F(1, len(A_list))] * len(A_list)
    if Q is None:
        Q = mat_eye(n)
    # Parameterize symmetric P by upper-triangular pairs (i <= j)
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    idx_of = {pair: k for k, pair in enumerate(pairs)}
    m = len(pairs)
    sys_A = [[F(0)] * m for _ in range(m)]
    sys_b = [F(0)] * m
    for row_k, (r, c) in enumerate(pairs):
        sys_b[row_k] = Q[r][c]
        sys_A[row_k][row_k] += F(1)
        for w, A in zip(weights, A_list, strict=True):
            for i in range(n):
                for j in range(n):
                    # (A^T P A)[r][c] = sum_{i,j} A[i][r] * P[i][j] * A[j][c]
                    coeff = w * A[i][r] * A[j][c]
                    if coeff != 0:
                        pair = (i, j) if i <= j else (j, i)
                        sys_A[row_k][idx_of[pair]] -= coeff
    sol = solve_linear(sys_A, sys_b)
    if sol is None:
        return None
    P = [[F(0)] * n for _ in range(n)]
    for k, (i, j) in enumerate(pairs):
        P[i][j] = sol[k]
        P[j][i] = sol[k]
    return P


def _round_matrix(P, denom=100):
    n = len(P)
    R = [[F(round(float(P[i][j]) * denom), denom) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            avg = (R[i][j] + R[j][i]) / F(2)
            R[i][j] = R[j][i] = avg
    return R


def synthesize_cqlf(steps):
    """Find an exact rational P > 0 such that P - A_j^T P A_j is PSD (exact LDL^T SOS)
    for EVERY matrix A_j in steps. Returns (P, sos_diffs) or (None, None)."""
    n = len(steps[0])

    def test_P(P):
        if P is None:
            return None
        p_sos = exact_ldlt_psd(P)
        if p_sos is None or len(p_sos) < n:  # require strictly positive definite
            return None
        diffs = []
        for A in steps:
            AtPA = mat_mul(mat_mul(mat_T(A), P), A)
            diff = mat_add(P, AtPA, F(-1))
            s = exact_ldlt_psd(diff)
            if s is None:
                return None
            diffs.append(s)
        return (P, p_sos, diffs)

    # 1. Try identity P = I (instant win for all rotations SO(n, Q) and 2-norm contractions!)
    res = test_P(mat_eye(n))
    if res is not None:
        return res

    # 2. Try simple diagonal integer candidates (e.g. diag(2, 1), diag(1, 2), ...) for small n
    if n <= 3:
        from itertools import product
        for diag in product([1, 2, 3, 4], repeat=n):
            if all(d == 1 for d in diag):
                continue
            P_diag = [[F(diag[i]) if i == j else F(0) for j in range(n)] for i in range(n)]
            res = test_P(P_diag)
            if res is not None:
                return res

    # 3. Try exact Discrete Lyapunov solution for average & each individual matrix
    candidates = [solve_discrete_lyapunov(steps)]
    for A in steps:
        candidates.append(solve_discrete_lyapunov([A]))
    if len(steps) == 2:
        for w0 in [F(1, 3), F(2, 3), F(1, 4), F(3, 4)]:
            candidates.append(solve_discrete_lyapunov(steps, [w0, F(1) - w0]))
    for P in candidates:
        res = test_P(P)
        if res is not None:
            return res
        if P is not None:
            for den in [10, 50, 200]:
                res = test_P(_round_matrix(P, den))
                if res is not None:
                    return res

    # 4. Iterative rationalized CQLF search: boost weights of matrices violating P - A^T P A >= 0
    if len(steps) >= 2:
        P_cur = mat_eye(n)
        for _ in range(12):
            worst = None
            for A in steps:
                AtPA = mat_mul(mat_mul(mat_T(A), P_cur), A)
                diff = mat_add(P_cur, AtPA, F(-1))
                if exact_ldlt_psd(diff) is None:
                    worst = AtPA
                    break
            if worst is None:
                res = test_P(P_cur)
                if res is not None:
                    return res
            P_cur = _round_matrix(mat_add(P_cur, worst, F(1, 2)), denom=64)
            res = test_P(P_cur)
            if res is not None:
                return res

    return None, None, None


def certify_ellipsoid_safety(steps, g, offset, init=None):
    """Certify persistent affine safety g . (A_w x) + offset >= 0 via exact SOS ellipsoid x^T P x <= R^2.
    Returns dict certificate or None."""
    if offset <= 0:
        return None
    P, p_sos, diffs = synthesize_cqlf(steps)
    if P is None:
        return None
    Pinv = mat_inv(P)
    if Pinv is None:
        return None
    gPinvg = quad_eval(Pinv, g)
    if gPinvg == 0:
        max_R2 = F(1)  # constant output offset > 0 safe everywhere
    else:
        max_R2 = (offset * offset) / gPinvg

    if init is not None:
        R2_init = quad_eval(P, init)
        if R2_init > max_R2:
            return None  # initial point outside certified ellipsoid
        R2 = max(R2_init, F(0))
        if R2 == 0:
            R2 = min(F(1), max_R2)
    else:
        R2 = max_R2

    # Exact Schur-complement SOS certificate for:
    #   (g . x + offset) - lam * (R^2 - x^T P x) >= 0,  with lam = offset / (2 * R^2) > 0
    # Wait: (g . x + offset) - lam * (R^2 - x^T P x)
    #   = lam * (x + v)^T P (x + v) + (offset/2 - lam * v^T P v), where v = (1/(2*lam)) P^{-1} g!
    # Check: lam * v^T P v = (1/(4*lam)) g^T P^{-1} g = (R^2 / (2*offset)) g^T P^{-1} g <= offset/2!
    lam = offset / (F(2) * R2)
    Pinv_g = mat_vec(Pinv, g)
    shift_v = [x / (F(2) * lam) for x in Pinv_g]
    slack = offset / F(2) - (R2 / (F(2) * offset)) * gPinvg
    if slack < 0:
        return None
    # Express shifted quadratic lam * (x + shift_v)^T P (x + shift_v) as SOS of affine forms (lv . x + lv . shift_v)
    out_sos = []
    for w, lv in p_sos:
        const_term = vec_dot(lv, shift_v)
        out_sos.append((lam * w, lv, const_term))

    return dict(
        kind="sos_ellipsoid",
        P=[[str(x) for x in row] for row in P],
        R2=str(R2),
        max_R2=str(max_R2),
        lambda_=str(lam),
        slack=str(slack),
        P_sos=[(str(w), [str(x) for x in lv]) for w, lv in p_sos],
        step_sos=[[(str(w), [str(x) for x in lv]) for w, lv in s] for s in diffs],
        output_sos=[(str(w), [str(x) for x in lv], str(c)) for w, lv, c in out_sos],
    )


def certify_quadratic_cone(steps, Q, init=None):
    """Certify homogeneous quadratic cone invariance x^T Q x >= 0 under arbitrary switching A_j,
    finding alpha_j >= 0 such that A_j^T Q A_j - alpha_j Q is PSD (exact LDL^T SOS)."""
    if all(Q[i][j] == -Q[j][i] for i in range(len(Q)) for j in range(len(Q))):
        return None
    if init is not None and quad_eval(Q, init) < 0:
        return None
    alphas = []
    step_sos = []
    for A in steps:
        AtQA = mat_mul(mat_mul(mat_T(A), Q), A)
        found = None
        # Try alpha = 1 first (exact isometries like Lorentz boosts/rotations!), then common ratios
        for alpha in [F(1), F(0), F(1, 2), F(1, 4), F(2), F(4)]:
            diff = mat_add(AtQA, Q, -alpha)
            s = exact_ldlt_psd(diff)
            if s is not None:
                found = (alpha, s)
                break
        if found is None:
            return None
        alphas.append(found[0])
        step_sos.append(found[1])
    return dict(
        kind="sos_quadratic_cone",
        Q=[[str(x) for x in row] for row in Q],
        alphas=[str(a) for a in alphas],
        step_sos=[[(str(w), [str(x) for x in lv]) for w, lv in s] for s in step_sos],
    )


def _char_poly_3x3(A):
    """Exact characteristic polynomial det(t I - A) = t^3 + c2 t^2 + c1 t + c0 for 3x3 matrix."""
    tr = A[0][0] + A[1][1] + A[2][2]
    m01 = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    m02 = A[0][0] * A[2][2] - A[0][2] * A[2][0]
    m12 = A[1][1] * A[2][2] - A[1][2] * A[2][1]
    c1 = m01 + m02 + m12
    det = (
        A[0][0] * m12
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )
    return (F(1), -tr, c1, -det)


def _rational_roots_cubic(coeffs):
    """Find all rational roots of monic cubic t^3 + c2 t^2 + c1 t + c0 = 0 via Rational Root Theorem."""
    _, c2, c1, c0 = coeffs
    den = math.lcm(c2.denominator, c1.denominator, c0.denominator)
    a3, a2, a1, a0 = den, int(c2 * den), int(c1 * den), int(c0 * den)
    if a0 == 0:
        roots = [F(0)]
        # Quadratic a3 t^2 + a2 t + a1 = 0
        disc = a2 * a2 - 4 * a3 * a1
        if disc >= 0:
            sq = math.isqrt(disc)
            if sq * sq == disc:
                roots.append(F(-a2 + sq, 2 * a3))
                roots.append(F(-a2 - sq, 2 * a3))
        return sorted(set(roots))

    def divisors(k):
        k = abs(k)
        ds = []
        for d in range(1, math.isqrt(k) + 1):
            if k % d == 0:
                ds.append(d)
                if d * d != k:
                    ds.append(k // d)
        return ds

    roots = set()
    for p in divisors(a0):
        for q in divisors(a3):
            for sgn in (1, -1):
                r = F(sgn * p, q)
                if r ** 3 + c2 * r ** 2 + c1 * r + c0 == 0:
                    roots.add(r)
    return sorted(roots)


def synthesize_hybrid_complex_3d(A, g, init=None):
    """Universal Layer 2+3 Hybrid solver for 3D recurrences with 1 dominant real root lambda > 0
    and a complex-conjugate root pair t^2 - s*t + p = 0 (4p > s^2, p < lambda^2).
    Constructs BOTH:
      1. Exact necessity certificate: Always -> r_mode . x >= 0 (via quadratic residual energy E)
      2. Exact curved-cone sufficiency certificate: r_mode . x >= 0 and (4/(4p-s^2))*E(x) <= (r_mode . x)^2!
    """
    if len(A) != 3:
        return None
    cp = _char_poly_3x3(A)
    roots = _rational_roots_cubic(cp)
    _, c2, c1, c0 = cp
    for lam in reversed(roots):
        if lam <= 0:
            continue
        # Factor out (t - lam): t^3 + c2 t^2 + c1 t + c0 = (t - lam)(t^2 - s*t + p)
        # => -s - lam = c2  =>  s = -(c2 + lam),  p = c1 + lam * (-s)? Wait:
        # (t - lam)(t^2 - s t + p) = t^3 - (s + lam) t^2 + (p + lam*s) t - lam*p
        s = -(c2 + lam)
        p = c1 - lam * s
        if -lam * p != c0:
            continue
        disc = s * s - F(4) * p
        if disc >= 0:
            continue  # not complex conjugate pair
        if p >= lam * lam:
            continue  # real root does not strictly dominate complex pair!

        # Compute exact decomposition g = r + e0 where r*A = lam*r and e0*(A^2 - s*A + p*I) = 0!
        # Let M_quad = A^2 - s*A + p*I; notice (g * M_quad) is in the lam-eigenspace of A^T!
        # Because for g = r + e0: g * M_quad = r * (lam^2 - s*lam + p) + 0!
        factor_lam = lam * lam - s * lam + p
        if factor_lam == 0:
            continue
        g1 = mat_vec(mat_T(A), g)
        g2 = mat_vec(mat_T(A), g1)
        r_vec = [(g2[i] - s * g1[i] + p * g[i]) / factor_lam for i in range(3)]
        if not any(r_vec):
            continue
        # Verify r*A = lam*r
        if mat_vec(mat_T(A), r_vec) != [lam * x for x in r_vec]:
            continue
        e0 = [g[i] - r_vec[i] for i in range(3)]
        e1 = mat_vec(mat_T(A), e0)
        # Universal quadratic energy E(x) = e1(x)^2 - s*e1(x)*e0(x) + p*e0(x)^2:
        #   E(Ax) = p * E(x), and e0(x)^2 <= (4 / (4p - s^2)) * E(x)!
        scale_c = F(4) / (F(4) * p - s * s)  # > 0 since 4p > s^2

        def eval_E(x):
            v0 = vec_dot(e0, x)
            v1 = vec_dot(e1, x)
            return v1 * v1 - s * v1 * v0 + p * v0 * v0

        status = "CRITERION_HYBRID"
        if init is not None:
            rv = vec_dot(r_vec, init)
            Ev = eval_E(init)
            if rv < 0:
                return dict(
                    kind="hybrid_complex_refutation",
                    lambda_=str(lam),
                    quad_s=str(s),
                    quad_p=str(p),
                    r_vec=[str(x) for x in r_vec],
                    e0=[str(x) for x in e0],
                    e1=[str(x) for x in e1],
                    scale_c=str(scale_c),
                    r_value=str(rv),
                )
            elif scale_c * Ev <= rv * rv:
                status = "PROVED"
            else:
                # Step finite iterates up to 200 to check if orbit enters invariant curved cone or hits negative!
                cur = list(init)
                for step_k in range(200):
                    val = vec_dot(g, cur)
                    if val < 0:
                        return dict(kind="witness", word=[0] * step_k, output_index=0, value=str(val))
                    rv_k = vec_dot(r_vec, cur)
                    Ev_k = eval_E(cur)
                    if rv_k >= 0 and scale_c * Ev_k <= rv_k * rv_k:
                        return dict(
                            kind="hybrid_complex_proved",
                            lambda_=str(lam),
                            quad_s=str(s),
                            quad_p=str(p),
                            r_vec=[str(x) for x in r_vec],
                            e0=[str(x) for x in e0],
                            e1=[str(x) for x in e1],
                            scale_c=str(scale_c),
                            entry_step=step_k,
                        )
                    cur = mat_vec(A, cur)
                return None

        return dict(
            kind="hybrid_complex_proved" if status == "PROVED" else "hybrid_complex_cone",
            lambda_=str(lam),
            quad_s=str(s),
            quad_p=str(p),
            r_vec=[str(x) for x in r_vec],
            e0=[str(x) for x in e0],
            e1=[str(x) for x in e1],
            scale_c=str(scale_c),
            entry_step=0,
        )
    return None
