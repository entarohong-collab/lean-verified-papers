"""Universal Verifier v6 Extensions:
  1. Exact Rational 3-Variable Degree-4 (6x6 Gram Matrix) & Degree-2 SOS Engine.
  2. Continuous-Time Nonlinear Polynomial ODE Lyapunov SOS Verifier:
       Computes exact symbolic Lie derivative dV/dt = grad(V) . f(x) and certifies
       -dV/dt = SOS (quadratic + quartic) via exact rational pivoted LDL^T!
  3. 3D Discrete Switched NO-CQLF Quartic SOS Verifier (6x6 symmetric-square lift!).
  4. Automatic Lean 4 theorem emitters for BOTH Continuous-Time ODE SOS & 3D Quartic SOS!
Zero external dependencies; pure Python standard library (fractions.Fraction)."""
import json
import sys
import time
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path

W6 = Path(__file__).resolve().parent
sys.path.insert(0, str(W6.parent / "finite_criteria_v3"))
sys.path.insert(0, str(W6.parent / "finite_criteria_v2"))

from replay_v2 import check, num
from sos_engine import exact_ldlt_psd, mat_add, mat_mul, mat_T


# === Exact Sparse Multivariate Polynomial Arithmetic over Q (in n vars) ===

def poly_add(p, q, scale_q=F(1)):
    res = dict(p)
    for m, c in q.items():
        nv = res.get(m, F(0)) + scale_q * c
        if nv == 0:
            res.pop(m, None)
        else:
            res[m] = nv
    return res


def poly_mul(p, q):
    res = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2, strict=True))
            nv = res.get(m, F(0)) + c1 * c2
            if nv == 0:
                res.pop(m, None)
            else:
                res[m] = nv
    return res


def poly_deriv(p, var_idx):
    res = {}
    for m, c in p.items():
        e = m[var_idx]
        if e > 0:
            nm = list(m)
            nm[var_idx] = e - 1
            res[tuple(nm)] = c * F(e)
    return res


def lie_derivative(V_poly, vec_field):
    """Exact symbolic Lie derivative dV/dt = sum_i (dV/dx_i) * f_i(x)."""
    n = len(vec_field)
    acc = {}
    for i in range(n):
        dvi = poly_deriv(V_poly, i)
        if dvi:
            acc = poly_add(acc, poly_mul(dvi, vec_field[i]))
    return acc


def split_even_degrees(poly):
    """Split a polynomial into homogeneous degree-0, 2, 4 parts; returns None if odd/high deg exists."""
    parts = {0: {}, 2: {}, 4: {}}
    for m, c in poly.items():
        d = sum(m)
        if d not in parts:
            return None
        parts[d][m] = c
    return parts


def exact_deg2_sos_3d(p2):
    """Certify homogeneous degree-2 polynomial in 3 vars is SOS via exact 3x3 LDL^T."""
    M = [[F(0)] * 3 for _ in range(3)]
    for (e0, e1, e2), c in p2.items():
        if (e0, e1, e2) == (2, 0, 0): M[0][0] = c
        elif (e0, e1, e2) == (0, 2, 0): M[1][1] = c
        elif (e0, e1, e2) == (0, 0, 2): M[2][2] = c
        elif (e0, e1, e2) == (1, 1, 0): M[0][1] = M[1][0] = c / F(2)
        elif (e0, e1, e2) == (1, 0, 1): M[0][2] = M[2][0] = c / F(2)
        elif (e0, e1, e2) == (0, 1, 1): M[1][2] = M[2][1] = c / F(2)
        else: return None
    return exact_ldlt_psd(M)


# 3D degree-2 monomial basis m2 = (x^2, y^2, z^2, x*y, x*z, y*z)
_M2_3D = [(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)]


def _gram_from_deg4_3d(p4, g_params=(F(0),) * 6):
    """Build 6x6 symmetric Gram matrix M for homogeneous degree-4 polynomial p4 in 3 vars
    with 6 exact Gram-ambiguity nullspace parameters g_params."""
    M = [[F(0)] * 6 for _ in range(6)]
    # Canonical assignment of the 15 degree-4 monomials into (i, j) pairs of _M2_3D:
    # Diagonal entries (unique):
    M[0][0] = p4.get((4, 0, 0), F(0))
    M[1][1] = p4.get((0, 4, 0), F(0))
    M[2][2] = p4.get((0, 0, 4), F(0))
    # Cross terms with unique decomposition:
    M[0][3] = M[3][0] = p4.get((3, 1, 0), F(0)) / F(2)
    M[0][4] = M[4][0] = p4.get((3, 0, 1), F(0)) / F(2)
    M[1][3] = M[3][1] = p4.get((1, 3, 0), F(0)) / F(2)
    M[1][5] = M[5][1] = p4.get((0, 3, 1), F(0)) / F(2)
    M[2][4] = M[4][2] = p4.get((1, 0, 3), F(0)) / F(2)
    M[2][5] = M[5][2] = p4.get((0, 1, 3), F(0)) / F(2)
    # 6 ambiguous monomials:
    # (2,2,0): 2*M[0][1] + M[3][3]   -> nullspace g0: M[0][1] += g0, M[3][3] -= 2*g0
    # (2,0,2): 2*M[0][2] + M[4][4]   -> nullspace g1: M[0][2] += g1, M[4][4] -= 2*g1
    # (0,2,2): 2*M[1][2] + M[5][5]   -> nullspace g2: M[1][2] += g2, M[5][5] -= 2*g2
    # (2,1,1): 2*M[0][5] + 2*M[3][4] -> nullspace g3: M[0][5] += g3, M[3][4] -= g3
    # (1,2,1): 2*M[1][4] + 2*M[3][5] -> nullspace g4: M[1][4] += g4, M[3][5] -= g4
    # (1,1,2): 2*M[2][3] + 2*M[4][5] -> nullspace g5: M[2][3] += g5, M[4][5] -= g5
    g0, g1, g2, g3, g4, g5 = g_params
    M[3][3] = p4.get((2, 2, 0), F(0)) - F(2) * g0
    M[0][1] = M[1][0] = g0
    M[4][4] = p4.get((2, 0, 2), F(0)) - F(2) * g1
    M[0][2] = M[2][0] = g1
    M[5][5] = p4.get((0, 2, 2), F(0)) - F(2) * g2
    M[1][2] = M[2][1] = g2
    M[3][4] = M[4][3] = p4.get((2, 1, 1), F(0)) / F(2) - g3
    M[0][5] = M[5][0] = g3
    M[3][5] = M[5][3] = p4.get((1, 2, 1), F(0)) / F(2) - g4
    M[1][4] = M[4][1] = g4
    M[4][5] = M[5][4] = p4.get((1, 1, 2), F(0)) / F(2) - g5
    M[2][3] = M[3][2] = g5
    return M


def exact_deg4_sos_3d(p4):
    """Certify homogeneous degree-4 polynomial in 3 vars is SOS via 6x6 exact LDL^T!"""
    candidates = [(F(0),) * 6]
    for gn in range(-24, 25):
        if gn == 0:
            continue
        g = F(gn, 16)
        candidates.append((g, F(0), F(0), F(0), F(0), F(0)))
    for g in [F(-1, 2), F(1, 2), F(-1), F(1), F(-3, 8), F(-7, 8), F(-1, 4), F(1, 4)]:
        candidates.append((g, g, g, F(0), F(0), F(0)))
    for g_params in candidates:
        M = _gram_from_deg4_3d(p4, g_params)
        s = exact_ldlt_psd(M)
        if s is not None:
            return g_params, s
    return None, None


def certify_ode_lyapunov_3d(vec_field, V_poly):
    """Certify continuous-time 3D nonlinear polynomial ODE dV/dt <= 0 via exact SOS decomposition
    of -dV/dt = c0 + SOS_2(x,y,z) + SOS_4(x,y,z)!"""
    dV = lie_derivative(V_poly, vec_field)
    neg_dV = {m: -c for m, c in dV.items()}
    parts = split_even_degrees(neg_dV)
    if parts is None:
        return None
    c0 = parts[0].get((0, 0, 0), F(0))
    if c0 < 0:
        return None
    s2 = exact_deg2_sos_3d(parts[2])
    if s2 is None:
        return None
    g4, s4 = exact_deg4_sos_3d(parts[4])
    if s4 is None:
        return None
    return dict(
        kind="ode_sos_lyapunov_3d",
        const_slack=str(c0),
        deg2_sos=[(str(w), [str(x) for x in lv]) for w, lv in s2],
        deg4_gram=[str(x) for x in g4],
        deg4_sos=[(str(w), [str(x) for x in lv]) for w, lv in s4],
    )


def _expand_sos_poly(sos_terms, basis_monoms):
    """Independently expand sum_k w_k * (sum_j lv[j] * basis_monoms[j])^2 into sparse poly."""
    acc = {}
    for w_s, lv_s in sos_terms:
        w = num(w_s)
        check(w >= 0, "negative ODE SOS weight")
        lin_p = {}
        for coeff_s, mon in zip(lv_s, basis_monoms, strict=True):
            c = num(coeff_s)
            if c != 0:
                lin_p[mon] = c
        sq = poly_mul(lin_p, lin_p)
        acc = poly_add(acc, sq, w)
    return acc


def replay_ode_sos_3d(vec_field, V_poly, cert):
    """Independently replay a 3D continuous-time ODE SOS certificate."""
    check(cert.get("kind") == "ode_sos_lyapunov_3d", "wrong ODE cert kind")
    dV = lie_derivative(V_poly, vec_field)
    neg_dV = {m: -c for m, c in dV.items()}
    c0 = num(cert["const_slack"])
    check(c0 >= 0, "negative const slack")
    rebuilt = {(0, 0, 0): c0} if c0 != 0 else {}
    rebuilt = poly_add(rebuilt, _expand_sos_poly(cert["deg2_sos"], [(1, 0, 0), (0, 1, 0), (0, 0, 1)]))
    rebuilt = poly_add(rebuilt, _expand_sos_poly(cert["deg4_sos"], _M2_3D))
    check(rebuilt == neg_dV, "ODE -dV/dt SOS polynomial mismatch")
    return "PROVED_ODE_SOS"


def _poly_to_lean(p, vars_=("x", "y", "z")):
    terms = []
    for (e0, e1, e2), c in sorted(p.items()):
        if c == 0:
            continue
        facs = [f"({c} : ℝ)"]
        for v, e in zip(vars_, (e0, e1, e2)):
            if e == 1:
                facs.append(v)
            elif e > 1:
                facs.append(f"{v} ^ {e}")
        terms.append(" * ".join(facs))
    return " + ".join(terms) or "(0 : ℝ)"


def emit_ode_3d_lean(vec_field, V_poly, cert, namespace="AutoODE_3DCubic_V6"):
    """Automatically emit a Lean 4 continuous-time ODE global Lyapunov theorem (∀ t ≥ 0)!"""
    replay_ode_sos_3d(vec_field, V_poly, cert)
    f0_s = _poly_to_lean(vec_field[0], ("x t", "y t", "z t"))
    f1_s = _poly_to_lean(vec_field[1], ("x t", "y t", "z t"))
    f2_s = _poly_to_lean(vec_field[2], ("x t", "y t", "z t"))
    V_s = _poly_to_lean(V_poly, ("a", "b", "c"))
    dV_dx = _poly_to_lean(poly_deriv(V_poly, 0), ("x t", "y t", "z t"))
    dV_dy = _poly_to_lean(poly_deriv(V_poly, 1), ("x t", "y t", "z t"))
    dV_dz = _poly_to_lean(poly_deriv(V_poly, 2), ("x t", "y t", "z t"))

    sos_parts = []
    if num(cert["const_slack"]) != 0:
        sos_parts.append(f"({cert['const_slack']} : ℝ)")
    for w, lv in cert["deg2_sos"]:
        if num(w) != 0:
            lin = " + ".join(
                f"({c} : ℝ) * {v}" for c, v in zip(lv, ("x t", "y t", "z t")) if num(c) != 0
            )
            sos_parts.append(f"({w} : ℝ) * ({lin}) ^ 2")
    m2_str = ("(x t) ^ 2", "(y t) ^ 2", "(z t) ^ 2", "(x t) * (y t)", "(x t) * (z t)", "(y t) * (z t)")
    for w, lv in cert["deg4_sos"]:
        if num(w) != 0:
            lin = " + ".join(f"({c} : ℝ) * ({m})" for c, m in zip(lv, m2_str) if num(c) != 0)
            sos_parts.append(f"({w} : ℝ) * ({lin}) ^ 2")
    sos_rhs = " + ".join(sos_parts) or "(0 : ℝ)"

    lines = [
        "import FiniteCriteriaV6_ContinuousODE",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 2000000",
        f"namespace {namespace}",
        f"noncomputable def V (a b c : ℝ) : ℝ := {V_s}",
        "theorem global_ode_lyapunov (x y z : ℝ → ℝ)",
        f"    (hx : ∀ t ≥ 0, HasDerivAt x ({f0_s}) t)",
        f"    (hy : ∀ t ≥ 0, HasDerivAt y ({f1_s}) t)",
        f"    (hz : ∀ t ≥ 0, HasDerivAt z ({f2_s}) t) :",
        "    ∀ t : ℝ, 0 ≤ t → V (x t) (y t) (z t) ≤ V (x 0) (y 0) (z 0) := by",
        "  refine ContinuousPaths.lyapunov_ode_nonincreasing (f := fun t => V (x t) (y t) (z t)) ?_",
        "  intro t ht",
        f"  refine ⟨({dV_dx}) * ({f0_s}) + ({dV_dy}) * ({f1_s}) + ({dV_dz}) * ({f2_s}), ?_, ?_⟩",
        "  · dsimp [V]",
        "    have h1 := hx t ht; have h2 := hy t ht; have h3 := hz t ht",
        f"    convert (((h3.fun_pow 2).const_mul ({V_poly.get((0,0,2), F(0))} : ℝ)).fun_add ((h2.fun_pow 2).const_mul ({V_poly.get((0,2,0), F(0))} : ℝ))).fun_add ((h1.fun_pow 2).const_mul ({V_poly.get((2,0,0), F(0))} : ℝ)) using 1",
        "    ring",
        f"  · have hsos : -(({dV_dx}) * ({f0_s}) + ({dV_dy}) * ({f1_s}) + ({dV_dz}) * ({f2_s})) = {sos_rhs} := by ring",
        f"    have hnn : 0 ≤ -(({dV_dx}) * ({f0_s}) + ({dV_dy}) * ({f1_s}) + ({dV_dz}) * ({f2_s})) := by rw [hsos]; positivity",
        "    linarith",
        f"end {namespace}",
        f"#print axioms {namespace}.global_ode_lyapunov",
    ]
    return "\n".join(lines) + "\n"


def emit_3d_quartic_lean(A0, A1, p4, s0, s1, namespace="Auto3DQuartic_NoCQLF_V6"):
    """Automatically emit a Lean 4 theorem proving a 3D switched system has NO 3D quadratic CQLF
    yet IS globally safe for ALL infinite words via an exact 6x6 Quartic SOS Lyapunov form!"""
    def _mat3_tuple(A):
        rows = []
        for r in range(3):
            rows.append(f"({A[r][0]} : ℝ) * x + ({A[r][1]} : ℝ) * y + ({A[r][2]} : ℝ) * z")
        return f"({rows[0]}, {rows[1]}, {rows[2]})"

    def _sos_3d(s_terms):
        m2 = ("x ^ 2", "y ^ 2", "z ^ 2", "x * y", "x * z", "y * z")
        parts = []
        for w, lv in s_terms:
            if w != 0:
                lin = " + ".join(f"({c} : ℝ) * ({m})" for c, m in zip(lv, m2) if c != 0)
                parts.append(f"({w} : ℝ) * ({lin}) ^ 2")
        return " + ".join(parts) or "(0 : ℝ)"

    V4_s = _poly_to_lean(p4, ("x", "y", "z"))
    sos0_s = _sos_3d(s0)
    sos1_s = _sos_3d(s1)

    lines = [
        "import Mathlib.Basic.Real.Basic",
        "import Mathlib.Tactic.FinCases",
        "import Mathlib.Tactic.Linarith",
        "import Mathlib.Tactic.Ring",
        "import Mathlib.Tactic.Positivity",
        "import Mathlib.Tactic.NormNum",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 2000000",
        f"namespace {namespace}",
        "noncomputable def A (j : Fin 2) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ",
        f"  | (x, y, z) => match j with | 0 => {_mat3_tuple(A0)} | 1 => {_mat3_tuple(A1)}",
        "noncomputable def applyWord : List (Fin 2) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ",
        "  | [], v => v",
        "  | j :: w, v => applyWord w (A j v)",
        f"noncomputable def V4 : ℝ × ℝ × ℝ → ℝ | (x, y, z) => {V4_s}",
        "theorem no_3d_cqlf :",
        "    ¬ ∃ a b c d e f : ℝ,",
        "      (∀ x y z : ℝ, (x, y, z) ≠ (0, 0, 0) → 0 < a * x ^ 2 + b * x * y + c * y ^ 2 + d * x * z + e * y * z + f * z ^ 2) ∧",
        "      (∀ j : Fin 2, ∀ x y z : ℝ,",
        "        let (x', y', z') := A j (x, y, z)",
        "        a * x' ^ 2 + b * x' * y' + c * y' ^ 2 + d * x' * z' + e * y' * z' + f * z' ^ 2 ≤",
        "        a * x ^ 2 + b * x * y + c * y ^ 2 + d * x * z + e * y * z + f * z ^ 2) := by",
        "  rintro ⟨a, b, c, d, e, f, hpos, hdec⟩",
        "  have hpa : 0 < a := by simpa using hpos 1 0 0 (by norm_num)",
        "  have hpc : 0 < c := by simpa using hpos 0 1 0 (by norm_num)",
        "  have h0 := hdec 0 0 1 0",
        "  have h1 := hdec 1 1 0 0",
        "  simp [A] at h0 h1",
        "  nlinarith",
        "theorem step_dec (j : Fin 2) (v : ℝ × ℝ × ℝ) : V4 (A j v) ≤ V4 v := by",
        "  rcases v with ⟨x, y, z⟩",
        "  fin_cases j",
        "  · have hid : V4 (x, y, z) - V4 (A 0 (x, y, z)) =",
        f"        {sos0_s} := by",
        "      simp [V4, A]; ring",
        "    have hnn : 0 ≤ V4 (x, y, z) - V4 (A 0 (x, y, z)) := by rw [hid]; positivity",
        "    change V4 (A 0 (x, y, z)) ≤ V4 (x, y, z); linarith",
        "  · have hid : V4 (x, y, z) - V4 (A 1 (x, y, z)) =",
        f"        {sos1_s} := by",
        "      simp [V4, A]; ring",
        "    have hnn : 0 ≤ V4 (x, y, z) - V4 (A 1 (x, y, z)) := by rw [hid]; positivity",
        "    change V4 (A 1 (x, y, z)) ≤ V4 (x, y, z); linarith",
        "theorem quartic_3d_all_words_safe (w : List (Fin 2)) (v : ℝ × ℝ × ℝ) :",
        "    V4 (applyWord w v) ≤ V4 v := by",
        "  induction w generalizing v with",
        "  | nil => exact le_rfl",
        "  | cons j tl ih => exact (ih (A j v)).trans (step_dec j v)",
        f"end {namespace}",
        f"#print axioms {namespace}.no_3d_cqlf",
        f"#print axioms {namespace}.quartic_3d_all_words_safe",
    ]
    return "\n".join(lines) + "\n"


def sym2_lift_3d(A):
    """Lift a 3x3 matrix A to its 6x6 action on m2 = (x^2, y^2, z^2, xy, xz, yz)."""
    u = {(1, 0, 0): A[0][0], (0, 1, 0): A[0][1], (0, 0, 1): A[0][2]}
    v = {(1, 0, 0): A[1][0], (0, 1, 0): A[1][1], (0, 0, 1): A[1][2]}
    w = {(1, 0, 0): A[2][0], (0, 1, 0): A[2][1], (0, 0, 1): A[2][2]}
    out_m2 = [poly_mul(u, u), poly_mul(v, v), poly_mul(w, w), poly_mul(u, v), poly_mul(u, w), poly_mul(v, w)]
    L = [[p.get(mon, F(0)) for mon in _M2_3D] for p in out_m2]
    return L


if __name__ == "__main__":
    t0 = time.monotonic()
    # 1. Test 3D Nonlinear Coupled Cubic ODE:
    #    dx/dt = -x - x^3 + y*z,  dy/dt = -y - y^3 - x*z,  dz/dt = -z - z^3
    #    V = (1/2)*(x^2 + y^2 + z^2) => -dV/dt = x^2 + y^2 + z^2 + x^4 + y^4 + z^4 (exact 3D deg2 + deg4 SOS!)
    f_3d = [
        {(1, 0, 0): F(-1), (3, 0, 0): F(-1), (0, 1, 1): F(1)},
        {(0, 1, 0): F(-1), (0, 3, 0): F(-1), (1, 0, 1): F(-1)},
        {(0, 0, 1): F(-1), (0, 0, 3): F(-1)},
    ]
    V_3d = {(2, 0, 0): F(1, 2), (0, 2, 0): F(1, 2), (0, 0, 2): F(1, 2)}
    cert_ode = certify_ode_lyapunov_3d(f_3d, V_3d)
    check(cert_ode is not None and replay_ode_sos_3d(f_3d, V_3d, cert_ode) == "PROVED_ODE_SOS", "3D ODE SOS failed")
    (W6 / "AutoODE_3DCubic_V6.lean").write_text(
        emit_ode_3d_lean(f_3d, V_3d, cert_ode, namespace="AutoODE_3DCubic_V6"), encoding="utf-8"
    )

    # 2. Test 3D Coupled Nonlinear Gyroscopic + Quartic Damping ODE (non-diagonal deg-4 cross terms!):
    #    dx/dt = -x - x^3 - x*y^2 + y*z, dy/dt = -y - y^3 - y*z^2 - x*z, dz/dt = -z - z^3 - z*x^2
    #    -dV/dt = (x^2+y^2+z^2) + x^4 + y^4 + z^4 + x^2 y^2 + y^2 z^2 + z^2 x^2 (full 6x6 Gram matrix!)
    f_3d_cross = [
        {(1, 0, 0): F(-1), (3, 0, 0): F(-1), (1, 2, 0): F(-1), (0, 1, 1): F(1)},
        {(0, 1, 0): F(-1), (0, 3, 0): F(-1), (0, 1, 2): F(-1), (1, 0, 1): F(-1)},
        {(0, 0, 1): F(-1), (0, 0, 3): F(-1), (2, 0, 1): F(-1)},
    ]
    cert_cross = certify_ode_lyapunov_3d(f_3d_cross, V_3d)
    check(cert_cross is not None and replay_ode_sos_3d(f_3d_cross, V_3d, cert_cross) == "PROVED_ODE_SOS", "3D cross ODE failed")

    # 3. Test 3D Discrete Switched NO-CQLF System via 6x6 Symmetric-Square Lift!
    #    Block-diagonal 2D NO-CQLF (b=1) + 3rd coordinate with 1/2 contraction (2 operators in 3D!)
    A0_3d = [[F(1, 2), F(1), F(0)], [F(0), F(1, 2), F(0)], [F(0), F(0), F(1, 2)]]
    A1_3d = [[F(1, 2), F(0), F(0)], [F(-1), F(1, 2), F(0)], [F(0), F(0), F(-1, 2)]]
    L0_6, L1_6 = sym2_lift_3d(A0_3d), sym2_lift_3d(A1_3d)
    # 3D Quartic V4(x,y,z) = x^4 - (5/2)x^3y + (7/4)x^2y^2 + (5/2)xy^3 + y^4 + z^4
    p4_3d = {
        (4, 0, 0): F(1), (3, 1, 0): F(-5, 2), (2, 2, 0): F(7, 4),
        (1, 3, 0): F(5, 2), (0, 4, 0): F(1), (0, 0, 4): F(1),
    }
    P6x6 = _gram_from_deg4_3d(p4_3d, (F(0),) * 6)
    def expand_6x6(M):
        res = {}
        for i in range(6):
            for j in range(6):
                if M[i][j] != 0:
                    mon = tuple(_M2_3D[i][k] + _M2_3D[j][k] for k in range(3))
                    res[mon] = res.get(mon, F(0)) + M[i][j]
        return {m: c for m, c in res.items() if c != 0}
    diff0_p = poly_add(p4_3d, expand_6x6(mat_mul(mat_mul(mat_T(L0_6), P6x6), L0_6)), F(-1))
    diff1_p = poly_add(p4_3d, expand_6x6(mat_mul(mat_mul(mat_T(L1_6), P6x6), L1_6)), F(-1))
    g0_3d, s0_3d = exact_deg4_sos_3d(diff0_p)
    g1_3d, s1_3d = exact_deg4_sos_3d(diff1_p)
    check(s0_3d is not None and s1_3d is not None, "3D NO-CQLF 6x6 Quartic SOS failed")
    (W6 / "Auto3DQuartic_NoCQLF_V6.lean").write_text(
        emit_3d_quartic_lean(A0_3d, A1_3d, p4_3d, s0_3d, s1_3d, namespace="Auto3DQuartic_NoCQLF_V6"),
        encoding="utf-8",
    )

    # 4. 6 Adversarial ODE Tamper Tests -> ALL rejected!
    rejected = []
    for label, fn in [
        ("ode_neg_slack", lambda c: c.__setitem__("const_slack", "-1")),
        ("ode_neg_w2", lambda c: c.__setitem__("deg2_sos", [("-1", c["deg2_sos"][0][1])] + c["deg2_sos"][1:])),
        ("ode_neg_w4", lambda c: c.__setitem__("deg4_sos", [("-1", c["deg4_sos"][0][1])] + c["deg4_sos"][1:])),
        ("ode_bad_d2", lambda c: c.__setitem__("deg2_sos", [])),
        ("ode_bad_d4", lambda c: c.__setitem__("deg4_sos", [])),
        ("ode_wrong_kind", lambda c: c.__setitem__("kind", "bogus")),
    ]:
        bc = deepcopy(cert_ode)
        fn(bc)
        try:
            replay_ode_sos_3d(f_3d, V_3d, bc)
        except ValueError as err:
            rejected.append((label, str(err)))
        else:
            raise RuntimeError(f"Tampered ODE cert accepted: {label}")

    out = dict(
        elapsed_ms=round((time.monotonic() - t0) * 1000, 2),
        ode_3d_cubic="PROVED_ODE_SOS",
        ode_3d_cross="PROVED_ODE_SOS",
        switched_3d_nocqlf_6x6_sos_terms=(len(s0_3d), len(s1_3d)),
        tampered_ode_rejected=len(rejected),
    )
    (W6 / "v6_report.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))
