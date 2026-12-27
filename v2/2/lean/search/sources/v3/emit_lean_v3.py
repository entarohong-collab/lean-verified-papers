"""Automatic Lean 4 theorem emitter for Universal Verifier v3:
  - Layer 1: Polyhedral cone closure + automatic Farkas sharpness (via emit_lean_v2)
  - Layer 3a: Exact rational SOS Ellipsoidal Lyapunov & Switched CQLF theorems
  - Layer 3b: Exact rational SOS Homogeneous Quadratic Cone S-procedure theorems
  - Layer 5: External heuristic polynomial invariants upgraded to Lean 4 proofs!"""
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "finite_criteria_v2"))
from emit_lean_v2 import emit_v2
from replay_v2 import num
from replay_v3 import replay_v3


def _lin_expr(coeffs, var="y"):
    terms = [f"({c} : ℝ) * {var}.z{i}" for i, c in enumerate(coeffs) if num(c) != 0]
    return " + ".join(terms) or "(0 : ℝ)"


def _quad_expr(M, var="y"):
    n = len(M)
    terms = []
    for i in range(n):
        for j in range(n):
            c = num(M[i][j])
            if c != 0:
                if i == j:
                    terms.append(f"({c} : ℝ) * {var}.z{i} ^ 2")
                else:
                    terms.append(f"({c} : ℝ) * {var}.z{i} * {var}.z{j}")
    return " + ".join(terms) or "(0 : ℝ)"


def _sos_expr(sos_terms, var="y"):
    parts = []
    for w, lv in sos_terms:
        if num(w) != 0:
            parts.append(f"({w} : ℝ) * ({_lin_expr(lv, var)}) ^ 2")
    return " + ".join(parts) or "(0 : ℝ)"


def _affine_sos_expr(out_sos, slack, var="y"):
    parts = []
    for w, lv, c in out_sos:
        if num(w) != 0:
            inner = _lin_expr(lv, var)
            if num(c) != 0:
                inner = f"({inner} + ({c} : ℝ))"
            parts.append(f"({w} : ℝ) * ({inner}) ^ 2")
    if num(slack) != 0:
        parts.append(f"({slack} : ℝ)")
    return " + ".join(parts) or "(0 : ℝ)"


def emit_v3(problem, cert, namespace="AutoV3"):
    kind = cert.get("kind")
    if kind == "closed":
        return emit_v2(problem, cert, namespace=namespace).replace("import FiniteCriteriaV2", "import FiniteCriteriaV3")

    verdict = replay_v3(problem, cert)

    if kind == "sos_ellipsoid":
        steps = problem["steps"]
        g = problem["output"]
        offset = problem.get("output_offset", 0)
        n = len(g)
        P = cert["P"]
        R2 = cert["R2"]
        lam = cert["lambda_"]
        lines = [
            "import FiniteCriteriaV3",
            "set_option autoImplicit false",
            "set_option maxHeartbeats 2000000",
            f"namespace {namespace}",
            "structure State where",
        ]
        lines += [f"  z{i} : ℝ" for i in range(n)]
        lines += ["inductive Op where"] + [f"  | a{i}" for i in range(len(steps))]
        lines += ["noncomputable def step : Op → State → State"]
        for i, mat in enumerate(steps):
            lines += [f"  | .a{i}, y => ⟨" + ", ".join(_lin_expr(row, "y") for row in mat) + "⟩"]
        lines += [
            f"def safe (y : State) := 0 ≤ {_lin_expr(g, 'y')} + ({offset} : ℝ)",
            f"noncomputable def V (y : State) := {_quad_expr(P, 'y')}",
            f"theorem result (x : State) (hx : V x ≤ ({R2} : ℝ)) : Paths.Always step safe x := by",
            f"  refine Paths.quadratic_lyapunov_safety (V := V) (R2 := ({R2} : ℝ)) ?_ ?_ hx",
            "  · intro a y",
            "    cases a",
        ]
        for j, s_terms in enumerate(cert["step_sos"]):
            sos_s = _sos_expr(s_terms, "y")
            if sos_s == "(0 : ℝ)":
                lines += [
                    f"    · have hsos : V y - V (step .a{j} y) = (0 : ℝ) := by dsimp [V, step]; ring",
                    "      linarith",
                ]
            else:
                lines += [
                    f"    · have hsos : V y - V (step .a{j} y) = {sos_s} := by dsimp [V, step]; ring",
                    f"      have hnn : 0 ≤ V y - V (step .a{j} y) := by rw [hsos]; positivity",
                    "      linarith",
                ]
        out_s = _affine_sos_expr(cert["output_sos"], cert["slack"], "y")
        lines += [
            "  · intro y hy",
            f"    have hsos : ({_lin_expr(g, 'y')} + ({offset} : ℝ)) - ({lam} : ℝ) * (({R2} : ℝ) - V y) = {out_s} := by",
            "      dsimp [V]; ring",
            f"    have hnn : 0 ≤ ({_lin_expr(g, 'y')} + ({offset} : ℝ)) - ({lam} : ℝ) * (({R2} : ℝ) - V y) := by",
            "      rw [hsos]; positivity",
            f"    have hrem : 0 ≤ ({lam} : ℝ) * (({R2} : ℝ) - V y) := by",
            f"      have : 0 ≤ ({R2} : ℝ) - V y := by linarith",
            "      positivity",
            "    dsimp [safe]; linarith",
            f"end {namespace}",
            f"#print axioms {namespace}.result",
        ]
        return "\n".join(lines) + "\n"

    if kind == "sos_quadratic_cone":
        steps = problem["steps"]
        Q = problem["quadratic_output"]
        n = len(Q)
        lines = [
            "import FiniteCriteriaV3",
            "set_option autoImplicit false",
            "set_option maxHeartbeats 2000000",
            f"namespace {namespace}",
            "structure State where",
        ]
        lines += [f"  z{i} : ℝ" for i in range(n)]
        lines += ["inductive Op where"] + [f"  | a{i}" for i in range(len(steps))]
        lines += ["noncomputable def step : Op → State → State"]
        for i, mat in enumerate(steps):
            lines += [f"  | .a{i}, y => ⟨" + ", ".join(_lin_expr(row, "y") for row in mat) + "⟩"]
        lines += [
            f"noncomputable def Q (y : State) := {_quad_expr(Q, 'y')}",
            "noncomputable def alpha : Op → ℝ",
        ]
        for j, a_val in enumerate(cert["alphas"]):
            lines += [f"  | .a{j} => ({a_val} : ℝ)"]
        lines += [
            "theorem result (x : State) (hx : 0 ≤ Q x) : Paths.Always step (fun y => 0 ≤ Q y) x := by",
            "  refine Paths.quadratic_cone_invariant (Q := Q) (alpha := alpha) ?_ ?_ (fun _ h => h) hx",
            "  · intro a; cases a <;> dsimp [alpha] <;> norm_num",
            "  · intro a y",
            "    cases a",
        ]
        for j, s_terms in enumerate(cert["step_sos"]):
            sos_s = _sos_expr(s_terms, "y")
            if sos_s == "(0 : ℝ)":
                lines += [
                    f"    · have hsos : Q (step .a{j} y) - alpha .a{j} * Q y = (0 : ℝ) := by dsimp [Q, alpha, step]; ring",
                    "      linarith",
                ]
            else:
                lines += [
                    f"    · have hsos : Q (step .a{j} y) - alpha .a{j} * Q y = {sos_s} := by dsimp [Q, alpha, step]; ring",
                    f"      have hnn : 0 ≤ Q (step .a{j} y) - alpha .a{j} * Q y := by rw [hsos]; positivity",
                    "      linarith",
                ]
        lines += [f"end {namespace}", f"#print axioms {namespace}.result"]
        return "\n".join(lines) + "\n"

    raise ValueError(f"Lean emission not implemented for kind={kind} (verdict={verdict})")


def emit_external_poly_invariant(poly_terms, ops_lean_exprs, namespace="AutoExternalInv"):
    """Emit a Lean 4 theorem proving that a candidate polynomial invariant
    (format [[e0, e1, e2, coeff], ...]) is invariant under all arbitrary words of nonlinear ops!"""
    def monom(e0, e1, e2, coeff, var="y"):
        factors = [f"({coeff} : ℤ)"]
        if e0:
            factors.append(f"{var}.z0 ^ {e0}" if e0 > 1 else f"{var}.z0")
        if e1:
            factors.append(f"{var}.z1 ^ {e1}" if e1 > 1 else f"{var}.z1")
        if e2:
            factors.append(f"{var}.z2 ^ {e2}" if e2 > 1 else f"{var}.z2")
        return " * ".join(factors)

    poly_str = " + ".join(monom(e0, e1, e2, c) for e0, e1, e2, c in poly_terms if c != 0) or "(0 : ℤ)"
    lines = [
        "import FiniteCriteriaV3",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 2000000",
        f"namespace {namespace}",
        "structure State where",
        "  z0 : ℤ",
        "  z1 : ℤ",
        "  z2 : ℤ",
        "inductive Op where",
    ]
    lines += [f"  | op{i}" for i in range(len(ops_lean_exprs))]
    lines += ["def step : Op → State → State"]
    for i, expr in enumerate(ops_lean_exprs):
        lines += [f"  | .op{i}, y => {expr}"]
    lines += [
        f"def invPoly (y : State) : ℤ := {poly_str}",
        "theorem external_invariant_proved (x : State) (c : ℤ) (hc : invPoly x = c) :",
        "    Paths.Always step (fun y => invPoly y = c) x := by",
        "  refine Paths.induction_bound (inv := fun (y : State) => invPoly y = c) (fun _ h => h) ?_ hc",
        "  intro a y hy",
        "  cases a",
    ]
    for i in range(len(ops_lean_exprs)):
        lines += [
            f"  · have h : invPoly (step .op{i} y) = invPoly y := by dsimp [invPoly, step]; ring",
            "    rw [h, hy]",
        ]
    lines += [f"end {namespace}", f"#print axioms {namespace}.external_invariant_proved"]
    return "\n".join(lines) + "\n"
