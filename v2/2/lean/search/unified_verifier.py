"""Unified Exact-Rational Positivity Verifier & Lean 4 Proof Emitter (v1.2.3).

Combines previously separate cores into a single zero-dependency CLI tool:
  - Stage 0: Fast shallow counterexample & higher-order polynomial Jordan ray refutation
  - Stage 1a: Exact Phase-I Bland simplex real-row cone closure + Farkas sharpness
  - Stage 1b: Dominant rational spectral limit-row chain synthesis (rho^n * n^k)
              + exact finite counterexample word extraction (`limit_witness`)
  - Stage 2: Exact-rational curved/nonlinear SOS synthesis:
      * 3D complex-conjugate-root hybrid recurrence solver
      * Pivoted LDL^T ellipsoidal Lyapunov / switched CQLF SOS
      * Homogeneous quadratic cone S-procedure
      * Continuous-time 3D polynomial ODE Lie-derivative SOS
  - Stage 3: Auto-Lean 4 emitter targeting `UnifiedPositivityKernel`

CLI:
  python unified_verifier.py solve <problem.json> [--out cert.json] [--emit-lean AutoProof.lean]
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import time
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC_ROOT = ROOT / "sources"
MATH_LIMITS = SRC_ROOT / "limits"
V2_DIR = SRC_ROOT / "v2"
V3_DIR = SRC_ROOT / "v3"
V6_DIR = SRC_ROOT / "v6"

for p in (str(ROOT), str(MATH_LIMITS), str(V2_DIR), str(V3_DIR), str(V6_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import limits as L  # noqa: E402
import ode_and_3d_sos_v6 as ode6  # noqa: E402
from criteria_v2 import search_v2, staircase_v2  # noqa: E402
from emit_lean_v3 import emit_v3  # noqa: E402
from sos_engine import certify_ellipsoid_safety, certify_quadratic_cone, synthesize_hybrid_complex_3d  # noqa: E402
from unified_replay import MAX_JSON_BYTES, _parse_poly, load_json_strict, replay_unified  # noqa: E402
from universal_v3 import _discover_poly_jordan_refutation  # noqa: E402

_LEAN_NS_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")


def _validate_namespace(namespace: str) -> str:
    if not _LEAN_NS_RE.fullmatch(namespace):
        raise ValueError(f"Invalid Lean namespace identifier: {namespace!r}")
    return namespace


def _normalize_single_output_problem(problem: dict) -> dict:
    p = dict(problem)
    if "output" not in p and "outputs" in p:
        p["output"] = p["outputs"][0]
    return p


def solve_unified(
    problem: dict,
    max_rows: int = 40,
    max_trials: int = 50000,
    power_len: int = 2,
) -> dict:
    """Solve positivity/safety/invariance problem across Stages 0 -> 1a -> 1b -> 2."""
    t0 = time.monotonic()
    note: dict = {}

    # Stage 2c: Continuous-time 3D polynomial ODE Lyapunov SOS
    if "vector_field" in problem and "lyapunov" in problem:
        f_vec = [_parse_poly(comp) for comp in problem["vector_field"]]
        v_poly = _parse_poly(problem["lyapunov"])
        cert = ode6.certify_ode_lyapunov_3d(f_vec, v_poly)
        if cert is not None:
            cert["stage"] = "Stage 2c (Continuous-Time ODE SOS)"
            cert["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
            replay_unified(problem, cert)
            return cert
        return {"kind": "unknown", "stage": "Stage 2c", "reason": "exact rational ODE SOS not found"}

    # Special staircase exact chromatic decision query
    if problem.get("kind") == "staircase":
        res = staircase_v2(problem["h"], problem["L"], problem["k"], problem.get("ratio"))
        res["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
        return res

    # Stage 2b: Homogeneous quadratic cone invariance (S-procedure)
    if "quadratic_output" in problem:
        mats = [[[F(x) for x in row] for row in mat] for mat in problem["steps"]]
        Q = [[F(x) for x in row] for row in problem["quadratic_output"]]
        x0 = [F(x) for x in problem["initial"]] if "initial" in problem else None
        cert = certify_quadratic_cone(mats, Q, init=x0)
        if cert is not None:
            cert["stage"] = "Stage 2b (Quadratic Cone S-Procedure)"
            cert["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
            if note:
                cert.update(note)
            replay_unified(problem, cert)
            return cert
        return {"kind": "unknown", "stage": "Stage 2b", "reason": "no exact quadratic S-procedure multiplier", **note}

    # Normalize matrix/output representation
    p_lim = _normalize_single_output_problem(problem)
    is_single_output = "outputs" not in problem or len(problem["outputs"]) == 1
    has_affine = any(k in problem for k in ("output_offset", "output_offsets", "affine_biases"))

    # Stage 0: Fast shallow counterexample & higher-order polynomial Jordan ray refutation
    # (only for homogeneous linear problems without affine offsets or biases)
    if "initial" in p_lim and not has_affine:
        steps_f = [[[F(x) for x in row] for row in mat] for mat in p_lim["steps"]]
        outs_f = [[F(x) for x in p_lim["output"]]]
        init_f = [F(x) for x in p_lim["initial"]]
        # Quick direct negative at length 0
        if sum(a * b for a, b in zip(outs_f[0], init_f)) < 0:
            cert = {"kind": "witness", "output_index": 0, "word": [], "value": str(sum(a * b for a, b in zip(outs_f[0], init_f)))}
            cert["stage"] = "Stage 0 (Immediate Witness)"
            cert["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
            if note:
                cert.update(note)
            replay_unified(problem, cert)
            return cert
        jcert = _discover_poly_jordan_refutation(steps_f, outs_f, init_f, max_order=6)
        if jcert is not None:
            jcert["stage"] = "Stage 0 (Higher-Order Polynomial Jordan Refutation)"
            jcert["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
            if note:
                jcert.update(note)
            replay_unified(problem, jcert)
            return jcert

    # Stage 1a: Exact real-row polyhedral cone closure + 1-letter rays + Farkas sharpness
    # (homogeneous or multi-output; skip singular output_offset handled by Stage 2d)
    if "output_offset" not in problem:
        c1a = search_v2(dict(problem), max_rows=max_rows)
        if c1a.get("kind") in ("closed", "closed_with_rays", "witness", "ray_refutation"):
            c1a["stage"] = "Stage 1a (Real-Row Cone / Farkas / 1-Letter Ray)"
            c1a["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
            if note:
                c1a.update(note)
            replay_unified(problem, c1a)
            return c1a

    # Stage 1b: Dominant rational spectral limit-row cone closure (`rho^n * n^k` chains + `certified_step`)
    if is_single_output and not has_affine:
        c1b = L.search(p_lim, max_rows=max_rows, max_trials=max_trials, power_len=power_len)
        if c1b.get("kind") == "closed":
            verdict, _ = L.replay(p_lim, c1b)
            if verdict == "NEGATIVE ROW" and "initial" in p_lim:
                w = L.witness(p_lim, c1b)
                w["kind"] = "limit_witness"
                w["stage"] = "Stage 1b (Limit-Row Exact Counterexample Word)"
                w["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
                if note:
                    w.update(note)
                replay_unified(p_lim, w)
                return w
            c1b["kind"] = "limit_closed"
            c1b["stage"] = "Stage 1b (Spectral Limit-Row Cone)"
            c1b["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
            if note:
                c1b.update(note)
            replay_unified(p_lim, c1b)
            return c1b

    # Stage 2a: Hybrid 3D complex-conjugate-root recurrence solver
    if is_single_output and not has_affine and len(p_lim["steps"]) == 1 and len(p_lim["output"]) == 3:
        A0 = [[F(x) for x in row] for row in p_lim["steps"][0]]
        g0 = [F(x) for x in p_lim["output"]]
        x0 = [F(x) for x in p_lim["initial"]] if "initial" in p_lim else None
        hcert = synthesize_hybrid_complex_3d(A0, g0, x0)
        if hcert is not None:
            hcert["stage"] = "Stage 2a (Hybrid Complex-Conjugate Cone)"
            hcert["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
            if note:
                hcert.update(note)
            replay_unified(p_lim, hcert)
            return hcert

    # Stage 2d: Exact-rational SOS ellipsoidal Lyapunov / switched CQLF safety
    if is_single_output and "output_offset" in p_lim and "affine_biases" not in problem and "output_offsets" not in problem:
        mats = [[[F(x) for x in row] for row in mat] for mat in p_lim["steps"]]
        g0 = [F(x) for x in p_lim["output"]]
        off = F(p_lim["output_offset"])
        x0 = [F(x) for x in p_lim["initial"]] if "initial" in p_lim else None
        ecert = certify_ellipsoid_safety(mats, g0, off, init=x0)
        if ecert is not None:
            ecert["stage"] = "Stage 2d (Exact SOS Ellipsoid / Switched CQLF)"
            ecert["elapsed_ms"] = round((time.monotonic() - t0) * 1000, 2)
            if note:
                ecert.update(note)
            replay_unified(p_lim, ecert)
            return ecert

    return {
        "kind": "unknown",
        "stage": "exhausted",
        "reason": "no exact rational cone, limit-row, hybrid complex, or SOS certificate found within budget",
        "elapsed_ms": round((time.monotonic() - t0) * 1000, 2),
        **note,
    }


def emit_limit_closed_lean(problem: dict, cert: dict, namespace: str = "AutoLimitProof") -> str:
    """Emit a self-contained Lean 4 proof importing `UnifiedPositivityKernel` for a `limit_closed` cert."""
    p_lim = _normalize_single_output_problem(problem)
    steps, g = L.read(p_lim)
    n = len(g)
    r_cnt = len(steps)
    m = len(cert["rows"])
    rows = L.rows_of(steps, g, cert["rows"])

    def _vec_lit(v) -> str:
        return "![" + ", ".join(f"({x} : ℝ)" for x in v) + "]"

    # Explicit `Fin n → ℝ` linear maps using `Matrix.mulVecLin`
    lines = [
        "import UnifiedPositivityKernel",
        "import Mathlib.Data.Matrix.Mul",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 2500000",
        "open scoped BigOperators",
        "open Filter Topology Finset",
        f"namespace {namespace}",
        f"abbrev Vec := Fin {n} → ℝ",
        f"noncomputable def stepMat : Fin {r_cnt} → Matrix (Fin {n}) (Fin {n}) ℝ",
    ]
    for j, mat in enumerate(steps):
        row_strs = ["![" + ", ".join(f"({mat[r][c]} : ℝ)" for c in range(n)) + "]" for r in range(n)]
        lines.append(f"  | {j} => ![" + ", ".join(row_strs) + "]")
    lines += [
        f"noncomputable def T (a : Fin {r_cnt}) : Module.End ℝ Vec := (stepMat a).transpose.mulVecLin",
        f"noncomputable def gRow : Vec := {_vec_lit(g)}",
        f"noncomputable def R : Fin {m} → Vec",
    ]
    for i, r in enumerate(rows):
        lines.append(f"  | {i} => {_vec_lit(r)}")
    lines += [
        f"noncomputable def Ccoef : Fin {r_cnt} → Fin {m} → Fin {m} → ℝ",
    ]
    for a in range(r_cnt):
        for j in range(m):
            c_vec = cert["coefficients"][j][a]
            lines.append(f"  | {a}, {j} => {_vec_lit(c_vec)}")
    lines += [
        f"lemma step_closure (a : Fin {r_cnt}) (j : Fin {m}) :",
        f"    (∀ l : Fin {m}, 0 ≤ Ccoef a j l) ∧ T a (R j) = ∑ l : Fin {m}, Ccoef a j l • R l := by",
        "  refine ⟨?_, ?_⟩",
        "  · intro l; fin_cases a <;> fin_cases j <;> fin_cases l <;> norm_num [Ccoef]",
        "  · funext i; fin_cases a <;> fin_cases j <;> fin_cases i <;> "
        "simp [T, stepMat, R, Ccoef, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num",
        "lemma row_certified (j : Fin " + str(m) + ") : LimitRows.Certified T gRow (R j) := by",
        "  fin_cases j",
    ]
    for idx, d in enumerate(cert["rows"]):
        if "word" in d:
            # IMPORTANT: limits.pull applies words left-to-right (g * A_{w0} * A_{w1} ...),
            # whereas LimitRows.walk uses List.foldl (T w_last (... (T w_0 g))).
            # Wait: T a v = v * A_a, so foldl applies w_0 first, then w_1:
            #   walk [w0, w1] = T w1 (T w0 g) = g * A_{w0} * A_{w1}.
            # Check: limits.pull([0,1]) applies w[-1] first: pull = foldr! So reverse word.
            w_lit = "[" + ", ".join(str(x) for x in reversed(d["word"])) + "]"
            lines += [
                f"  · have h := LimitRows.word_certified T gRow {w_lit}",
                f"    have heq : LimitRows.walk T gRow {w_lit} = R {idx} := by",
                "      funext i; fin_cases i <;> simp [LimitRows.walk, T, stepMat, gRow, R, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num",
                "    rw [heq] at h; exact h",
            ]
        elif "image" in d:
            src_i, step_j = d["image"]
            # handled recursively by referring to earlier certified rows via explicit helper
            return emit_v3_fallback_error("image-of-limit emitted via replay; use LimitRows.lean direct template")
        else:
            return emit_v3_fallback_error("limit chain emitted via replay; use LimitRows.lean direct template")
    lines += [
        "theorem exact_finite_test (x : Vec) :",
        "    (∀ w : List (Fin " + str(r_cnt) + "), 0 ≤ ∑ i, x i * LimitRows.walk T gRow w i) ↔",
        "    ∀ j : Fin " + str(m) + ", 0 ≤ ∑ i, x i * R j i := by",
        "  let φ : Vec →ₗ[ℝ] ℝ := ∑ i : Fin " + str(n) + ", (x i) • LinearMap.proj i",
        "  have hφ : ∀ v : Vec, φ v = ∑ i, x i * v i := by",
        "    intro v; simp [φ, smul_eq_mul]",
        "  have hcrit := LimitRows.exact_criterion T gRow R",
        f"    ⟨fun j => if j = 0 then 1 else 0, fun j => by split_ifs <;> norm_num, by funext i; simp [gRow, R]⟩",
        "    (fun a j => ⟨Ccoef a j, (step_closure a j).1, (step_closure a j).2⟩)",
        "    row_certified φ",
        "  simpa [hφ] using hcrit",
        f"end {namespace}",
        f"#print axioms {namespace}.exact_finite_test",
    ]
    return "\n".join(lines) + "\n"


def emit_v3_fallback_error(msg: str) -> str:
    raise NotImplementedError(msg)


def _fmt_poly_lean_3d(p: dict[tuple[int, int, int], F]) -> str:
    terms = []
    for (e0, e1, e2), c in sorted(p.items()):
        facs = [f"({c} : ℝ)"]
        for var, e in (("x", e0), ("y", e1), ("z", e2)):
            if e == 1:
                facs.append(var)
            elif e > 1:
                facs.append(f"{var} ^ {e}")
        terms.append(" * ".join(facs))
    return " + ".join(terms) or "(0 : ℝ)"


def emit_ode_3d_lean_safe(problem: dict, cert: dict, namespace: str = "AutoODE3D") -> str:
    """Emit a self-contained Lean 4 theorem proving the EXACT Lie derivative of V along f is <= 0.

    Unlike legacy emitters, Lean itself kernel-verifies:
      1. The exact partial derivatives `HasDerivAt` of `V` with respect to `x`, `y`, and `z`,
      2. The exact algebraic identity `-(dVdx * f0 + dVdy * f1 + dVdz * f2) = SOS`, and
      3. Therefore `dVdx x y z * f0 x y z + dVdy x y z * f1 x y z + dVdz x y z * f2 x y z <= 0`
         everywhere in R^3 (zero Python trust gap for V, f, or partial derivatives!).
    """
    _validate_namespace(namespace)
    replay_unified(problem, cert)
    f_vec = [_parse_poly(comp) for comp in problem["vector_field"]]
    v_poly = _parse_poly(problem["lyapunov"])
    dv_dx = ode6.poly_deriv(v_poly, 0)
    dv_dy = ode6.poly_deriv(v_poly, 1)
    dv_dz = ode6.poly_deriv(v_poly, 2)

    m2_exprs = ["x ^ 2", "y ^ 2", "z ^ 2", "x * y", "x * z", "y * z"]

    def _lin_str(lv, basis) -> str:
        parts = [f"({F(c)} : ℝ) * ({b})" for c, b in zip(lv, basis) if F(c) != 0]
        return " + ".join(parts) or "(0 : ℝ)"

    sos_parts = []
    for w, lv in cert["deg2_sos"]:
        wf = F(w)
        if wf != 0:
            sos_parts.append(f"({wf} : ℝ) * ({_lin_str(lv, ['x', 'y', 'z'])}) ^ 2")
    for w, lv in cert["deg4_sos"]:
        wf = F(w)
        if wf != 0:
            sos_parts.append(f"({wf} : ℝ) * ({_lin_str(lv, m2_exprs)}) ^ 2")
    c0f = F(cert["const_slack"])
    if c0f != 0:
        sos_parts.append(f"({c0f} : ℝ)")
    sos_expr = " + ".join(sos_parts) or "(0 : ℝ)"

    def _deriv_proof_clean(var_idx: int, d_def_name: str) -> list[str]:
        vname = ("x", "y", "z")[var_idx]
        items = sorted(v_poly.items())
        def _mono_h(m: tuple[int, int, int], c: F) -> str:
            e = m[var_idx]
            vars_ = ("x", "y", "z")
            other_facs = []
            for vi, ev in enumerate(m):
                if vi != var_idx and ev > 0:
                    other_facs.append(vars_[vi] if ev == 1 else f"{vars_[vi]} ^ {ev}")
            coeff_expr = " * ".join([f"({c} : ℝ)"] + other_facs)
            if e == 0:
                return f"(hasDerivAt_const {vname} ({coeff_expr}))"
            if e == 1:
                return f"((hasDerivAt_id {vname}).const_mul ({coeff_expr}))"
            return f"(((hasDerivAt_id {vname}).pow {e}).const_mul ({coeff_expr}))"

        acc_h = _mono_h(items[0][0], items[0][1])
        for m, c in items[1:]:
            acc_h = f"({acc_h}.add {_mono_h(m, c)})"
        fun_call = "V s y z" if var_idx == 0 else ("V x s z" if var_idx == 1 else "V x y s")
        return [
            f"theorem hasDeriv_{d_def_name} (x y z : ℝ) : HasDerivAt (fun s => {fun_call}) ({d_def_name} x y z) {vname} := by",
            f"  have h0 := {acc_h}",
            f"  refine (h0.congr_deriv (by dsimp [{d_def_name}] <;> ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)",
            f"  dsimp [V, Pi.add_apply, Pi.pow_apply, id_eq] <;> ring",
        ]

    lines = [
        "import Mathlib.Analysis.Calculus.Deriv.Add",
        "import Mathlib.Analysis.Calculus.Deriv.Mul",
        "import Mathlib.Analysis.Calculus.Deriv.Pow",
        "import Mathlib.Tactic.Ring",
        "import Mathlib.Tactic.Positivity",
        "import Mathlib.Tactic.Linarith",
        "set_option autoImplicit false",
        "set_option linter.unusedVariables false",
        "set_option linter.unusedTactic false",
        "set_option linter.unnecessarySeqFocus false",
        "set_option linter.unreachableTactic false",
        "set_option maxHeartbeats 2000000",
        f"namespace {namespace}",
        "noncomputable section",
        f"def V (x y z : ℝ) : ℝ := {_fmt_poly_lean_3d(v_poly)}",
        f"def f0 (x y z : ℝ) : ℝ := {_fmt_poly_lean_3d(f_vec[0])}",
        f"def f1 (x y z : ℝ) : ℝ := {_fmt_poly_lean_3d(f_vec[1])}",
        f"def f2 (x y z : ℝ) : ℝ := {_fmt_poly_lean_3d(f_vec[2])}",
        f"def dVdx (x y z : ℝ) : ℝ := {_fmt_poly_lean_3d(dv_dx)}",
        f"def dVdy (x y z : ℝ) : ℝ := {_fmt_poly_lean_3d(dv_dy)}",
        f"def dVdz (x y z : ℝ) : ℝ := {_fmt_poly_lean_3d(dv_dz)}",
        *_deriv_proof_clean(0, "dVdx"),
        *_deriv_proof_clean(1, "dVdy"),
        *_deriv_proof_clean(2, "dVdz"),
        "def lieDeriv (x y z : ℝ) : ℝ := dVdx x y z * f0 x y z + dVdy x y z * f1 x y z + dVdz x y z * f2 x y z",
        "theorem lie_derivative_nonpos (x y z : ℝ) : lieDeriv x y z ≤ 0 := by",
        f"  have h_id : -lieDeriv x y z = {sos_expr} := by",
        "    dsimp [lieDeriv, dVdx, dVdy, dVdz, f0, f1, f2]; ring",
        "  have h_nn : 0 ≤ -lieDeriv x y z := by",
        "    rw [h_id]; positivity",
        "  linarith",
        "end",
        f"end {namespace}",
        f"#print axioms {namespace}.hasDeriv_dVdx",
        f"#print axioms {namespace}.hasDeriv_dVdy",
        f"#print axioms {namespace}.hasDeriv_dVdz",
        f"#print axioms {namespace}.lie_derivative_nonpos",
    ]
    return "\n".join(lines) + "\n"


def emit_lean_unified(problem: dict, cert: dict, namespace: str = "AutoUnifiedProof") -> str:
    """Emit a Lean 4 theorem importing `UnifiedPositivityKernel` (or Mathlib for ODE) for supported verified certificates."""
    _validate_namespace(namespace)
    replay_unified(problem, cert)
    kind = cert["kind"]
    if kind == "ode_sos_lyapunov_3d":
        return emit_ode_3d_lean_safe(problem, cert, namespace=namespace)
    if kind in ("closed", "sos_ellipsoid", "sos_quadratic_cone"):
        src = emit_v3(problem, cert, namespace=namespace)
        return src.replace("import FiniteCriteriaV3", "import UnifiedPositivityKernel")
    if kind == "limit_closed":
        return emit_limit_closed_lean(problem, cert, namespace=namespace)
    raise ValueError(f"Auto-Lean emitter not implemented for certificate kind: {kind}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Unified Exact-Rational Positivity Verifier")
    sub = parser.add_subparsers(dest="cmd", required=True)
    ps = sub.add_parser("solve", help="Synthesize and independently verify an exact certificate")
    ps.add_argument("problem", type=Path)
    ps.add_argument("--out", type=Path, default=None)
    ps.add_argument("--emit-lean", type=Path, default=None)
    ps.add_argument("--namespace", type=str, default="AutoUnifiedProof")
    ps.add_argument("--max-rows", type=int, default=40)
    ps.add_argument("--max-trials", type=int, default=50000)
    ps.add_argument("--power-len", type=int, default=2)
    args = parser.parse_args()

    if args.problem.stat().st_size > MAX_JSON_BYTES:
        raise ValueError(f"problem JSON exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})")
    problem = load_json_strict(args.problem.read_text(encoding="utf-8"))
    cert = solve_unified(
        problem,
        max_rows=args.max_rows,
        max_trials=args.max_trials,
        power_len=args.power_len,
    )
    if args.out is not None:
        args.out.write_text(json.dumps(cert, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    if args.emit_lean is not None and cert["kind"] != "unknown":
        lean_src = emit_lean_unified(problem, cert, namespace=args.namespace)
        args.emit_lean.write_text(lean_src, encoding="utf-8")
    print(json.dumps(cert, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
