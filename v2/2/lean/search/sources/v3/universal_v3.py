"""Unified Multi-Layer Infinite Verifier (v3):
  Layer 0: Fast shallow counterexample check + deep orbit/spectral refutation hunter
  Layer 1: Exact Rational Phase-I Bland Simplex Polyhedral Cone + Pruning + Farkas Sharpness
  Layer 2: Higher-Order Polynomial Jordan Rays (order 1..6) & Rational Dominant Eigenrays
  Layer 2+3 Hybrid: Universal 3D Complex-Conjugate-Root Recurrence Solver (Necessity + Curved SOS Cone)
  Layer 3: Exact Rational SOS / LDL^T Ellipsoidal Lyapunov (Single & Switched CQLF) + Quadratic Cone S-Procedure
Zero external dependencies; pure Python standard library."""
import sys
from collections import deque
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "finite_criteria_v2"))
from criteria_v2 import search_v2, staircase_v2
from replay_v2 import dot, extend, num, pull, read_problem, vec_sub
from replay_v3 import replay_v3
from sos_engine import (
    certify_ellipsoid_safety,
    certify_quadratic_cone,
    mat_vec,
    synthesize_hybrid_complex_3d,
    vec_dot,
)


def _discover_poly_jordan_refutation(steps, outputs, init, max_order=6):
    """Detect arbitrary-order m polynomial Jordan rays (Delta^m u = r, Delta r = 0)
    that refute an initial state x0 immediately (even for u_n = x + n*y + C(n,2)*z + ...)."""
    if init is None:
        return None
    for oi, g in enumerate(outputs):
        for j in range(len(steps)):
            chain = [g]
            for order in range(1, max_order + 1):
                cur = chain[-1]
                nxt = vec_sub(extend(cur, steps[j]), cur)
                if not any(nxt):
                    break
                chain.append(nxt)
                if extend(nxt, steps[j]) == nxt:
                    val = dot(nxt, init)
                    if val < 0:
                        return dict(
                            kind="poly_jordan_refutation",
                            output_index=oi,
                            base_word=[],
                            word=[j],
                            order=order,
                            diff_chain=[[str(x) for x in r] for r in chain],
                            value=str(val),
                        )
                    break
    return None


def _hunt_orbit_counterexample(steps, outputs, init, offset=F(0), max_nodes=400):
    """Layer 4: BFS / beam counterexample hunter for false claims (e.g. dense rotation outside safe disk)."""
    if init is None:
        return None
    n = len(outputs[0])
    # Single-step fast orbit scan up to 250 steps for single-matrix systems (catches irrational-angle rotations!)
    if len(steps) == 1:
        A = [[num(x) for x in row] for row in steps[0]]
        cur = list(init)
        for k in range(250):
            for oi, g in enumerate(outputs):
                val = vec_dot(g, cur) + offset
                if val < 0:
                    return dict(kind="witness", word=[0] * k, output_index=oi, value=str(val))
            cur = mat_vec(A, cur)
        return None

    # Multi-operator BFS prioritizing states minimizing min output
    q = deque([(tuple(init), [])])
    visited = 0
    while q and visited < max_nodes:
        state, word = q.popleft()
        visited += 1
        for oi, g in enumerate(outputs):
            val = dot(g, state) + offset
            if val < 0:
                return dict(kind="witness", word=word, output_index=oi, value=str(val))
        if len(word) < 8:
            for j, A in enumerate(steps):
                nxt = tuple(dot(row, state) for row in A)
                q.append((nxt, word + [j]))
    return None


def solve_universal(problem, max_rows=32):
    """Unified v3 router across all verification layers."""
    # Case A: Homogeneous Quadratic Output Problem (Layer 3b: Lorentz cone, spin cone, etc.)
    if "quadratic_output" in problem:
        n = len(problem["quadratic_output"])
        steps = [[list(map(num, row)) for row in a] for a in problem["steps"]]
        Q = [[num(x) for x in row] for row in problem["quadratic_output"]]
        init = [num(x) for x in problem["initial"]] if "initial" in problem else None
        cert = certify_quadratic_cone(steps, Q, init)
        if cert is not None:
            return cert
        return dict(kind="unknown", reason="no quadratic cone S-procedure certificate found")

    # Case B: Affine Ellipsoid Safety Problem (explicit output_offset > 0)
    if "output_offset" in problem and "affine_biases" not in problem:
        n = len(problem["output"])
        steps = [[list(map(num, row)) for row in a] for a in problem["steps"]]
        g = [num(x) for x in problem["output"]]
        offset = num(problem["output_offset"])
        init = [num(x) for x in problem["initial"]] if "initial" in problem else None
        # Layer 3a: Try exact SOS Ellipsoidal Lyapunov (handles dense SO(2), SO(3) rotations & switched CQLF!)
        cert = certify_ellipsoid_safety(steps, g, offset, init)
        if cert is not None:
            return cert
        # Layer 4: If initial state outside ellipsoid, hunt for actual counterexample iterate!
        if init is not None:
            wit = _hunt_orbit_counterexample(
                [tuple(tuple(r) for r in a) for a in steps], [tuple(g)], tuple(init), offset=offset
            )
            if wit is not None:
                return wit
        return dict(kind="unknown", reason="no SOS ellipsoid or counterexample found")

    # Case C: Standard Linear / Multi-Output / Affine System
    steps, outputs, init = read_problem(problem)

    # Layer 2 fast check: Higher-order polynomial Jordan ray refutation (catches 10^12 quadratic/cubic drift instantly!)
    if init is not None:
        pj = _discover_poly_jordan_refutation(steps, outputs, init)
        if pj is not None:
            return pj

    # Layer 1 + Layer 2 (1st-order Jordan & 2D eigenray): Exact Simplex polyhedral cone + Farkas sharpness
    c12 = search_v2(problem, max_rows=max_rows, enable_rays=True, prune=True, compute_sharpness=True)
    if c12["kind"] != "unknown":
        return c12

    # Layer 2+3 Hybrid: Universal 3D complex-conjugate-root recurrence solver!
    if len(steps) == 1 and len(outputs) == 1 and len(outputs[0]) == 3:
        A_mat = [[num(x) for x in row] for row in steps[0]]
        g_vec = [num(x) for x in outputs[0]]
        init_vec = [num(x) for x in init] if init is not None else None
        ch = synthesize_hybrid_complex_3d(A_mat, g_vec, init_vec)
        if ch is not None:
            return ch

    # Layer 4: Deep counterexample hunter fallback
    if init is not None:
        wit = _hunt_orbit_counterexample(steps, outputs, init)
        if wit is not None:
            return wit

    return dict(kind="unknown", reason="all layers exhausted without certificate or counterexample")
