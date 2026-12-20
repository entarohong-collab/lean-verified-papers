# Package 04: Averkov–Hojny–Schymura Open Question 19/20 Release

Self-contained publication and formal verification archive resolving **Question 20** of Averkov, Hojny, and Schymura (*Mathematical Programming* **197**(2), 1173–1200, 2023, for $d = 3$; **Question 19** in `arXiv:2105.12509`, for every fixed $d \ge 3$): for every fixed integer dimension $d \ge 3$, computing the relaxation complexity $\mathrm{rc}(X)$ and rational relaxation complexity $\mathrm{rc}_{\mathbb{Q}}(X)$ of a finite full-dimensional lattice-convex set $X \subseteq \mathbb{Z}^d$ containing an interior integer point is **strongly NP-hard** under all three standard input representations (explicit integer-point list, $V$-representation, and $H$-representation).

## Contents
- `Paper4_AHS_Question19_Relaxation_Complexity_NP_Hardness.tex`: Complete `amsart` journal manuscript (`598` lines, single-file Overleaf-ready with inline TikZ diagrams).
- `Paper4_AHS_Question19_Relaxation_Complexity_NP_Hardness.md`: Synchronized Markdown edition with explicit evidence-grade tags (`[Lean 4 verified]`, `[Written proof]`, `[Exact computation]`).
- `verify_ahs_q19_package.py`: Self-contained verifier that compiles and `leanchecker`-verifies all **3** bundled Lean 4.35.0 modules (`5,331` lines total) under `sources/` with `-DwarningAsError=true`, checks `#print axioms` on **15** crown declarations, and runs all **3** standalone Python/MILP benchmark scripts with `python -B`. All build artifacts and output JSON go to a temporary directory by default (pass `--write-in-place` only to refresh `audit_ahs_q19_package.json`).
- `audit_ahs_q19_package.json`: Machine-generated verification receipt (`all_verified: true`).
- `sources/`:
  - `Tiles.lean` (`786` lines): All 7 universal $12 \times 12$ integer tiles (`395` faces, $C = 128{,}280$, $g = 240$).
  - `Core.lean` (`2,483` lines): Elementary 4-point height-1 band lemma (`band_subset_face`), exact 3D decomposition, global constant-crease assembly, disjoint-pigeonhole equivalence, and arbitrary-dimension iterated prism lift ($d = 3 + k \ge 3$).
  - `Bridge.lean` (`2,062` lines): Continuous $[0,12]^2$ triangulation covering via algebraic directed-edge winding cancellation (`triangulation_covers_square`), 8-fold dihedral symmetry invariance, and end-to-end theorem `assembled_tiles_rc_exact_all_dims`.
  - `verified_tiles_k12.json`, `verify_ahs_q19_independent.py`, `test_e2e_reduction.py`, `test_4var_benchmark.py`: Self-contained tile data and 7-instance exact integer/MILP benchmark suites.
- `lean-toolchain`, `SHA256SUMS.txt`: Toolchain pin (`leanprover/lean4:v4.35.0`) and LF-terminated SHA-256 manifest.

## Verification

```bash
python -B verify_ahs_q19_package.py
```

All three Lean modules compile under `-DwarningAsError=true`, pass `leanchecker --tstack=400000`, and use strictly the standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, or `native_decide`.
