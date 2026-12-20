# Package 06 — Averkov–Hojny–Schymura Conjecture 10: Finite Certificates in Dimension Three

Self-contained publication and formal verification archive resolving **Conjecture 10** of Averkov, Hojny, and Schymura (*Mathematical Programming* **197**(2), 1173–1200, 2023; `arXiv:2105.12509`): every full-dimensional finite lattice-convex set $X \subseteq \mathbb{Z}^3$ admits a finite exterior witness set $Y \subseteq \mathbb{Z}^3 \setminus X$ such that $\mathrm{rc}(X, Y) = \mathrm{rc}(X)$, equivalently $\mathrm{rc}_{\mathrm{loc}}(X) = \mathrm{rc}(X)$.

Together with companion Packages `04` (Question 20 / `arXiv:2105.12509` Question 19) and `05` (Question 24 / `arXiv:2105.12509` Question 21), this resolves all three open problems of `arXiv:2105.12509` and three of the five open problems in the published journal version (Questions 21 and 22 in dimensions $d \ge 4$ remain open).

## Contents
- `Paper_AHS_C10_Finite_Certificates_Dim3.tex`: Complete single-file `amsart` manuscript (`320` lines, `8` pages, Overleaf-ready).
- `verify_ahs_c10_package.py`: Self-contained verifier that compiles and `leanchecker`-verifies all **4** active Lean 4.35.0 modules (`4,691` lines total) under `sources/` with `-DwarningAsError=true` and `--tstack=400000`, checks `#print axioms` on all **9** crown declarations, and runs the pure-Python-stdlib exact-rational cross-checker with `python -B`. Writes build outputs to a temporary directory by default (pass `--write-in-place` only to refresh `audit_ahs_c10_package.json`).
- `audit_ahs_c10_package.json`: Version 3 verification receipt (`all_verified: true`), recording Lean 4.35.0 compilation, `leanchecker`, and independent external proof-checker replay (`lean4export` 3.1.0: `104,528,764` bytes on the 9 crown declarations; `nanoda_bin` 0.4.19: `11,889` declarations checked; `con-leche --verified` and `con-ron --verified`: `10,999` declarations accepted).
- `sources/`:
  - `Defs.lean` (`733` lines): Core 3D definitions (`Halfspace3`, `IsRelaxation3`, `Separates3`, `rc3`, `rcOn3`, `rcLoc3`), unimodular maps, hiding-graph coloring lower bounds, and $\Delta_3$ non-3-facet separation.
  - `Parallel.lean` (`1,738` lines): Elementary Fourier–Motzkin asymptotic recession theorem (`fm_asymptotic_recession`), 2D interior-row lattice-point lemma (`interior_row_exists_on_z1`), Case 6a explicit 4-facet prism relaxation (`case6a_delta2_prism_rc4`), and Case 6b parallel-line local-to-global theorem (`case6b_parallel_lines_local_to_global`).
  - `Prop9.lean` (`974` lines): Unconditional SageMath-free proof of Proposition 9 (`ahs_prop9_no_lt4_sep`) via Cramer's rule and witness-certified refutation trees across all 43 volume-maximal subsets of $T_3 \cap \mathbb{Z}^3$.
  - `Main.lean` (`1,246` lines): Observer sufficiency (`obs_sufficient_for_relaxation`), explicit 4-facet relaxation for $X_{a,b}$ (`outsider_Xab_rc4`), pyramid assembly (`pyramid_conjecture10`), Case 6b equivalence (`case6b_exact_equiv`, `case6b_conjecture10`), master assembly (`ahs_conjecture_10_resolved`), and local-global equality corollary (`ahs_conjecture_10_rcLoc_eq_rc`).
  - `verify_ahs_c10_independent.py`: Zero-dependency pure-Python-stdlib (`fractions.Fraction`) cross-checker for Case 6a, Case 6b interior-row witnesses, Case 5 $X_{a,b}$, and Proposition 9 hiding-graph 3-cores.
- `lean-toolchain`, `SHA256SUMS.txt`: Toolchain pin (`leanprover/lean4:v4.35.0`) and LF-terminated SHA-256 manifest.

## Verification

```bash
python -B verify_ahs_c10_package.py
```

All four Lean modules compile under `lean -DwarningAsError=true`, pass `leanchecker --tstack=400000` and three external independent proof checkers (`nanoda_bin`, `con-leche --verified`, `con-ron --verified`), and use strictly the standard foundational axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, or `native_decide`). Two classical bridges—the six-case structural observer dichotomy from Averkov and Schymura (2022, Section 6, including the Case 4 pyramid reduction) and finite-relaxation existence by Weyl–Minkowski (`hPoly`)—are proved on paper in the manuscript and passed as explicit hypotheses to the Lean master theorem.
