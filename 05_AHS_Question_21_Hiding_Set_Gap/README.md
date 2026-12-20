# Package 05 — Averkov–Hojny–Schymura Open Question 24 / arXiv Question 21 (Full 9-Module Lean 4.35.0 Release)

Self-contained publication & formal verification archive for:
- **Paper 5 (`Paper5_AHS_Question21_Relaxation_Complexity_Hiding_Set_Gap.tex`)**: Negative answer to Question 24 of Averkov, Hojny, and Schymura (*Mathematical Programming* **197**(2), 2023, 1173–1200; Question 21 of `arXiv:2105.12509`) in every fixed dimension $d \ge 3$, establishing $\mathrm{rc}(X_k) \ge \lceil 16k^2/3 \rceil$ and $H(X_k) \le \chi(G(X_k)) \le 5k^2 + 3k + 5$ for all $k \ge 1$, $\mathrm{rc}(X_{11}) - \chi(G(X_{11})) \ge 646 - 643 = 3$, $\liminf_{k\to\infty} \mathrm{rc}(X_k)/\chi(G(X_k)) \ge 16/15$, and unbounded additive gap $\sup_X (\mathrm{rc}(X) - \chi(G(X))) = \infty$ for all $d \ge 3$.

## Verification

```powershell
python -B verify_ahs_q21_package.py
```

By default, builds into `%TEMP%` without modifying any file in this package. All `9` Lean modules (`Q21Data.lean` .. `Q21Thm2.lean`) pass `lean -DwarningAsError=true`, `leanchecker --tstack=400000`, and independent external kernel replay (`nanoda_bin`, `con-leche --verified`, `con-ron --verified`) using only `[propext, Classical.choice, Quot.sound]` and zero `sorry` / `native_decide`.
