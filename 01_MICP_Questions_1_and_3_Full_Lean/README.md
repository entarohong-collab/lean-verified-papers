# Package 01 — Lubin–Vielma–Zadik Open Questions 1 & 3 (Full 29-Module Lean 4.35.0 Release)

Self-contained publication & formal verification archive for:
- **Paper 1A (`Paper1A_LVZ_Question1_Midpoint_and_Residue_Tests.tex`)**: Negative answer to Question 1 of Lubin, Vielma, and Zadik (*Math. Oper. Res.* **47**(1), 2022, p. 33) on compact star-shaped planar sets, exact tip-to-whole chromatic threshold law, and all-$d$ insufficiency of the all-denominator residue test (`18` Lean modules covering Theorems 3.1–7.1, Proposition 4.2, Lemma 7.2, and Corollary 7.3).
- **Paper 1B (`Paper1B_LVZ_Question3_Sublinear_Diameter_Criterion.tex`)**: Affirmative answer and exact $\liminf_{R\to\infty} g(R)/R = 0$ characterization for Question 3 of Lubin, Vielma, and Zadik (2022), including Proposition 1.2 ($\sqrt{2}$ unclosed-cone counterexample) and explicit $\sqrt{R}$ / $1/(4\varepsilon)$ bounds (`11` Lean modules).

## Verification

```powershell
python -B verify_micp_full_package.py
```

By default, builds into `%TEMP%` without modifying any file in this package. All `29` modules pass `lean -DwarningAsError=true`, `leanchecker --tstack=400000`, and independent external kernel replay (`nanoda_bin`, `con-leche --verified`, `con-ron --verified`) using only `[propext, Classical.choice, Quot.sound]` and zero `sorry` / `native_decide`.
