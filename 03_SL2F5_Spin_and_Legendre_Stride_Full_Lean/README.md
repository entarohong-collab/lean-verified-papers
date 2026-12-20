# Package 03 — $\mathrm{SL}_2(\mathbb{F}_5)$ Spin Powers & Legendre Double-Sum Stride (Full 51-Module Lean 4.35.0 Release)

Self-contained publication & formal verification archive for:
- **Paper 3A (`Paper3A_SL2F5_Nongenuine_Spin_Positive_Powers.tex`)**: Complete classification of positive tensor, symmetric, and exterior powers of locally genuine nongenuine spin virtual characters of $\mathrm{SL}_2(\mathbb{F}_5) \cong 2.A_5$ (`29` Lean modules under `sources/paper3a/` + `TraceFrameOptimal.lean` + dual Python checkers `spin.py`, `cyclic_check.py`).
- **Paper 3B (`Paper3B_Legendre_Double_Sum_Maximum_Stride.tex`)**: Global strict maximality at unit stride $h \equiv \pm 1 \pmod p$ of double cumulative sums of the Legendre symbol for all primes $p \equiv 1 \pmod 4$, $p \ge 13$, and sharp integer mixed-difference duality (`20` `Stride*.lean` modules under `sources/paper3b/` + `TwistFiveVerified.lean`).

## Verification

```powershell
python -B verify_spin_and_stride_full_package.py
```

By default, builds into `%TEMP%` without modifying any file in this package. All `51` Lean modules pass `lean -DwarningAsError=true`, `leanchecker --tstack=400000`, and `nanoda_bin` (`28,177` declarations on Paper 3A; `34,698` declarations on Paper 3B; `1,644` and `4,938` on the two companion modules) using only `[propext, Classical.choice, Quot.sound]` and zero `sorry` / `native_decide`. In addition, `con-leche --verified` and `con-ron --verified` accept all `29` Paper 3A modules (`26,752` declarations), both companion modules (`1,480` and `4,355` declarations), and all `25` non-table root declarations of Paper 3B (`33,042` declarations; the `10` packed `41,488`-bit SWAR bit-shift shards `StrideCerts01..10` use `Nat.shiftLeft`/`Nat.shiftRight` primitives supported in Lean/`leanchecker`/`nanoda_bin` and cross-checked in Python across all `110,092` pairs).
