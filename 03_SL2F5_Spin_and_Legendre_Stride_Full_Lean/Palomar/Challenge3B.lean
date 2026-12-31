module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! ### From `StrideDefs` -/

namespace LegendreStride

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- The Legendre symbol `χ(x) = (x/p)` on `ZMod p`, with `χ 0 = 0`. -/
def chi (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ := quadraticChar (ZMod p) x

/-- `S(x) = ∑_{n=0}^{x} χ(n)`, where `x ∈ ZMod p` is read as its representative in `{0,…,p-1}`. -/
def S (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ :=
  ∑ n ∈ range (x.val + 1), chi p (n : ZMod p)

/-- `T_h(j) = ∑_{u=1}^{j} S(h u mod p)`. -/
def T (p : ℕ) [Fact p.Prime] (h : ZMod p) (j : ℕ) : ℤ :=
  ∑ u ∈ Icc 1 j, S p (h * (u : ZMod p))

/-- The index range `0 ≤ j ≤ p - 1` is not empty. -/
theorem range_p_nonempty : (range p).Nonempty := by
  sorry

/-- `K(p,h) = max_{0 ≤ j ≤ p-1} T_h(j) - min_{0 ≤ j ≤ p-1} T_h(j)`. -/
def K (p : ℕ) [Fact p.Prime] (h : ZMod p) : ℤ :=
  (range p).sup' (range_p_nonempty (p := p)) (T p h) - (range p).inf' (range_p_nonempty (p := p)) (T p h)

/-- `Δ₁ Δ_h w (x) = (w(x+1+h) - w(x+1)) - (w(x+h) - w(x))`. -/
def D1Dh {R : Type*} [AddCommGroup R] (h : ZMod p) (w : ZMod p → R) (x : ZMod p) : R :=
  (w (x + 1 + h) - w (x + 1)) - (w (x + h) - w x)

/-- Theorem 2, upper bound: for `p ≡ 1 (mod 4)`, `h ≠ 0` and every real `w` on `ZMod p`, `|∑ χ(x) w(x)| ≤ K(p,h)/2 · ∑ |Δ₁Δ_h w(x)|`. -/
theorem theorem2_bound (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) (w : ZMod p → ℝ) :
    |∑ x, (chi p x : ℝ) * w x| ≤ (K p h : ℝ) / 2 * ∑ x, |D1Dh h w x| := by
  sorry

/-- Theorem 2, sharpness in integers: for each `h ≠ 0` there is an integer-valued `w` with `∑ |Δ₁Δ_h w| > 0` and `2 |∑ χ w| = K(p,h) ∑ |Δ₁Δ_h w|`. -/
theorem theorem2_sharp_int (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) :
    ∃ w : ZMod p → ℤ, 0 < ∑ x, |D1Dh h w x| ∧
      2 * |∑ x, chi p x * w x| = K p h * ∑ x, |D1Dh h w x| := by
  sorry

/-- Theorem 2, sharpness in the real form: the constant `K(p,h)/2` is attained by an integer-valued `w` with `∑ |Δ₁Δ_h w| > 0`. -/
theorem theorem2_sharp (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) :
    ∃ w : ZMod p → ℤ, 0 < ∑ x, |D1Dh h (fun x => (w x : ℝ)) x| ∧
      |∑ x, (chi p x : ℝ) * (w x : ℝ)| =
        (K p h : ℝ) / 2 * ∑ x, |D1Dh h (fun x => (w x : ℝ)) x| := by
  sorry

end LegendreStride

/-! ### From `StrideTheorem1` -/

namespace LegendreStride.Swar

open LegendreStride

variable {p : ℕ} [hp : Fact p.Prime]

/-- Theorem 1: for a prime `p ≡ 1 (mod 4)` with `p ≥ 13` and `h ≠ 0`, `K(p,h) ≤ K(p,1)`, with equality if and only if `h ≡ ±1 (mod p)`. -/
theorem theorem1 (h4 : p % 4 = 1) (h13 : 13 ≤ p) {h : ZMod p} (hh : h ≠ 0) :
    K p h ≤ K p 1 ∧ (K p h = K p 1 ↔ h = 1 ∨ h = -1) := by
  sorry

/-- Theorem 1, the case `p = 5`: all four nonzero strides tie, with `K(5,h) = 1`. -/
theorem theorem1_five (hp5 : p = 5) {h : ZMod p} (hh : h ≠ 0) : K p h = 1 := by
  sorry

end LegendreStride.Swar
