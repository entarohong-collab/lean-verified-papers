module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Tactic.Simproc.Factors
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Paper 3B, Section 3 — the odd Liouville sum (p-independent part)

`Lw n = λ(n)/n²` on odd `n` (0 on even `n`), `Mw n = μ(n)²/n²` on odd `n`.

* `Lw_mul_Mw : Lw * Mw = 1` (Dirichlet convolution), i.e. `λ * μ² = ε` on odd integers.
* `Lam_nonneg : 0 ≤ ∑_{m ≤ X} Lw m` for every `X`.
* `Lam_lower : 0.8175 ≤ ∑_{m ≤ N} Lw m` for every `N ≥ 200`.

This replaces the manuscript's infinite Euler product `∏ (1 + ℓ^{-2})^{-1} = π²/12`
by a finite inequality (the value `0.8225 ≤ Λ(200)` is checked by exact rational arithmetic).
-/

namespace LegendreStride

open Finset ArithmeticFunction

/-- `Lw n = λ(n)/n²` for odd `n`, `0` otherwise. -/
noncomputable def Lw : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then (liouville n : ℝ) / (n : ℝ) ^ 2 else 0, by simp⟩

/-- `Mw n = μ(n)²/n²` for odd `n`, `0` otherwise. -/
noncomputable def Mw : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then ((moebius n : ℤ) : ℝ) ^ 2 / (n : ℝ) ^ 2 else 0, by simp⟩

theorem Lw_apply (n : ℕ) : Lw n = if Odd n then (liouville n : ℝ) / (n : ℝ) ^ 2 else 0 := rfl

theorem Mw_apply (n : ℕ) : Mw n = if Odd n then ((moebius n : ℤ) : ℝ) ^ 2 / (n : ℝ) ^ 2 else 0 := rfl

theorem Lw_one : Lw 1 = 1 := by simp [Lw_apply, liouville_apply_one]

theorem Mw_one : Mw 1 = 1 := by simp [Mw_apply]

theorem Lw_mul (m n : ℕ) : Lw (m * n) = Lw m * Lw n := by
  simp only [Lw_apply, Nat.odd_mul, liouville_apply_mul, Int.cast_mul, Nat.cast_mul]
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · rw [ite_eq_left ⟨hm, hn⟩, ite_eq_left hm, ite_eq_left hn]; ring
    · rw [ite_eq_right (fun h => hn h.2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm h.1), ite_eq_right hm, zero_mul]

theorem isMultiplicative_Lw : Lw.IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.mpr ⟨Lw_one, fun _ _ _ => Lw_mul _ _⟩

theorem isMultiplicative_Mw : Mw.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨Mw_one, fun {m n} _ _ hmn => ?_⟩
  simp only [Mw_apply, Nat.odd_mul, Nat.cast_mul]
  rw [isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · rw [ite_eq_left ⟨hm, hn⟩, ite_eq_left hm, ite_eq_left hn]; ring
    · rw [ite_eq_right (fun h => hn h.2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm h.1), ite_eq_right hm, zero_mul]

theorem odd_pow_iff {m n : ℕ} : Odd (m ^ n) ↔ Odd m ∨ n = 0 := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, Nat.even_pow]; tauto

/-- Dirichlet convolution at a prime power. -/
theorem mul_apply_prime_pow (f g : ArithmeticFunction ℝ) {l : ℕ} (hl : l.Prime) (k : ℕ) :
    (f * g) (l ^ k) = ∑ i ∈ range (k + 1), f (l ^ i) * g (l ^ (k - i)) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.divisors_prime_pow hl,
    Finset.sum_map]
  refine sum_congr rfl (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hik hl.pos]

theorem Lw_prime_pow {l : ℕ} (hl : l.Prime) (i : ℕ) :
    Lw (l ^ i) = if Odd l ∨ i = 0 then (-1 : ℝ) ^ i / ((l : ℝ) ^ i) ^ 2 else 0 := by
  rw [Lw_apply]
  by_cases h : Odd l ∨ i = 0
  · rw [ite_eq_left (odd_pow_iff.mpr h), ite_eq_left h, liouville_apply (pow_ne_zero _ hl.ne_zero),
      cardFactors_apply_prime_pow hl]
    push_cast; ring
  · rw [ite_eq_right (mt odd_pow_iff.mp h), ite_eq_right h]

theorem Mw_prime_pow {l : ℕ} (hl : l.Prime) (j : ℕ) :
    Mw (l ^ j) = if Odd l ∨ j = 0 then (if j ≤ 1 then 1 else 0) / ((l : ℝ) ^ j) ^ 2 else 0 := by
  rw [Mw_apply]
  by_cases h : Odd l ∨ j = 0
  · rw [ite_eq_left (odd_pow_iff.mpr h), ite_eq_left h]
    rcases j with _ | _ | j
    · simp
    · have hm1 : moebius l = -1 := by simpa using moebius_apply_prime_pow hl one_ne_zero
      simp [hm1]
    · rw [moebius_apply_prime_pow hl (by omega), ite_eq_right (by omega : ¬ (j + 2 = 1)),
        ite_eq_right (by omega : ¬ (j + 1 + 1 ≤ 1))]
      simp
  · rw [ite_eq_right (mt odd_pow_iff.mp h), ite_eq_right h]

/-- `λ * μ² = ε` on odd integers. -/
theorem Lw_mul_Mw : Lw * Mw = 1 := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_Lw.mul isMultiplicative_Mw) _ isMultiplicative_one).mpr (fun l k hl => ?_)
  rw [mul_apply_prime_pow _ _ hl, one_apply]
  rcases k with _ | m
  · simp [Lw_one, Mw_one]
  · have hne : l ^ (m + 1) ≠ 1 := by
      have := Nat.one_lt_pow (n := m + 1) (by omega) hl.one_lt
      omega
    rw [ite_eq_right hne, sum_range_succ, sum_range_succ]
    have hz : ∑ i ∈ range m, Lw (l ^ i) * Mw (l ^ (m + 1 - i)) = 0 := by
      refine sum_eq_zero (fun i hi => ?_)
      have him : i < m := mem_range.mp hi
      rw [Mw_prime_pow hl, ite_eq_right (by omega : ¬ (m + 1 - i ≤ 1))]
      simp
    rw [hz, zero_add, show m + 1 - m = 1 by omega, Nat.sub_self, Lw_prime_pow hl, Lw_prime_pow hl,
      Mw_prime_pow hl, Mw_prime_pow hl]
    by_cases ho : Odd l
    · simp only [ho, true_or, ite_true, le_refl, pow_one, pow_zero, zero_le, one_pow]
      have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne_zero
      field_simp
      ring
    · simp [ho]

/-! ### Elementary tail bounds -/

theorem inv_sq_tail {A : ℕ} (hA : 1 ≤ A) :
    ∀ X, A ≤ X → ∑ m ∈ Ioc A X, 1 / (m : ℝ) ^ 2 ≤ 1 / (A : ℝ) - 1 / (X : ℝ) := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ X hAX ih =>
    rw [Finset.sum_Ioc_succ_top hAX]
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hA.trans hAX
    have key : 1 / ((X : ℝ) + 1) ^ 2 ≤ 1 / (X : ℝ) - 1 / ((X : ℝ) + 1) := by
      rw [show 1 / (X : ℝ) - 1 / ((X : ℝ) + 1) = 1 / ((X : ℝ) * ((X : ℝ) + 1)) by field_simp; ring]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    push_cast
    linarith

theorem abs_Lw_le {m : ℕ} (hm : m ≠ 0) : |Lw m| ≤ 1 / (m : ℝ) ^ 2 := by
  rw [Lw_apply]
  split_ifs
  · rw [liouville_apply hm, abs_div]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  · simp only [abs_zero]; positivity

theorem neg_le_Lw {m : ℕ} (hm : m ≠ 0) : -(1 / (m : ℝ) ^ 2) ≤ Lw m := (abs_le.mp (abs_Lw_le hm)).1

theorem sum_Lw_tail_ge {A : ℕ} (hA : 1 ≤ A) (X : ℕ) (hX : A ≤ X) :
    -(1 / (A : ℝ)) ≤ ∑ m ∈ Ioc A X, Lw m := by
  have h1 := inv_sq_tail hA X hX
  have h2 : ∑ m ∈ Ioc A X, -(1 / (m : ℝ) ^ 2) ≤ ∑ m ∈ Ioc A X, Lw m :=
    sum_le_sum (fun m hm => neg_le_Lw (by simp at hm; omega))
  rw [sum_neg_distrib] at h2
  have h3 : (0 : ℝ) ≤ 1 / (X : ℝ) := by positivity
  linarith

/-- `Λ(X) = ∑_{m ≤ X} λ_odd(m)/m² ≥ 0`. -/
theorem Lam_nonneg (X : ℕ) : 0 ≤ ∑ m ∈ Ioc 0 X, Lw m := by
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX; simp
  · rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hX, Nat.Ioc_succ_singleton, sum_singleton,
      Lw_one]
    have := sum_Lw_tail_ge (le_refl 1) X hX
    norm_num at this ⊢
    linarith

theorem sum_Lw_even (K : ℕ) :
    ∑ m ∈ Ioc 0 (2 * K), Lw m =
      ∑ k ∈ range K, (liouville (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by ring, Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega), ih, sum_range_succ]
    have he : Lw (2 * K + 1 + 1) = 0 := by
      rw [Lw_apply, ite_eq_right]
      rw [Nat.not_odd_iff_even]; exact ⟨K + 1, by ring⟩
    have ho : Lw (2 * K + 1) = (liouville (2 * K + 1) : ℝ) / ((2 * K + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Lw_apply, ite_eq_left ⟨K, rfl⟩]
    rw [he, ho, add_zero]

/-- Exact rational evaluation: `Λ(200) ≥ 0.8225`. -/
theorem Lam200 : (0.8225 : ℝ) ≤ ∑ m ∈ Ioc 0 200, Lw m := by
  rw [show (200 : ℕ) = 2 * 100 from rfl, sum_Lw_even]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [liouville_apply, cardFactors_apply, Nat.primeFactorsList_ofNat]

/-- `Λ(N) ≥ 0.8175` for every `N ≥ 200`. -/
theorem Lam_lower {N : ℕ} (hN : 200 ≤ N) : (0.8175 : ℝ) ≤ ∑ m ∈ Ioc 0 N, Lw m := by
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 200) hN]
  have h1 := Lam200
  have h2 := sum_Lw_tail_ge (A := 200) (by norm_num) N hN
  norm_num at h2
  linarith

end LegendreStride
