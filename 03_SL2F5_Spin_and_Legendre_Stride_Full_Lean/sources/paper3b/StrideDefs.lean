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


/-!
# Paper 3B, Section 1 — definitions, Theorem 2 (duality bound and integer sharpness)

`χ` is the Legendre symbol on `ZMod p` (`χ 0 = 0`),
`S(x) = ∑_{n=0}^{x} χ(n)` for `x ∈ {0,…,p-1}`,
`T_h(j) = ∑_{u=1}^{j} S(h u mod p)`,
`K(p,h) = max_{0 ≤ j ≤ p-1} T_h(j) - min_{0 ≤ j ≤ p-1} T_h(j)`.
-/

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

theorem range_p_nonempty : (range p).Nonempty := nonempty_range_iff.mpr hp.out.ne_zero

/-- `K(p,h) = max_{0 ≤ j ≤ p-1} T_h(j) - min_{0 ≤ j ≤ p-1} T_h(j)`. -/
def K (p : ℕ) [Fact p.Prime] (h : ZMod p) : ℤ :=
  (range p).sup' (range_p_nonempty (p := p)) (T p h) - (range p).inf' (range_p_nonempty (p := p)) (T p h)

/-- `Δ₁ Δ_h w (x) = (w(x+1+h) - w(x+1)) - (w(x+h) - w(x))`. -/
def D1Dh {R : Type*} [AddCommGroup R] (h : ZMod p) (w : ZMod p → R) (x : ZMod p) : R :=
  (w (x + 1 + h) - w (x + 1)) - (w (x + h) - w x)

/-! ### Basic facts on `ZMod p` -/

theorem p_ne_zero : p ≠ 0 := hp.out.ne_zero

theorem one_lt_p : 1 < p := hp.out.one_lt

theorem sum_range_cast {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ n ∈ range p, f (n : ZMod p) = ∑ x, f x := by
  refine Finset.sum_nbij' (fun n => (n : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro n _; exact mem_univ _
  · intro x _; exact mem_range.mpr (ZMod.val_lt x)
  · intro n hn; exact ZMod.val_cast_of_lt (mem_range.mp hn)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro n _; rfl

theorem sum_shift {M : Type*} [AddCommMonoid M] (c : ZMod p) (f : ZMod p → M) :
    ∑ x, f (x + c) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight c) f

theorem neg_one_eq_cast : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
  rw [Nat.cast_sub (one_lt_p (p := p)).le, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem val_neg_one' : (-1 : ZMod p).val = p - 1 := by
  rw [neg_one_eq_cast, ZMod.val_cast_of_lt (by have := one_lt_p (p := p); omega)]

theorem val_sub_one_succ {x : ZMod p} (hx : x ≠ 0) : (x - 1).val + 1 = x.val := by
  have hv : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
  have hlt := ZMod.val_lt x
  have : x - 1 = ((x.val - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hv), ZMod.natCast_zmod_val, Nat.cast_one]
  rw [this, ZMod.val_cast_of_lt (by omega)]
  omega

theorem val_add_one {y : ZMod p} (hy : y ≠ -1) : (y + 1).val = y.val + 1 := by
  have hlt := ZMod.val_lt y
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hne : y.val + 1 < p := by
    by_contra hc
    apply hy
    have hv : y.val = p - 1 := by omega
    rw [neg_one_eq_cast, ← hv, ZMod.natCast_zmod_val]
  rw [ZMod.val_add_of_lt (by rw [h1]; exact hne), h1]

/-! ### The Legendre symbol -/

theorem p_ne_two_of_mod4 (h4 : p % 4 = 1) : p ≠ 2 := by rintro rfl; norm_num at h4

theorem chi_zero : chi p 0 = 0 := by simp [chi]

theorem chi_one : chi p 1 = 1 := by simp [chi]

theorem chi_mul (x y : ZMod p) : chi p (x * y) = chi p x * chi p y := by
  simp [chi, map_mul]

theorem sum_chi (hp2 : p ≠ 2) : ∑ x, chi p x = 0 := by
  unfold chi
  exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)

theorem chi_neg_one (h4 : p % 4 = 1) : chi p (-1) = 1 := by
  unfold chi
  rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)]
  exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)

theorem chi_neg (h4 : p % 4 = 1) (x : ZMod p) : chi p (-x) = chi p x := by
  rw [neg_eq_neg_one_mul, chi_mul, chi_neg_one h4, one_mul]

theorem chi_sq_of_ne {x : ZMod p} (hx : x ≠ 0) : chi p x * chi p x = 1 := by
  unfold chi
  rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

/-! ### `S` -/

theorem S_zero : S p 0 = 0 := by
  simp [S, chi_zero]

theorem S_neg_one (hp2 : p ≠ 2) : S p (-1) = 0 := by
  unfold S
  rw [val_neg_one', Nat.sub_add_cancel (one_lt_p (p := p)).le, sum_range_cast, sum_chi hp2]

/-- `∇₁ S = χ` on `ZMod p`. -/
theorem S_sub (hp2 : p ≠ 2) (x : ZMod p) : S p x - S p (x - 1) = chi p x := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_sub, S_zero, S_neg_one hp2, chi_zero, sub_zero]
  · have hv := val_sub_one_succ hx
    unfold S
    rw [← hv, Finset.sum_range_succ]
    have : (((x - 1).val + 1 : ℕ) : ZMod p) = x := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [this]; ring

theorem S_eq_of_sub (hp2 : p ≠ 2) (x : ZMod p) : S p x = S p (x - 1) + chi p x := by
  linarith [S_sub hp2 x]

/-- If `f x = f (x - 1)` for all `x`, then `f` is constant. -/
theorem const_of_sub {M : Type*} (f : ZMod p → M) (hf : ∀ x, f x = f (x - 1)) (x : ZMod p) :
    f x = f 0 := by
  have key : ∀ n : ℕ, f (n : ZMod p) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hf, Nat.cast_succ, add_sub_cancel_right, ih]
  rw [← ZMod.natCast_zmod_val x]
  exact key _

/-- `S(-1-x) = -S(x)` (uses `χ(-1) = 1`). -/
theorem S_reflect (h4 : p % 4 = 1) (x : ZMod p) : S p (-1 - x) = - S p x := by
  have hp2 := p_ne_two_of_mod4 h4
  let R : ZMod p → ℤ := fun x => S p x + S p (-1 - x)
  have hR : ∀ x, R x = R (x - 1) := by
    intro x
    simp only [R]
    have e1 := S_sub hp2 x
    have e2 := S_sub hp2 (-x)
    have e3 : -1 - (x - 1) = -x := by ring
    have e4 : -x - 1 = -1 - x := by ring
    rw [e3]
    rw [e4] at e2
    rw [chi_neg h4] at e2
    linarith
  have h0 : R 0 = 0 := by
    simp only [R, sub_zero, S_zero, S_neg_one hp2, add_zero]
  have := const_of_sub R hR x
  rw [h0] at this
  simp only [R] at this
  linarith

theorem sum_S (h4 : p % 4 = 1) : ∑ x, S p x = 0 := by
  have h := Equiv.sum_comp (Equiv.subLeft (-1 : ZMod p)) (fun x => S p x)
  simp only [Equiv.subLeft_apply, S_reflect h4, sum_neg_distrib] at h
  linarith

/-! ### `T` and `G` -/

theorem T_zero (h : ZMod p) : T p h 0 = 0 := by simp [T]

theorem T_succ (h : ZMod p) (j : ℕ) : T p h (j + 1) = T p h j + S p (h * ((j : ZMod p) + 1)) := by
  unfold T
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast; rfl

theorem T_eq_range (h : ZMod p) (j : ℕ) : T p h j = ∑ i ∈ range j, S p (h * ((i : ZMod p) + 1)) := by
  induction j with
  | zero => simp [T_zero]
  | succ j ih => rw [T_succ, ih, Finset.sum_range_succ]

theorem T_pred_p (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) : T p h (p - 1) = 0 := by
  have hp1 := one_lt_p (p := p)
  have e : ∑ i ∈ range p, S p (h * (i : ZMod p)) = T p h (p - 1) + S p (h * 0) := by
    rw [T_eq_range, show range p = range ((p - 1) + 1) by rw [Nat.sub_add_cancel hp1.le],
      Finset.sum_range_succ']
    push_cast; rfl
  rw [sum_range_cast (fun x => S p (h * x)), mul_zero, S_zero, add_zero] at e
  have e2 := Equiv.sum_comp (Equiv.mulLeft₀ h hh) (fun x => S p x)
  simp only [Equiv.mulLeft₀_apply] at e2
  rw [← e, e2, sum_S h4]

/-- `G(x) = T_h(h⁻¹ x)`, so that `∇_h G = S`. -/
def G (p : ℕ) [Fact p.Prime] (h : ZMod p) (x : ZMod p) : ℤ := T p h ((h⁻¹ * x).val)

theorem G_sub (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) (x : ZMod p) :
    G p h x - G p h (x - h) = S p x := by
  unfold G
  have hy : h⁻¹ * (x - h) = h⁻¹ * x - 1 := by
    rw [mul_sub, inv_mul_cancel₀ hh]
  rw [hy]
  by_cases hy0 : h⁻¹ * x = 0
  · have hx : x = 0 := by
      rcases mul_eq_zero.mp hy0 with h' | h'
      · exact absurd (inv_eq_zero.mp h') hh
      · exact h'
    subst hx
    rw [hy0, zero_sub, val_neg_one', T_pred_p h4 hh, ZMod.val_zero, T_zero, S_zero, sub_zero]
  · have hv := val_sub_one_succ hy0
    rw [← hv, T_succ]
    have : h * (((h⁻¹ * x - 1).val : ℕ) + 1 : ZMod p) = x := by
      rw [ZMod.natCast_zmod_val, sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    rw [this]; ring

theorem G_eq_T_of_lt {h : ZMod p} (hh : h ≠ 0) {j : ℕ} (hj : j < p) :
    G p h (h * (j : ZMod p)) = T p h j := by
  unfold G
  rw [← mul_assoc, inv_mul_cancel₀ hh, one_mul, ZMod.val_cast_of_lt hj]

theorem G_le_sup (h : ZMod p) (x : ZMod p) : G p h x ≤ (range p).sup' (range_p_nonempty (p := p)) (T p h) :=
  Finset.le_sup' (T p h) (mem_range.mpr (ZMod.val_lt _))

theorem inf_le_G (h : ZMod p) (x : ZMod p) : (range p).inf' (range_p_nonempty (p := p)) (T p h) ≤ G p h x :=
  Finset.inf'_le (T p h) (mem_range.mpr (ZMod.val_lt _))

theorem exists_G_eq_sup {h : ZMod p} (hh : h ≠ 0) :
    ∃ a, G p h a = (range p).sup' (range_p_nonempty (p := p)) (T p h) := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' (range_p_nonempty (p := p)) (T p h)
  exact ⟨h * j, by rw [G_eq_T_of_lt hh (mem_range.mp hj), he]⟩

theorem exists_G_eq_inf {h : ZMod p} (hh : h ≠ 0) :
    ∃ b, G p h b = (range p).inf' (range_p_nonempty (p := p)) (T p h) := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (range_p_nonempty (p := p)) (T p h)
  exact ⟨h * j, by rw [G_eq_T_of_lt hh (mem_range.mp hj), he]⟩

theorem K_nonneg (h : ZMod p) : 0 ≤ K p h := by
  unfold K
  have h1 := G_le_sup h 0
  have h2 := inf_le_G h 0
  linarith

/-! ### Summation by parts -/

theorem sum_D1Dh {R : Type*} [AddCommGroup R] (h : ZMod p) (w : ZMod p → R) :
    ∑ x, D1Dh h w x = 0 := by
  unfold D1Dh
  simp only [sum_sub_distrib]
  have e1 : ∑ x, w (x + 1 + h) = ∑ x, w x := by simpa [add_assoc] using sum_shift (1 + h) w
  rw [e1, sum_shift 1 w, sum_shift h w]
  simp

/-- `∑ χ w = ∑ G · Δ₁Δ_h w`. -/
theorem sum_by_parts {R : Type*} [CommRing R] (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0)
    (w : ZMod p → R) :
    ∑ x, (chi p x : R) * w x = ∑ x, (G p h x : R) * D1Dh h w x := by
  have hp2 := p_ne_two_of_mod4 h4
  have e1 : ∀ x, (chi p x : R) = (S p x : R) - (S p (x - 1) : R) := by
    intro x; rw [← S_sub hp2 x]; push_cast; ring
  have e2 : ∀ x, (S p x : R) = (G p h x : R) - (G p h (x - h) : R) := by
    intro x; rw [← G_sub h4 hh x]; push_cast; ring
  have r1 : ∑ x, (S p (x - 1) : R) * w x = ∑ x, (S p x : R) * w (x + 1) := by
    rw [← sum_shift 1 (fun x => (S p (x - 1) : R) * w x)]
    simp only [add_sub_cancel_right]
  have r2 : ∑ x, (G p h (x - h) : R) * (w x - w (x + 1)) =
      ∑ x, (G p h x : R) * (w (x + h) - w (x + h + 1)) := by
    rw [← sum_shift h (fun x => (G p h (x - h) : R) * (w x - w (x + 1)))]
    simp only [add_sub_cancel_right]
  calc ∑ x, (chi p x : R) * w x
      = ∑ x, ((S p x : R) * w x - (S p (x - 1) : R) * w x) := by
        refine sum_congr rfl (fun x _ => ?_); rw [e1]; ring
    _ = ∑ x, (S p x : R) * (w x - w (x + 1)) := by
        rw [sum_sub_distrib, r1, ← sum_sub_distrib]
        refine sum_congr rfl (fun x _ => ?_); ring
    _ = ∑ x, ((G p h x : R) * (w x - w (x + 1)) - (G p h (x - h) : R) * (w x - w (x + 1))) := by
        refine sum_congr rfl (fun x _ => ?_); rw [e2]; ring
    _ = ∑ x, (G p h x : R) * D1Dh h w x := by
        rw [sum_sub_distrib, r2, ← sum_sub_distrib]
        refine sum_congr rfl (fun x _ => ?_)
        unfold D1Dh
        rw [add_right_comm x h 1]
        ring

/-! ### Theorem 2, upper bound -/

/-- **Theorem 2 (bound).** For `p ≡ 1 (mod 4)`, `h ≠ 0` and every real `w` on `ZMod p`,
`|∑ χ(x) w(x)| ≤ K(p,h)/2 · ∑ |Δ₁Δ_h w(x)|`. -/
theorem theorem2_bound (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) (w : ZMod p → ℝ) :
    |∑ x, (chi p x : ℝ) * w x| ≤ (K p h : ℝ) / 2 * ∑ x, |D1Dh h w x| := by
  set M : ℤ := (range p).sup' (range_p_nonempty (p := p)) (T p h) with hM
  set m : ℤ := (range p).inf' (range_p_nonempty (p := p)) (T p h) with hm
  have hK : (K p h : ℝ) = (M : ℝ) - m := by simp [K, hM, hm]
  have hb : ∀ x, |(G p h x : ℝ) - ((M : ℝ) + m) / 2| ≤ (K p h : ℝ) / 2 := by
    intro x
    have h1 : (G p h x : ℝ) ≤ M := by exact_mod_cast G_le_sup h x
    have h2 : (m : ℝ) ≤ G p h x := by exact_mod_cast inf_le_G h x
    rw [hK, abs_le]; constructor <;> linarith
  have hsum : ∑ x, (chi p x : ℝ) * w x = ∑ x, ((G p h x : ℝ) - ((M : ℝ) + m) / 2) * D1Dh h w x := by
    rw [sum_by_parts h4 hh w]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_D1Dh, mul_zero, sub_zero]
  rw [hsum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

/-! ### Theorem 2, sharpness over `ℤ` -/

/-- Solving `v(x+s) - v(x) = g(x)` when `∑ g = 0` and `s ≠ 0`. -/
theorem solve_shift (g : ZMod p → ℤ) (hg : ∑ x, g x = 0) {s : ZMod p} (hs : s ≠ 0) :
    ∃ v : ZMod p → ℤ, ∀ x, v (x + s) - v x = g x := by
  refine ⟨fun x => ∑ k ∈ range ((s⁻¹ * x).val), g (s * (k : ZMod p)), fun x => ?_⟩
  have hy : s⁻¹ * (x + s) = s⁻¹ * x + 1 := by rw [mul_add, inv_mul_cancel₀ hs]
  simp only [hy]
  have hsy : s * (s⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  by_cases hy1 : s⁻¹ * x = -1
  · have hx : x = -s := by rw [← hsy, hy1]; ring
    rw [hy1, neg_add_cancel, ZMod.val_zero, Finset.sum_range_zero, val_neg_one']
    have hp1 := one_lt_p (p := p)
    have e : ∑ k ∈ range p, g (s * (k : ZMod p)) =
        ∑ k ∈ range (p - 1), g (s * (k : ZMod p)) + g (s * ((p - 1 : ℕ) : ZMod p)) := by
      rw [show range p = range ((p - 1) + 1) by rw [Nat.sub_add_cancel hp1.le], Finset.sum_range_succ]
    rw [sum_range_cast (fun y => g (s * y))] at e
    have e2 := Equiv.sum_comp (Equiv.mulLeft₀ s hs) g
    simp only [Equiv.mulLeft₀_apply] at e2
    rw [e2, hg, ← neg_one_eq_cast, mul_neg_one, ← hx] at e
    linarith
  · rw [val_add_one hy1, Finset.sum_range_succ, ZMod.natCast_zmod_val, hsy]
    ring

/-- `K(p,h) > 0`: `G` is not constant because `χ(1) = 1`. -/
theorem K_pos (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) : 0 < K p h := by
  have hp2 := p_ne_two_of_mod4 h4
  rcases (K_nonneg h).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hconst : ∀ x, G p h x = G p h 0 := by
      intro x
      have h1 := G_le_sup h x; have h2 := inf_le_G h x
      have h3 := G_le_sup h 0; have h4' := inf_le_G h 0
      unfold K at heq
      linarith
    have hS : ∀ x, S p x = 0 := by
      intro x; rw [← G_sub h4 hh x, hconst x, hconst (x - h), sub_self]
    have := S_sub hp2 1
    rw [hS, hS, chi_one] at this
    norm_num at this

/-- **Theorem 2 (sharpness).** For each fixed `h ≠ 0` there is an integer-valued `w` with
`∑ |Δ₁Δ_h w| > 0` and `2 |∑ χ w| = K(p,h) ∑ |Δ₁Δ_h w|`. -/
theorem theorem2_sharp_int (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) :
    ∃ w : ZMod p → ℤ, 0 < ∑ x, |D1Dh h w x| ∧
      2 * |∑ x, chi p x * w x| = K p h * ∑ x, |D1Dh h w x| := by
  obtain ⟨a, ha⟩ := exists_G_eq_sup hh
  obtain ⟨b, hb⟩ := exists_G_eq_inf hh
  have hKpos := K_pos h4 hh
  have hab : a ≠ b := by
    intro e; subst e; unfold K at hKpos; rw [← ha, ← hb, sub_self] at hKpos; exact lt_irrefl _ hKpos
  -- u with ∇-relation u(x+1) - u(x) = δ_a(x) - δ_b(x)
  let g1 : ZMod p → ℤ := fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0)
  have hg1 : ∑ x, g1 x = 0 := by simp [g1, sum_sub_distrib]
  obtain ⟨u, hu⟩ := solve_shift g1 hg1 (one_ne_zero)
  let v : ZMod p → ℤ := fun x => (p : ℤ) * u x - ∑ y, u y
  have hv : ∑ x, v x = 0 := by
    simp only [v, sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  obtain ⟨w, hw⟩ := solve_shift v hv hh
  have hF : ∀ x, D1Dh h w x = (p : ℤ) * g1 x := by
    intro x
    unfold D1Dh
    rw [hw (x + 1), hw x]
    simp only [v]
    have := hu x
    rw [← this]; ring
  refine ⟨w, ?_, ?_⟩
  · simp only [hF, abs_mul, ← mul_sum]
    apply mul_pos (by exact_mod_cast hp.out.pos)
    apply Finset.sum_pos' (fun x _ => abs_nonneg _)
    exact ⟨a, mem_univ _, by simp [g1, hab]⟩
  · have hsum : ∑ x, chi p x * w x = (p : ℤ) * K p h := by
      have := sum_by_parts (R := ℤ) h4 hh w
      simp only [Int.cast_id] at this
      rw [this]
      simp only [hF, g1, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
        mem_univ, ite_true]
      rw [ha, hb]; unfold K; ring
    have habs : ∑ x, |D1Dh h w x| = 2 * p := by
      simp only [hF, abs_mul, ← mul_sum]
      have : ∑ x, |g1 x| = 2 := by
        have e : ∀ x, |g1 x| = (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
          intro x
          by_cases hxa : x = a
          · subst hxa; simp [g1, hab]
          · by_cases hxb : x = b
            · subst hxb; simp [g1, hxa]
            · simp [g1, hxa, hxb]
        simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
        norm_num
      rw [this, abs_of_pos (by exact_mod_cast hp.out.pos)]; ring
    rw [hsum, habs, abs_mul, abs_of_pos (by exact_mod_cast hp.out.pos), abs_of_pos hKpos]
    ring

/-- **Theorem 2 (sharpness, real form).** The constant `K(p,h)/2` is attained by an
integer-valued `w` with `∑ |Δ₁Δ_h w| > 0`. -/
theorem theorem2_sharp (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) :
    ∃ w : ZMod p → ℤ, 0 < ∑ x, |D1Dh h (fun x => (w x : ℝ)) x| ∧
      |∑ x, (chi p x : ℝ) * (w x : ℝ)| =
        (K p h : ℝ) / 2 * ∑ x, |D1Dh h (fun x => (w x : ℝ)) x| := by
  obtain ⟨w, hpos, heq⟩ := theorem2_sharp_int h4 hh
  have hc : ∀ x, D1Dh h (fun x => (w x : ℝ)) x = ((D1Dh h w x : ℤ) : ℝ) := by
    intro x; simp [D1Dh]
  refine ⟨w, ?_, ?_⟩
  · simp only [hc]; exact_mod_cast hpos
  · simp only [hc]
    have : (2 : ℝ) * |∑ x, (chi p x : ℝ) * (w x : ℝ)| = (K p h : ℝ) * ∑ x, |((D1Dh h w x : ℤ) : ℝ)| := by
      exact_mod_cast heq
    linarith

/-! ### Stride symmetries `K(p,-h) = K(p,h)` and `K(p,h⁻¹) = K(p,h)` -/

/-- Transfer principle: if every test function for `h` has a partner for `h'` with the same
`|∑ χ w|` and the same `∑ |Δ₁Δ w|`, then `K(p,h) ≤ K(p,h')`. -/
theorem K_le_of_transfer (h4 : p % 4 = 1) {h h' : ZMod p} (hh : h ≠ 0) (hh' : h' ≠ 0)
    (htr : ∀ w : ZMod p → ℝ, ∃ w' : ZMod p → ℝ,
      |∑ x, (chi p x : ℝ) * w' x| = |∑ x, (chi p x : ℝ) * w x| ∧
      ∑ x, |D1Dh h' w' x| = ∑ x, |D1Dh h w x|) :
    K p h ≤ K p h' := by
  obtain ⟨w, hpos, heq⟩ := theorem2_sharp h4 hh
  obtain ⟨w', h1, h2⟩ := htr (fun x => (w x : ℝ))
  have hb := theorem2_bound h4 hh' w'
  rw [h1, h2, heq] at hb
  have : (K p h : ℝ) ≤ K p h' := by
    have h3 : (K p h : ℝ) / 2 ≤ (K p h' : ℝ) / 2 := le_of_mul_le_mul_right hb hpos
    linarith
  exact_mod_cast this

theorem K_neg_le (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) : K p h ≤ K p (-h) := by
  refine K_le_of_transfer h4 hh (neg_ne_zero.mpr hh) (fun w => ⟨fun x => w (-x), ?_, ?_⟩)
  · congr 1
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
    simp [chi_neg h4]
  · rw [← Equiv.sum_comp (Equiv.subLeft (-1 : ZMod p))]
    refine sum_congr rfl (fun x _ => ?_)
    simp only [Equiv.subLeft_apply, D1Dh]
    rw [← abs_neg]
    congr 1
    ring_nf

/-- `K(p,-h) = K(p,h)` (Section 1). -/
theorem K_neg (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) : K p (-h) = K p h := by
  have h1 := K_neg_le h4 hh
  have h2 := K_neg_le h4 (neg_ne_zero.mpr hh)
  rw [neg_neg] at h2
  exact le_antisymm h2 h1

theorem K_inv_le (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) : K p h ≤ K p h⁻¹ := by
  refine K_le_of_transfer h4 hh (inv_ne_zero hh) (fun w => ⟨fun y => w (h * y), ?_, ?_⟩)
  · have e : ∑ x, (chi p x : ℝ) * w x = (chi p h : ℝ) * ∑ y, (chi p y : ℝ) * w (h * y) := by
      rw [← Equiv.sum_comp (Equiv.mulLeft₀ h hh) (fun x => (chi p x : ℝ) * w x), mul_sum]
      refine sum_congr rfl (fun y _ => ?_)
      simp only [Equiv.mulLeft₀_apply, chi_mul, Int.cast_mul]; ring
    have hc : |(chi p h : ℝ)| = 1 := by
      rcases quadraticChar_dichotomy hh with e | e <;> simp [chi, e]
    rw [e, abs_mul, hc, one_mul]
  · rw [← Equiv.sum_comp (Equiv.mulLeft₀ h hh) (fun x => |D1Dh h w x|)]
    refine sum_congr rfl (fun y _ => ?_)
    have e1 : h * (y + 1 + h⁻¹) = h * y + 1 + h := by
      rw [mul_add, mul_add, mul_inv_cancel₀ hh, mul_one]; ring
    have e2 : h * (y + h⁻¹) = h * y + 1 := by rw [mul_add, mul_inv_cancel₀ hh]
    have e3 : h * (y + 1) = h * y + h := by ring
    simp only [Equiv.mulLeft₀_apply, D1Dh]
    rw [e1, e2, e3]
    congr 1
    ring

/-- `K(p,h⁻¹) = K(p,h)` (consequence of Theorem 2; not stated in the manuscript). -/
theorem K_inv (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) : K p h⁻¹ = K p h := by
  have h1 := K_inv_le h4 hh
  have h2 := K_inv_le h4 (inv_ne_zero hh)
  rw [inv_inv] at h2
  exact le_antisymm h2 h1

end LegendreStride

#print axioms LegendreStride.theorem2_bound
#print axioms LegendreStride.theorem2_sharp
#print axioms LegendreStride.theorem2_sharp_int
#print axioms LegendreStride.K_neg
#print axioms LegendreStride.K_inv
