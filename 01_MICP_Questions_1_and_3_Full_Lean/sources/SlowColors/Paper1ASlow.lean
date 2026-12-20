import SlowColors

/-!
# Paper 1A: Additional Section 7 claims for `T_slow`

Imports `SlowColors.lean`.


1. Parameter bounds: `0 < ell_i <= 1/8`, `ell` strictly decreasing, `7/8 t_i^2 <= h_i < t_i^2`, `h_j < h_i`.
2. Theorem 7.1(ii): for `m >= 5`, `floor(log_2 m) + 2 < m` (with equality at `m = 4`).
3. For `T_slow`, every pair of tips has its midpoint inside and a forbidden combination outside.
-/

set_option autoImplicit false

namespace P1ASlow
open SlowColors
noncomputable section
set_option maxHeartbeats 2000000

local instance : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)

theorem midpoint_eq_half (p q : Plane) : midpoint ℝ p q = (1/2:ℝ) • p + (1/2:ℝ) • q := by
  rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv, ← one_div]

/-! ## 1. Parameter bounds for `T_slow` -/

theorem h_lt (i : ℕ) : SlowColors.h i < t i ^ 2 := by
  have := mul_pos (loss_pos i) (sq_pos_of_pos (t_pos i))
  unfold SlowColors.h
  linarith

theorem loss_strictAnti : StrictAnti loss := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have e : loss (n + 1) = loss n * (1 / 2) := by
    unfold loss
    ring
  rw [e]
  have := loss_pos n
  linarith

/-- Combined parameter bounds for `T_slow`. -/
theorem line_549 :
    (∀ i, 0 < loss i ∧ loss i ≤ 1 / 8) ∧ StrictAnti loss ∧
    (∀ i, (7 / 8 : ℝ) * t i ^ 2 ≤ SlowColors.h i ∧ SlowColors.h i < t i ^ 2) ∧
    (∀ i j : ℕ, i < j → SlowColors.h j < SlowColors.h i) :=
  ⟨fun i => ⟨loss_pos i, loss_bound i⟩, loss_strictAnti, fun i => ⟨h_low i, h_lt i⟩,
   fun _ _ lt => h_strict lt⟩

/-! ## 2. Logarithmic color bound in Theorem 7.1(ii) -/

theorem log_two_add_two_lt {m : ℕ} (hm : 5 ≤ m) : Nat.log 2 m + 2 < m := by
  by_contra hc
  have hc' : m ≤ Nat.log 2 m + 2 := not_lt.mp hc
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  have h2 : k + 3 ≤ Nat.log 2 (k + 5) := by omega
  have h3 : 2 ^ (k + 3) ≤ 2 ^ Nat.log 2 (k + 5) := Nat.pow_le_pow_right (by norm_num) h2
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  omega

/-- At `m = 4`, `floor(log_2 4) + 2 = 4`, so `m >= 5` is sharp. -/
theorem log_two_four : Nat.log 2 4 + 2 = 4 := by
  have e : Nat.log 2 4 = 2 := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
  omega

/-- Theorem 7.1(ii): for `m >= 5`, there is a safe coloring with `floor(log_2 m) + 2 < m` colors. -/
theorem theorem_7_1_ii_log (m : ℕ) (hm : 5 ≤ m) :
    SafeBand T (1 / (m:ℝ)) (Nat.log 2 m + 2) ∧ Nat.log 2 m + 2 < m :=
  ⟨log_colors m (by omega), log_two_add_two_lt hm⟩

/-! ## 3. Tip pairs for `T_slow` -/

theorem tip_injective : Function.Injective tip := by
  intro i j e
  have e1 : t i = t j := congrArg Prod.fst e
  rcases lt_trichotomy i j with hij | hij | hij
  · have := t_sep hij
    have := t_pos j
    linarith
  · exact hij
  · have := t_sep hij
    have := t_pos i
    linarith

theorem tip_mid {i j : ℕ} (hij : i < j) : midpoint ℝ (tip i) (tip j) ∈ T := by
  rw [midpoint_eq_half]
  exact SlowColors.cross (a := 1/2) (b := 1/2) (tip_in i) (tip_in j) ⟨le_rfl, le_rfl⟩
    ⟨le_rfl, le_rfl⟩ hij (by norm_num) (by norm_num) (by norm_num)
    ((loss_bound i).trans (by norm_num)) ((loss_bound j).trans (by norm_num))

theorem tip_segment {i j : ℕ} (hij : i < j) : ¬ segment ℝ (tip i) (tip j) ⊆ T := by
  intro hs
  have hb : (0:ℝ) < loss i / 2 := by
    have := loss_pos i
    linarith
  apply SlowColors.out hij hb le_rfl
  apply hs
  exact ⟨1 - loss i / 2, loss i / 2, by linarith [loss_bound i], hb.le, by ring, rfl⟩

/-- Tip pairs for `T_slow`: midpoint inside, full segment outside. -/
theorem line_111_slow : Function.Injective tip ∧ ∀ i j : ℕ, i < j →
    midpoint ℝ (tip i) (tip j) ∈ T ∧ ¬ segment ℝ (tip i) (tip j) ⊆ T :=
  ⟨tip_injective, fun _ _ hij => ⟨tip_mid hij, tip_segment hij⟩⟩

end
end P1ASlow

#print axioms P1ASlow.line_549
#print axioms P1ASlow.log_two_add_two_lt
#print axioms P1ASlow.log_two_four
#print axioms P1ASlow.theorem_7_1_ii_log
#print axioms P1ASlow.line_111_slow
