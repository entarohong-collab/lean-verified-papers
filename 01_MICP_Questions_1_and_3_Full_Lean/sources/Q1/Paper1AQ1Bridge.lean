import FiniteCriteriaV2
import TwoColor
import Mathlib.Data.Set.Card

/-!
# Paper 1A: Bridges between Sections 3-5 and Section 6

Imports `FiniteCriteriaV2`, `PellMidpoint`, `PellBands`, and `TwoColor`.


1. `Stair.Pell.t = PellMid.t` and `PellMid.S = X(5/8)` (`Stair.Inside`).
2. Example 6.3 recovery of Theorem 3.1: `WholePaint (L = 1/2)` matches the midpoint-safe
      two-coloring of Theorem 3.1(ii); 2 colors succeed and 1 color fails.
3. Explicit coordinates of Theorem 3.1(iii): `(1,5/8)`, `(1/2,1/4)`, `(3/4,7/16)`; `not MidpointBound S 1`.
4. For `S`, `T`, and `X_delta`, every pair of tips has its midpoint inside and a forbidden combination outside.
5. Strict inequality `h_i < t_i^2` for `T`.
-/

set_option autoImplicit false

namespace P1AQ1
open Lift PellMid
noncomputable section
set_option maxHeartbeats 2000000

/-- Local `midpoint` instance matching `PellMid` and `PellWide`. -/
local instance : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)

theorem midpoint_eq_half (p q : Plane) : midpoint ℝ p q = (1/2:ℝ) • p + (1/2:ℝ) • q := by
  rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv, ← one_div]

/-! ## 1. Equality of the two Pell scale definitions -/

theorem seq_cast (n : ℕ) :
    (((PellLoss.seq n).1 : ℤ) : ℝ) = (Stair.Pell.seq n).1 ∧
      (((PellLoss.seq n).2 : ℤ) : ℝ) = (Stair.Pell.seq n).2 := by
  induction n with
  | zero => norm_num [PellLoss.seq, Stair.Pell.seq]
  | succ n ih =>
    simp only [PellLoss.seq, Stair.Pell.seq]
    push_cast
    rw [ih.1, ih.2]
    constructor <;> ring

theorem b_eq_cost (n : ℕ) : Stair.Pell.b n = ((Lift.cost (2 * n) : ℤ) : ℝ) := by
  unfold Stair.Pell.b Lift.cost
  push_cast
  rw [(seq_cast (2 * n)).2]

/-- `Stair.Pell.t` and `PellMid.t` define the exact same function. -/
theorem t_eq : Stair.Pell.t = PellMid.t := by
  funext n
  unfold Stair.Pell.t PellMid.t
  rw [b_eq_cost]

/-- Values of Proposition 2.1(iii) in `PellMid` (`B_i = A_{2i} = cost (2i)`). -/
theorem cost_values : Lift.cost (2 * 0) = 9 ∧ Lift.cost (2 * 1) = 209 ∧ Lift.cost (2 * 2) = 6969 := by
  norm_num [Lift.cost, PellLoss.seq]

/-- Theorem 3.1 set `S` coincides with `X(5/8)` on the negative Pell scale. -/
theorem S_eq : S = {p : Plane | Stair.Inside Stair.Pell.t (5 / 8) p.1 p.2} := by
  rw [t_eq]
  ext p
  constructor
  · rintro ⟨b, hc | ⟨i, u, v⟩⟩
    · obtain ⟨⟨b1, b2⟩, b3, b4⟩ := boxed.mp b
      exact ⟨⟨b1, b3, b2, b4⟩, Or.inl hc⟩
    · obtain ⟨⟨b1, b2⟩, b3, b4⟩ := boxed.mp b
      exact ⟨⟨b1, b3, b2, b4⟩, Or.inr ⟨i, u, v⟩⟩
  · rintro ⟨⟨b1, b3, b2, b4⟩, hc | ⟨i, u, v⟩⟩
    · exact ⟨boxed.mpr ⟨⟨b1, b2⟩, b3, b4⟩, Or.inl hc⟩
    · exact ⟨boxed.mpr ⟨⟨b1, b2⟩, b3, b4⟩, Or.inr ⟨i, u, v⟩⟩

/-! ## 2. Example 6.3 recovering Theorem 3.1 -/

/-- `WholePaint` at `L = 1/2` matches the same-color midpoint condition of Theorem 3.1(ii). -/
theorem whole_iff_midpoint_coloring (c : ℕ) :
    Stair.WholePaint Stair.Pell.t (5 / 8) (1 / 2) c ↔
      ∃ color : Plane → Fin c, ∀ p ∈ S, ∀ q ∈ S, color p = color q → midpoint ℝ p q ∈ S := by
  have e0 : (1:ℝ) - 1 / 2 = 1 / 2 := by norm_num
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun p hp q hq e => ?_⟩
    rw [S_eq] at hp hq ⊢
    have H := hf p q hp hq e (1 / 2) (by norm_num) le_rfl
    rw [e0] at H
    rw [midpoint_eq_half]
    exact H
  · rintro ⟨color, hc⟩
    refine ⟨color, fun p q hp hq e a ha1 ha2 => ?_⟩
    have ha : a = 1 / 2 := le_antisymm ha2 (by linarith)
    subst ha
    have M := hc p (by rw [S_eq]; exact hp) q (by rw [S_eq]; exact hq) e
    rw [S_eq, midpoint_eq_half] at M
    rw [e0]
    exact M

/-- Example 6.3 (`h = 5/8`) recovers the two-coloring of Theorem 3.1(ii), while one color fails. -/
theorem recover_theorem_3_1 :
    (∃ color : Plane → Fin 2, ∀ p ∈ S, ∀ q ∈ S, color p = color q → midpoint ℝ p q ∈ S) ∧
    ¬ (∃ color : Plane → Fin 1, ∀ p ∈ S, ∀ q ∈ S, color p = color q → midpoint ℝ p q ∈ S) :=
  ⟨(whole_iff_midpoint_coloring 2).mp Stair.Pell.whole_chromatic_examples.1.1,
   fun hc => Stair.Pell.whole_chromatic_examples.1.2 ((whole_iff_midpoint_coloring 1).mpr hc)⟩

/-! ## 3. Explicit coordinates of Theorem 3.1(iii) -/

theorem tip_zero : tip 0 = ((1:ℝ), (5/8:ℝ)) := by
  unfold tip height
  rw [t_zero]
  norm_num

theorem half_quarter_mem : ((1/2:ℝ), (1/4:ℝ)) ∈ S :=
  ⟨boxed.mpr (by norm_num),
    Or.inl (show ((1/2:ℝ), (1/4:ℝ)).1 ^ 2 ≤ ((1/2:ℝ), (1/4:ℝ)).2 by norm_num)⟩

theorem literal_out : ((3/4:ℝ), (7/16:ℝ)) ∉ S := by
  apply hole 0
  · rw [t_zero]
    norm_num
  · unfold height
    rw [t_zero]
    norm_num
  · norm_num

theorem literal_mid :
    midpoint ℝ ((1:ℝ), (5/8:ℝ)) ((1/2:ℝ), (1/4:ℝ)) = ((3/4:ℝ), (7/16:ℝ)) := by
  rw [← mid_std]
  norm_num [PellMid.mid]

/-- Theorem 3.1(iii) with the exact manuscript coordinates. -/
theorem theorem_3_1_iii :
    ((1:ℝ), (5/8:ℝ)) ∈ S ∧ ((1/2:ℝ), (1/4:ℝ)) ∈ S ∧
      midpoint ℝ ((1:ℝ), (5/8:ℝ)) ((1/2:ℝ), (1/4:ℝ)) = ((3/4:ℝ), (7/16:ℝ)) ∧
      ((3/4:ℝ), (7/16:ℝ)) ∉ S := by
  refine ⟨?_, half_quarter_mem, literal_mid, literal_out⟩
  rw [← tip_zero]
  exact tip_mem 0

lemma pair_forbidden {X : Set Plane} {p q : Plane} (o : midpoint ℝ p q ∉ X) :
    ∀ a ∈ ({p, q} : Set Plane), ∀ b ∈ ({p, q} : Set Plane), a ≠ b → midpoint ℝ a b ∉ X := by
  intro a ha b hb ab
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl ab
  · exact o
  · rw [midpoint_comm]
    exact o
  · exact absurd rfl ab

lemma pair_card {p q : Plane} (ne : p ≠ q) : Nat.card ({p, q} : Set Plane) = 2 := by
  rw [Nat.card_coe_set_eq, Set.ncard_pair ne]

theorem pair_family {X : Set Plane} {p q : Plane} (hp : p ∈ X) (hq : q ∈ X) (ne : p ≠ q)
    (o : midpoint ℝ p q ∉ X) : ¬ MidpointBound X 1 := by
  intro hb
  have c := (hb _ (Set.insert_subset hp (Set.singleton_subset_iff.mpr hq))
    (pair_forbidden o)).2
  rw [pair_card ne] at c
  omega

/-- Theorem 3.1(ii)-(iii): forbidden-midpoint bound 2 holds and 1 fails. -/
theorem S_bound_exactly_two : MidpointBound S 2 ∧ ¬ MidpointBound S 1 := by
  refine ⟨bound, ?_⟩
  have ne : ((1:ℝ), (5/8:ℝ)) ≠ ((1/2:ℝ), (1/4:ℝ)) := by norm_num
  apply pair_family theorem_3_1_iii.1 theorem_3_1_iii.2.1 ne
  rw [theorem_3_1_iii.2.2.1]
  exact theorem_3_1_iii.2.2.2

/-! ## 4. Tip pairs: midpoint inside, full segment outside -/

theorem S_tip_injective : Function.Injective tip := by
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

theorem S_tip_mid (i j : ℕ) : midpoint ℝ (tip i) (tip j) ∈ S := by
  rw [← mid_std]
  exact stair_mid (tip_mem i) (tip_mem j) ⟨i, le_rfl, le_rfl⟩ ⟨j, le_rfl, le_rfl⟩

theorem S_tip_segment {i j : ℕ} (hij : i < j) : ¬ segment ℝ (tip i) (tip j) ⊆ S := by
  intro hs
  apply third_out hij
  apply hs
  exact ⟨2/3, 1/3, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Tip pairs for `S` (Theorem 3.1). -/
theorem line_111_S : Function.Injective tip ∧ ∀ i j : ℕ, i < j →
    midpoint ℝ (tip i) (tip j) ∈ S ∧ ¬ segment ℝ (tip i) (tip j) ⊆ S :=
  ⟨S_tip_injective, fun i j hij => ⟨S_tip_mid i j, S_tip_segment hij⟩⟩

theorem T_tip_injective : Function.Injective PellWide.tip := by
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

theorem T_tip_mid {i j : ℕ} (hij : i < j) :
    midpoint ℝ (PellWide.tip i) (PellWide.tip j) ∈ PellWide.T := by
  rw [midpoint_eq_half]
  exact PellWide.cross (a := 1/2) (b := 1/2) (PellWide.tip_in i) (PellWide.tip_in j)
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hij (by norm_num) (by norm_num) (by norm_num)
    ((PellWide.loss_bound i).trans (by norm_num)) ((PellWide.loss_bound j).trans (by norm_num))

theorem T_tip_segment {i j : ℕ} (hij : i < j) :
    ¬ segment ℝ (PellWide.tip i) (PellWide.tip j) ⊆ PellWide.T := by
  intro hs
  obtain ⟨d, hd⟩ := PellWide.size_exists i
  apply PellWide.out d hij hd
  apply hs
  exact ⟨1 - PellWide.weight d, PellWide.weight d, by linarith [PellWide.weight_max d],
    (PellWide.weight_pos d).le, by ring, rfl⟩

/-- Tip pairs for `T` (Theorem 4.1). -/
theorem line_111_T : Function.Injective PellWide.tip ∧ ∀ i j : ℕ, i < j →
    midpoint ℝ (PellWide.tip i) (PellWide.tip j) ∈ PellWide.T ∧
      ¬ segment ℝ (PellWide.tip i) (PellWide.tip j) ⊆ PellWide.T :=
  ⟨T_tip_injective, fun _ _ hij => ⟨T_tip_mid hij, T_tip_segment hij⟩⟩

theorem cut_tip_mid {N i j : ℕ} (hi : N ≤ i) (hij : i < j) :
    midpoint ℝ (PellWide.tip i) (PellWide.tip j) ∈ PellTail.cut N := by
  refine ⟨T_tip_mid hij, Or.inr ?_⟩
  rw [midpoint_eq_half]
  show (1/2:ℝ) * t i + (1/2:ℝ) * t j ≤ t N
  have a1 := t_anti hi
  have a2 := t_anti (hi.trans hij.le)
  linarith

theorem cut_tip_segment {N i j : ℕ} (hij : i < j) :
    ¬ segment ℝ (PellWide.tip i) (PellWide.tip j) ⊆ PellTail.cut N :=
  fun hs => T_tip_segment hij (hs.trans Set.inter_subset_left)

/-- Tip pairs for `X_delta = cut N` (Theorem 5.1, `i >= N`). -/
theorem line_111_cut (N : ℕ) :
    (∀ i, N ≤ i → PellWide.tip i ∈ PellTail.cut N) ∧
    ∀ i j : ℕ, N ≤ i → i < j →
      midpoint ℝ (PellWide.tip i) (PellWide.tip j) ∈ PellTail.cut N ∧
        ¬ segment ℝ (PellWide.tip i) (PellWide.tip j) ⊆ PellTail.cut N :=
  ⟨fun _ hi => PellTail.tip_tail hi, fun _ _ hi hij => ⟨cut_tip_mid hi hij, cut_tip_segment hij⟩⟩

/-! ## 5. Strict bound `7/8 t_i^2 <= h_i < t_i^2` for `T` -/

theorem T_h_lt (i : ℕ) : PellWide.h i < t i ^ 2 := by
  have := mul_pos (PellWide.loss_pos i) (sq_pos_of_pos (t_pos i))
  unfold PellWide.h
  linarith

theorem line_291 (i : ℕ) : (7/8:ℝ) * t i ^ 2 ≤ PellWide.h i ∧ PellWide.h i < t i ^ 2 :=
  ⟨PellWide.h_low i, T_h_lt i⟩

end
end P1AQ1

#print axioms P1AQ1.seq_cast
#print axioms P1AQ1.b_eq_cost
#print axioms P1AQ1.t_eq
#print axioms P1AQ1.cost_values
#print axioms P1AQ1.S_eq
#print axioms P1AQ1.whole_iff_midpoint_coloring
#print axioms P1AQ1.recover_theorem_3_1
#print axioms P1AQ1.theorem_3_1_iii
#print axioms P1AQ1.S_bound_exactly_two
#print axioms P1AQ1.line_111_S
#print axioms P1AQ1.line_111_T
#print axioms P1AQ1.line_111_cut
#print axioms P1AQ1.line_291
