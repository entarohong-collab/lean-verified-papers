import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
import SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters.SL2F5Order120UniqueCentralInvolutionAndQuaternionSubgroup

/-!
# Nine Conjugacy Classes, Perfection, Non-Simplicity, Quasisimple Normal Trichotomy, and Simple Quotient of `SL_2(𝔽_5)`

This module establishes the conjugacy-class, commutator, and normal-subgroup structure of
`G120 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`:

1. `sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split`:
   Intrinsic partition of `G120` into `9` pairwise disjoint conjugacy classes of sizes
   `[1, 1, 30, 20, 20, 12, 12, 12, 12]` (`1 + 1 + 30 + 20 + 20 + 12 + 12 + 12 + 12 = 120`) and
   element orders `[1, 2, 4, 6, 3, 5, 5, 10, 10]`, separated by matrix trace in `ZMod 5` and off-diagonal
   quadratic residue tag in `{1, 4}`.
2. `sl2_f5_real_classes_and_central_negation_involution`:
   Every element `g : G120` is conjugate to `g⁻¹` (all `9` conjugacy classes are real), and
   multiplication by `-1` induces the class involution `0 ↔ 1`, `2 ↔ 2`, `3 ↔ 4`, `5 ↔ 7`, `6 ↔ 8`.
3. `sl2_f5_perfect_commutator_eq_top_and_nonsolvable`:
   Every element of `G120` is a single commutator `u * v * u⁻¹ * v⁻¹`, hence `commutator G120 = ⊤`
   and `¬ Group.IsSolvable G120`.
4. `sl2_f5_not_simple_and_normal_subgroup_trichotomy`:
   `¬ IsSimpleGroup G120` (since `Subgroup.center G120` has order `2`), and every normal subgroup
   `N : Subgroup G120` `[N.Normal]` satisfies `N = ⊥ ∨ N = Subgroup.center G120 ∨ N = ⊤`.
5. `sl2_f5_central_quotient_simple_order_sixty`:
   The central quotient `G120 ⧸ Subgroup.center G120` has exact order `60` and satisfies
   `IsSimpleGroup (G120 ⧸ Subgroup.center G120)`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

namespace SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-! ## Section 1: Intrinsic `9`-Class Classifier and Partition `1 + 1 + 30 + 20 + 20 + 12 + 12 + 12 + 12 = 120` -/

private theorem card_filter_sl2F5
    (P : G120 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun k : Fin 120 => P (sl2F5EquivFin120 k))).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (sl2F5EquivFin120.subtypeEquiv (fun _ => Iff.rfl)).symm

/-- Off-diagonal quadratic tag in `ZMod 5` (`1` on squares `{1, 4}`, `4` on non-squares `{2, 3}`). -/
def sl2F5QuadTag (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) : ZMod 5 :=
  if M 1 0 ≠ 0 then M 1 0 ^ 2 else M 0 1 ^ 2

/-- Intrinsic conjugacy-class index in `Fin 9` for `g : G120`:
`0: 1A (ord 1, tr 2)`, `1: 2A (-I, ord 2, tr 3)`, `2: 4A (ord 4, tr 0)`,
`3: 6A (ord 6, tr 1)`, `4: 3A (ord 3, tr 4)`, `5: 5A (ord 5, tr 2, tag 1)`,
`6: 5B (ord 5, tr 2, tag 4)`, `7: 10A (ord 10, tr 3, tag 1)`, `8: 10B (ord 10, tr 3, tag 4)`. -/
def sl2F5ClassIdx (g : G120) : Fin 9 :=
  if g = 1 then 0
  else if g = -1 then 1
  else if Matrix.trace g.1 = 0 then 2
  else if Matrix.trace g.1 = 1 then 3
  else if Matrix.trace g.1 = 4 then 4
  else if Matrix.trace g.1 = 2 then
    if sl2F5QuadTag g.1 = 1 then 5 else 6
  else
    if sl2F5QuadTag g.1 = 1 then 7 else 8

/-- Canonical representative in `G120` for each conjugacy class `c : Fin 9`. -/
def sl2F5ClassRep : Fin 9 → G120
  | ⟨0, _⟩ => sl2F5EquivFin120 ⟨0, by decide⟩
  | ⟨1, _⟩ => sl2F5EquivFin120 ⟨1, by decide⟩
  | ⟨2, _⟩ => sl2F5EquivFin120 ⟨2, by decide⟩
  | ⟨3, _⟩ => sl2F5EquivFin120 ⟨3, by decide⟩
  | ⟨4, _⟩ => sl2F5EquivFin120 ⟨6, by decide⟩
  | ⟨5, _⟩ => sl2F5EquivFin120 ⟨4, by decide⟩
  | ⟨6, _⟩ => sl2F5EquivFin120 ⟨9, by decide⟩
  | ⟨7, _⟩ => sl2F5EquivFin120 ⟨5, by decide⟩
  | ⟨8, _⟩ => sl2F5EquivFin120 ⟨10, by decide⟩

/-- Sizes `[1, 1, 30, 20, 20, 12, 12, 12, 12]` of the `9` conjugacy classes of `G120`. -/
def sl2F5ClassSize : Fin 9 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 30
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 20
  | ⟨5, _⟩ => 12
  | ⟨6, _⟩ => 12
  | ⟨7, _⟩ => 12
  | ⟨8, _⟩ => 12

/-- Element orders `[1, 2, 4, 6, 3, 5, 5, 10, 10]` across the `9` conjugacy classes of `G120`. -/
def sl2F5ClassOrder : Fin 9 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 5
  | ⟨7, _⟩ => 10
  | ⟨8, _⟩ => 10

/-- Conjugacy class Finset `{ g : G120 | sl2F5ClassIdx g = c }`. -/
def sl2F5ClassFinset (c : Fin 9) : Finset G120 :=
  Finset.univ.filter (fun g => sl2F5ClassIdx g = c)

/-- Conjugacy witness table (`120` entries) giving `w` with `w * rep * w⁻¹ = g`. -/
def sl2F5ConjWitArr : Array ℕ :=
#[
  0, 0, 0, 0, 0, 0, 0, 28, 35, 0, 0, 37, 57, 29, 6, 3, 32, 7, 10, 8, 11, 9, 61, 36,
  51, 41, 3, 4, 5, 6, 2, 8, 39, 32, 9, 30, 4, 58, 6, 27, 35, 10, 7, 9, 11, 8, 40, 39,
  38, 37, 36, 5, 3, 6, 4, 2, 27, 34, 7, 8, 36, 59, 33, 4, 2, 30, 11, 7, 8, 9, 10, 32,
  33, 34, 35, 31, 4, 6, 3, 5, 2, 29, 38, 7, 11, 31, 60, 28, 5, 2, 31, 8, 7, 11, 10, 9,
  56, 31, 66, 26, 6, 5, 4, 3, 2, 11, 33, 40, 10, 26, 5, 56, 3, 34, 26, 9, 7, 10, 8, 11
]

private def sl2F5ConjWitIdx (k : Fin 120) : Fin 120 :=
  ⟨Nat.mod (sl2F5ConjWitArr.getD k.val 0) 120, Nat.mod_lt _ (by decide)⟩

private theorem sl2F5ConjWit_fin120 :
    ∀ k : Fin 120,
      sl2F5EquivFin120 (sl2F5ConjWitIdx k) *
        sl2F5ClassRep (sl2F5ClassIdx (sl2F5EquivFin120 k)) *
        (sl2F5EquivFin120 (sl2F5ConjWitIdx k))⁻¹ =
        sl2F5EquivFin120 k := by
  decide

private theorem sl2F5_conj_rep_classIdx :
    ∀ (c : Fin 9) (k : Fin 120),
      sl2F5ClassIdx (sl2F5EquivFin120 k * sl2F5ClassRep c * (sl2F5EquivFin120 k)⁻¹) = c := by
  decide

private theorem sl2F5_isConj_rep (g : G120) :
    IsConj (sl2F5ClassRep (sl2F5ClassIdx g)) g := by
  let k := sl2F5EquivFin120.symm g
  have hkg : sl2F5EquivFin120 k = g := sl2F5EquivFin120.apply_symm_apply g
  have h := sl2F5ConjWit_fin120 k
  rw [hkg] at h
  exact isConj_iff.mpr ⟨sl2F5EquivFin120 (sl2F5ConjWitIdx k), h⟩

private theorem sl2F5ClassIdx_conj (h g : G120) :
    sl2F5ClassIdx (h * g * h⁻¹) = sl2F5ClassIdx g := by
  let c := sl2F5ClassIdx g
  let r := sl2F5ClassRep c
  obtain ⟨w, hw⟩ := isConj_iff.mp (sl2F5_isConj_rep g)
  have hwr : w * r * w⁻¹ = g := hw
  have hmul : h * g * h⁻¹ = (h * w) * r * (h * w)⁻¹ := by
    rw [← hwr]
    group
  let u := sl2F5EquivFin120.symm (h * w)
  have hu : sl2F5EquivFin120 u = h * w := sl2F5EquivFin120.apply_symm_apply (h * w)
  rw [hmul, ← hu]
  exact sl2F5_conj_rep_classIdx c u

private theorem sl2F5_isConj_iff_classIdx_eq (g h : G120) :
    IsConj g h ↔ sl2F5ClassIdx g = sl2F5ClassIdx h := by
  constructor
  · intro hconj
    obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
    exact (sl2F5ClassIdx_conj u g).symm
  · intro heq
    have hg : IsConj g (sl2F5ClassRep (sl2F5ClassIdx g)) := (sl2F5_isConj_rep g).symm
    have hh : IsConj (sl2F5ClassRep (sl2F5ClassIdx h)) h := sl2F5_isConj_rep h
    rw [heq] at hg
    exact hg.trans hh

private theorem sl2F5ClassRep_idx : ∀ c : Fin 9, sl2F5ClassIdx (sl2F5ClassRep c) = c := by
  decide

private theorem sl2F5_class_card_eq (c : Fin 9) :
    (sl2F5ClassFinset c).card = sl2F5ClassSize c := by
  unfold sl2F5ClassFinset
  rw [card_filter_sl2F5]
  fin_cases c <;> decide

private theorem conj_pow_eq_one_iff_sl2
    {G : Type*} [Group G] (u x : G) (n : ℕ) :
    (u * x * u⁻¹) ^ n = 1 ↔ x ^ n = 1 := by
  have hpow : (u * x * u⁻¹) ^ n = u * x ^ n * u⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      group
  rw [hpow]
  constructor
  · intro h1
    calc
      x ^ n = u⁻¹ * (u * x ^ n * u⁻¹) * u := by group
      _ = u⁻¹ * 1 * u := by rw [h1]
      _ = 1 := by group
  · intro h1
    rw [h1, mul_one, mul_inv_cancel]

private theorem orderOf_conj_eq_sl2
    {G : Type*} [Group G] (u x : G) :
    orderOf (u * x * u⁻¹) = orderOf x := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, conj_pow_eq_one_iff_sl2]
    exact pow_orderOf_eq_one x
  · rw [orderOf_dvd_iff_pow_eq_one, ← conj_pow_eq_one_iff_sl2 u x]
    exact pow_orderOf_eq_one (u * x * u⁻¹)

private theorem sl2F5ClassRep_orderOf (c : Fin 9) :
    orderOf (sl2F5ClassRep c) = sl2F5ClassOrder c := by
  fin_cases c
  · change orderOf (sl2F5ClassRep 0) = 1
    have h1 : sl2F5ClassRep 0 = 1 := by decide
    rw [h1, orderOf_one]
  · change orderOf (sl2F5ClassRep 1) = 2
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m
    decide
  · change orderOf (sl2F5ClassRep 2) = 4
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · change orderOf (sl2F5ClassRep 3) = 6
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · change orderOf (sl2F5ClassRep 4) = 3
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · change orderOf (sl2F5ClassRep 5) = 5
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · change orderOf (sl2F5ClassRep 6) = 5
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · change orderOf (sl2F5ClassRep 7) = 10
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · change orderOf (sl2F5ClassRep 8) = 10
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide

private theorem sl2F5_orderOf_eq_classOrder (g : G120) :
    orderOf g = sl2F5ClassOrder (sl2F5ClassIdx g) := by
  let r := sl2F5ClassRep (sl2F5ClassIdx g)
  obtain ⟨u, hu⟩ := isConj_iff.mp (sl2F5_isConj_rep g)
  have hur : u * r * u⁻¹ = g := hu
  have hord : orderOf g = orderOf r := by
    rw [← hur]
    exact orderOf_conj_eq_sl2 u r
  exact hord.trans (sl2F5ClassRep_orderOf (sl2F5ClassIdx g))

/-- **Theorem 1 (`sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split`)**:
`G120 = SL_2(𝔽_5)` partitions into `9` pairwise disjoint conjugacy classes of exact sizes
`[1, 1, 30, 20, 20, 12, 12, 12, 12]` (`∑ = 120`) and element orders
`[1, 2, 4, 6, 3, 5, 5, 10, 10]`, with `IsConj g h ↔ sl2F5ClassIdx g = sl2F5ClassIdx h`. -/
theorem sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split :
    (∀ g h : G120, IsConj g h ↔ sl2F5ClassIdx g = sl2F5ClassIdx h) ∧
    (∀ c : Fin 9, sl2F5ClassIdx (sl2F5ClassRep c) = c) ∧
    (∀ c₁ c₂ : Fin 9, c₁ ≠ c₂ → Disjoint (sl2F5ClassFinset c₁) (sl2F5ClassFinset c₂)) ∧
    (∀ c : Fin 9, (sl2F5ClassFinset c).card = sl2F5ClassSize c) ∧
    (∑ c : Fin 9, sl2F5ClassSize c) = 120 ∧
    (∀ g : G120, orderOf g = sl2F5ClassOrder (sl2F5ClassIdx g)) := by
  refine ⟨sl2F5_isConj_iff_classIdx_eq, sl2F5ClassRep_idx, ?_,
    sl2F5_class_card_eq, by decide, sl2F5_orderOf_eq_classOrder⟩
  intro c₁ c₂ hne
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  unfold sl2F5ClassFinset at hg₁ hg₂
  have h1 := (Finset.mem_filter.mp hg₁).2
  have h2 := (Finset.mem_filter.mp hg₂).2
  exact hne (h1.symm.trans h2)

/-! ## Section 2: Reality of All `9` Classes (`IsConj g g⁻¹`) and Central Negation Involution -/

/-- Class permutation induced by central negation `g ↦ -g` (`0↔1`, `2↔2`, `3↔4`, `5↔7`, `6↔8`). -/
def sl2F5NegClassSwap : Fin 9 → Fin 9
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 7
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 5
  | ⟨8, _⟩ => 6

private theorem sl2F5_inv_and_neg_class_fin120 :
    ∀ k : Fin 120,
      let g := sl2F5EquivFin120 k
      sl2F5ClassIdx g⁻¹ = sl2F5ClassIdx g ∧
      sl2F5ClassIdx (-g) = sl2F5NegClassSwap (sl2F5ClassIdx g) := by
  decide

private theorem sl2F5ClassIdx_inv (g : G120) :
    sl2F5ClassIdx g⁻¹ = sl2F5ClassIdx g := by
  let k := sl2F5EquivFin120.symm g
  have hkg : sl2F5EquivFin120 k = g := sl2F5EquivFin120.apply_symm_apply g
  have h := (sl2F5_inv_and_neg_class_fin120 k).1
  rwa [hkg] at h

private theorem sl2F5ClassIdx_neg (g : G120) :
    sl2F5ClassIdx (-g) = sl2F5NegClassSwap (sl2F5ClassIdx g) := by
  let k := sl2F5EquivFin120.symm g
  have hkg : sl2F5EquivFin120 k = g := sl2F5EquivFin120.apply_symm_apply g
  have h := (sl2F5_inv_and_neg_class_fin120 k).2
  rwa [hkg] at h

/-- **Theorem 2 (`sl2_f5_real_classes_and_central_negation_involution`)**:
Every element `g : G120` is conjugate to its inverse `g⁻¹` (`sl2F5ClassIdx g⁻¹ = sl2F5ClassIdx g`),
and central negation `g ↦ -g` acts on the `9` classes by the involution `sl2F5NegClassSwap`. -/
theorem sl2_f5_real_classes_and_central_negation_involution :
    (∀ g : G120, sl2F5ClassIdx g⁻¹ = sl2F5ClassIdx g) ∧
    (∀ g : G120, IsConj g g⁻¹) ∧
    (∀ c : Fin 9, sl2F5NegClassSwap (sl2F5NegClassSwap c) = c) ∧
    (∀ g : G120, sl2F5ClassIdx (-g) = sl2F5NegClassSwap (sl2F5ClassIdx g)) := by
  refine ⟨sl2F5ClassIdx_inv, fun g => ?_, by decide, sl2F5ClassIdx_neg⟩
  exact (sl2F5_isConj_iff_classIdx_eq g g⁻¹).mpr (sl2F5ClassIdx_inv g).symm

/-! ## Section 3: Single-Commutator Perfection (`commutator G120 = ⊤`) and Non-Solvability -/

/-- First commutator witness array (`120` entries) with `⁅u_k, v_k⁆ = g_k`. -/
def sl2F5CommUArr : Array ℕ :=
#[
  0, 2, 7, 4, 7, 4, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 5, 7, 5, 7, 24, 22,
  25, 23, 36, 2, 37, 33, 7, 26, 29, 2, 7, 28, 41, 30, 7, 2, 43, 31, 7, 30, 35, 2, 2, 3,
  11, 8, 6, 6, 2, 3, 35, 7, 11, 6, 2, 3, 29, 8, 29, 6, 2, 3, 3, 7, 35, 6, 2, 2,
  8, 3, 6, 11, 8, 2, 35, 3, 6, 6, 40, 2, 7, 3, 3, 6, 7, 2, 29, 11, 3, 6, 28, 2,
  4, 6, 3, 5, 5, 2, 4, 6, 3, 3, 5, 2, 4, 6, 6, 3, 5, 2, 4, 4, 6, 3, 5, 2
]

/-- Second commutator witness array (`120` entries) with `⁅u_k, v_k⁆ = g_k`. -/
def sl2F5CommVArr : Array ℕ :=
#[
  0, 7, 44, 10, 35, 3, 6, 40, 5, 27, 59, 11, 32, 4, 29, 60, 8, 28, 9, 34, 6, 3, 46, 46,
  46, 46, 46, 30, 28, 3, 41, 46, 32, 36, 33, 3, 46, 11, 31, 31, 40, 46, 26, 8, 44, 26, 57, 29,
  37, 28, 32, 11, 6, 27, 37, 43, 3, 4, 37, 9, 46, 6, 43, 10, 35, 5, 8, 29, 46, 34, 3, 28,
  43, 35, 37, 29, 3, 9, 47, 32, 5, 8, 43, 38, 5, 6, 11, 3, 4, 34, 48, 6, 4, 40, 37, 10,
  8, 9, 10, 11, 4, 58, 61, 39, 7, 34, 3, 39, 7, 33, 38, 28, 7, 33, 6, 5, 7, 33, 56, 56
]

private def sl2F5CommUIdx (k : Fin 120) : Fin 120 :=
  ⟨Nat.mod (sl2F5CommUArr.getD k.val 0) 120, Nat.mod_lt _ (by decide)⟩

private def sl2F5CommVIdx (k : Fin 120) : Fin 120 :=
  ⟨Nat.mod (sl2F5CommVArr.getD k.val 0) 120, Nat.mod_lt _ (by decide)⟩

private theorem sl2F5_single_commutator_fin120 :
    ∀ k : Fin 120,
      sl2F5EquivFin120 (sl2F5CommUIdx k) * sl2F5EquivFin120 (sl2F5CommVIdx k) *
        (sl2F5EquivFin120 (sl2F5CommUIdx k))⁻¹ * (sl2F5EquivFin120 (sl2F5CommVIdx k))⁻¹ =
        sl2F5EquivFin120 k := by
  decide

private theorem sl2F5_every_elem_single_commutator (g : G120) :
    ∃ u v : G120, u * v * u⁻¹ * v⁻¹ = g := by
  let k := sl2F5EquivFin120.symm g
  have hkg : sl2F5EquivFin120 k = g := sl2F5EquivFin120.apply_symm_apply g
  exact ⟨sl2F5EquivFin120 (sl2F5CommUIdx k), sl2F5EquivFin120 (sl2F5CommVIdx k),
    (sl2F5_single_commutator_fin120 k).trans hkg⟩

private theorem sl2F5_commutator_eq_top : commutator G120 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨u, v, huv⟩ := sl2F5_every_elem_single_commutator g
  rw [← huv, ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)

private theorem sl2F5_derivedSeries_eq_top (n : ℕ) : derivedSeries G120 n = ⊤ := by
  induction n with
  | zero => exact derivedSeries_zero G120
  | succ n ih =>
    rw [derivedSeries_succ, ih]
    exact sl2F5_commutator_eq_top

private theorem sl2F5_not_isSolvable : ¬ Group.IsSolvable G120 := by
  rintro ⟨n, hn⟩
  rw [sl2F5_derivedSeries_eq_top n] at hn
  have hmem : (-1 : G120) ∈ (⊤ : Subgroup G120) := Subgroup.mem_top _
  rw [hn, Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- **Theorem 3 (`sl2_f5_perfect_commutator_eq_top_and_nonsolvable`)**:
Every element of `G120` is a single commutator `u * v * u⁻¹ * v⁻¹`, `commutator G120 = ⊤`,
`G120 ⧸ commutator G120` is a subsingleton, and `¬ Group.IsSolvable G120`. -/
theorem sl2_f5_perfect_commutator_eq_top_and_nonsolvable :
    (∀ g : G120, ∃ u v : G120, u * v * u⁻¹ * v⁻¹ = g) ∧
    commutator G120 = ⊤ ∧
    Subsingleton (G120 ⧸ commutator G120) ∧
    ¬ Group.IsSolvable G120 := by
  refine ⟨sl2F5_every_elem_single_commutator, sl2F5_commutator_eq_top, ?_, sl2F5_not_isSolvable⟩
  constructor
  intro x y
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      rw [QuotientGroup.eq, sl2F5_commutator_eq_top]
      exact Subgroup.mem_top _

/-! ## Section 4: Non-Simplicity and Quasisimple Normal Subgroup Trichotomy -/

private theorem normal_class_divisibility_fin256 :
    ∀ m : Fin 256,
      let b₁ := Nat.testBit m.val 0
      let b₂ := Nat.testBit m.val 1
      let b₃ := Nat.testBit m.val 2
      let b₄ := Nat.testBit m.val 3
      let b₅ := Nat.testBit m.val 4
      let b₆ := Nat.testBit m.val 5
      let b₇ := Nat.testBit m.val 6
      let b₈ := Nat.testBit m.val 7
      Nat.mod 120
        (1 + b₁.toNat + 30 * b₂.toNat + 20 * b₃.toNat + 20 * b₄.toNat +
          12 * b₅.toNat + 12 * b₆.toNat + 12 * b₇.toNat + 12 * b₈.toNat) = 0 →
        ((b₁ = false ∧ b₂ = false ∧ b₃ = false ∧ b₄ = false ∧
            b₅ = false ∧ b₆ = false ∧ b₇ = false ∧ b₈ = false) ∨
          (b₁ = true ∧ b₂ = false ∧ b₃ = false ∧ b₄ = false ∧
            b₅ = false ∧ b₆ = false ∧ b₇ = false ∧ b₈ = false) ∨
          (b₁ = true ∧ b₂ = true ∧ b₃ = true ∧ b₄ = true ∧
            b₅ = true ∧ b₆ = true ∧ b₇ = true ∧ b₈ = true)) := by
  decide

private theorem normal_class_divisibility_256
    (b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool)
    (hmod : Nat.mod 120
      (1 + b₁.toNat + 30 * b₂.toNat + 20 * b₃.toNat + 20 * b₄.toNat +
        12 * b₅.toNat + 12 * b₆.toNat + 12 * b₇.toNat + 12 * b₈.toNat) = 0) :
    ((b₁ = false ∧ b₂ = false ∧ b₃ = false ∧ b₄ = false ∧
        b₅ = false ∧ b₆ = false ∧ b₇ = false ∧ b₈ = false) ∨
      (b₁ = true ∧ b₂ = false ∧ b₃ = false ∧ b₄ = false ∧
        b₅ = false ∧ b₆ = false ∧ b₇ = false ∧ b₈ = false) ∨
      (b₁ = true ∧ b₂ = true ∧ b₃ = true ∧ b₄ = true ∧
        b₅ = true ∧ b₆ = true ∧ b₇ = true ∧ b₈ = true)) := by
  let code : Fin 256 :=
    ⟨b₁.toNat + 2 * b₂.toNat + 4 * b₃.toNat + 8 * b₄.toNat +
      16 * b₅.toNat + 32 * b₆.toNat + 64 * b₇.toNat + 128 * b₈.toNat,
      by cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
         cases b₅ <;> cases b₆ <;> cases b₇ <;> cases b₈ <;> decide⟩
  have hbits :
      Nat.testBit code.val 0 = b₁ ∧ Nat.testBit code.val 1 = b₂ ∧
      Nat.testBit code.val 2 = b₃ ∧ Nat.testBit code.val 3 = b₄ ∧
      Nat.testBit code.val 4 = b₅ ∧ Nat.testBit code.val 5 = b₆ ∧
      Nat.testBit code.val 6 = b₇ ∧ Nat.testBit code.val 7 = b₈ := by
    dsimp [code]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
      cases b₅ <;> cases b₆ <;> cases b₇ <;> cases b₈ <;> decide
  have hres := normal_class_divisibility_fin256 code
  dsimp only at hres
  rw [hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1,
    hbits.2.2.2.2.1, hbits.2.2.2.2.2.1, hbits.2.2.2.2.2.2.1, hbits.2.2.2.2.2.2.2] at hres
  exact hres hmod

private theorem normal_mem_iff_rep_mem_sl2F5
    (N : Subgroup G120) [hN : N.Normal] (g : G120) :
    g ∈ N ↔ sl2F5ClassRep (sl2F5ClassIdx g) ∈ N := by
  let r := sl2F5ClassRep (sl2F5ClassIdx g)
  obtain ⟨w, hw⟩ := isConj_iff.mp (sl2F5_isConj_rep g)
  have hwr : w * r * w⁻¹ = g := hw
  constructor
  · intro hg
    have hinv : w⁻¹ * g * (w⁻¹)⁻¹ = r := by
      rw [← hwr]
      group
    change r ∈ N
    rw [← hinv]
    exact hN.conj_mem g hg w⁻¹
  · intro hrep
    rw [← hwr]
    exact hN.conj_mem _ hrep w

private theorem sl2F5_normal_trichotomy
    (N : Subgroup G120) [hN : N.Normal] :
    N = ⊥ ∨ N = Subgroup.center G120 ∨ N = ⊤ := by
  classical
  let b : Fin 9 → Bool := fun c => decide (sl2F5ClassRep c ∈ N)
  have hb0 : b 0 = true := by
    dsimp [b]
    rw [decide_eq_true_iff]
    have h1 : sl2F5ClassRep 0 = 1 := by decide
    rw [h1]
    exact N.one_mem
  have hcard_N : Fintype.card N = ∑ c : Fin 9, (b c).toNat * sl2F5ClassSize c := by
    have hsub : Fintype.card N =
        (Finset.univ.filter (fun g : G120 => g ∈ N)).card := by
      rw [← Fintype.card_subtype]
    rw [hsub]
    have hpart :
        (Finset.univ.filter (fun g : G120 => g ∈ N)).card =
          ∑ c : Fin 9,
            ((Finset.univ.filter (fun g : G120 => g ∈ N)).filter
              (fun g => sl2F5ClassIdx g = c)).card := by
      exact Finset.card_eq_sum_card_fiberwise
        (f := sl2F5ClassIdx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hrc : sl2F5ClassRep c ∈ N
    · have hbc : (b c).toNat = 1 := by simp [b, hrc]
      rw [hbc, one_mul]
      have hfilt :
          ((Finset.univ.filter (fun g : G120 => g ∈ N)).filter
            (fun g => sl2F5ClassIdx g = c)) = sl2F5ClassFinset c := by
        ext g
        unfold sl2F5ClassFinset
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hgc
        rw [normal_mem_iff_rep_mem_sl2F5 N g, hgc]
        exact hrc
      rw [hfilt, sl2F5_class_card_eq]
    · have hbc : (b c).toNat = 0 := by simp [b, hrc]
      rw [hbc, zero_mul]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg
      rw [Finset.mem_filter] at hg
      intro hgc
      have hmem := (normal_mem_iff_rep_mem_sl2F5 N g).mp hg.2
      rw [hgc] at hmem
      exact hrc hmem
  have hsum_expand :
      (∑ c : Fin 9, (b c).toNat * sl2F5ClassSize c) =
        1 + (b 1).toNat + 30 * (b 2).toNat + 20 * (b 3).toNat + 20 * (b 4).toNat +
          12 * (b 5).toNat + 12 * (b 6).toNat + 12 * (b 7).toNat + 12 * (b 8).toNat := by
    have hfin9 :
        (∑ c : Fin 9, (b c).toNat * sl2F5ClassSize c) =
          (b 0).toNat * sl2F5ClassSize 0 + (b 1).toNat * sl2F5ClassSize 1 +
            (b 2).toNat * sl2F5ClassSize 2 + (b 3).toNat * sl2F5ClassSize 3 +
            (b 4).toNat * sl2F5ClassSize 4 + (b 5).toNat * sl2F5ClassSize 5 +
            (b 6).toNat * sl2F5ClassSize 6 + (b 7).toNat * sl2F5ClassSize 7 +
            (b 8).toNat * sl2F5ClassSize 8 := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hfin9, hb0]
    simp [sl2F5ClassSize]
    ring
  have hdvd : Fintype.card N ∣ 120 := by
    have hd := Subgroup.card_subgroup_dvd_card N
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      sl2_f5_card_120_and_fin120_equivalence.1] at hd
  rw [hcard_N, hsum_expand] at hdvd
  have hmod := Nat.mod_eq_zero_of_dvd hdvd
  have hcases := normal_class_divisibility_256
    (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) hmod
  rcases hcases with
      ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ |
      ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ |
      ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hrep := (normal_mem_iff_rep_mem_sl2F5 N g).mp hg
    have hbc : b (sl2F5ClassIdx g) = true := by simp [b, hrep]
    have hc0 : sl2F5ClassIdx g = 0 := by
      generalize hc : sl2F5ClassIdx g = c
      rw [hc] at hbc
      fin_cases c
      · rfl
      · exact False.elim (by simp [hb1] at hbc)
      · exact False.elim (by simp [hb2] at hbc)
      · exact False.elim (by simp [hb3] at hbc)
      · exact False.elim (by simp [hb4] at hbc)
      · exact False.elim (by simp [hb5] at hbc)
      · exact False.elim (by simp [hb6] at hbc)
      · exact False.elim (by simp [hb7] at hbc)
      · exact False.elim (by simp [hb8] at hbc)
    have hord1 : orderOf g = 1 := by rw [sl2F5_orderOf_eq_classOrder, hc0]; rfl
    exact orderOf_eq_one_iff.mp hord1
  · right
    left
    ext g
    rw [sl2_f5_center_order_two_and_unique_involution.1, normal_mem_iff_rep_mem_sl2F5 N g]
    constructor
    · intro hrep
      have hbc : b (sl2F5ClassIdx g) = true := by simp [b, hrep]
      have hc01 : sl2F5ClassIdx g = 0 ∨ sl2F5ClassIdx g = 1 := by
        generalize hc : sl2F5ClassIdx g = c
        rw [hc] at hbc
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (by simp [hb2] at hbc)
        · exact False.elim (by simp [hb3] at hbc)
        · exact False.elim (by simp [hb4] at hbc)
        · exact False.elim (by simp [hb5] at hbc)
        · exact False.elim (by simp [hb6] at hbc)
        · exact False.elim (by simp [hb7] at hbc)
        · exact False.elim (by simp [hb8] at hbc)
      rcases hc01 with hc0 | hc1
      · left
        have hord1 : orderOf g = 1 := by rw [sl2F5_orderOf_eq_classOrder, hc0]; rfl
        exact orderOf_eq_one_iff.mp hord1
      · right
        unfold sl2F5ClassIdx at hc1
        split_ifs at hc1 <;> first | assumption | exact absurd hc1 (by decide)
    · rintro (rfl | rfl)
      · have hc0 : sl2F5ClassIdx 1 = 0 := by decide
        rw [hc0]
        exact of_decide_eq_true hb0
      · have hc1 : sl2F5ClassIdx (-1) = 1 := by decide
        rw [hc1]
        exact of_decide_eq_true hb1
  · right
    right
    rw [eq_top_iff]
    intro g _
    rw [normal_mem_iff_rep_mem_sl2F5 N g]
    have hbc : b (sl2F5ClassIdx g) = true := by
      generalize sl2F5ClassIdx g = c
      fin_cases c
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
      · exact hb4
      · exact hb5
      · exact hb6
      · exact hb7
      · exact hb8
    exact of_decide_eq_true hbc

private theorem sl2F5_not_isSimpleGroup : ¬ IsSimpleGroup G120 := by
  intro hsimp
  have hcent_bot_or_top :=
    @IsSimpleGroup.eq_bot_or_eq_top_of_normal G120 _ hsimp (Subgroup.center G120) inferInstance
  rcases hcent_bot_or_top with hbot | htop
  · have hmem : (-1 : G120) ∈ Subgroup.center G120 :=
      (sl2_f5_center_order_two_and_unique_involution.1 (-1)).mpr (Or.inr rfl)
    rw [hbot, Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  · have hg : sl2F5GenT ∈ Subgroup.center G120 := by
      rw [htop]
      exact Subgroup.mem_top sl2F5GenT
    have h1 := (sl2_f5_center_order_two_and_unique_involution.1 sl2F5GenT).mp hg
    exact absurd h1 (by decide)

/-- **Theorem 4 (`sl2_f5_not_simple_and_normal_subgroup_trichotomy`)**:
`G120 = SL_2(𝔽_5)` is not simple (`Subgroup.center G120` is a proper nontrivial normal subgroup
of order `2`), and every normal subgroup `N : Subgroup G120` `[N.Normal]` satisfies the exact
quasisimple trichotomy `N = ⊥ ∨ N = Subgroup.center G120 ∨ N = ⊤`. -/
theorem sl2_f5_not_simple_and_normal_subgroup_trichotomy :
    ¬ IsSimpleGroup G120 ∧
    Subgroup.center G120 ≠ ⊥ ∧
    Subgroup.center G120 ≠ ⊤ ∧
    (∀ (N : Subgroup G120) [N.Normal],
      N = ⊥ ∨ N = Subgroup.center G120 ∨ N = ⊤) := by
  refine ⟨sl2F5_not_isSimpleGroup, ?_, ?_, @sl2F5_normal_trichotomy⟩
  · intro hbot
    have hmem : (-1 : G120) ∈ Subgroup.center G120 :=
      (sl2_f5_center_order_two_and_unique_involution.1 (-1)).mpr (Or.inr rfl)
    rw [hbot, Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  · intro htop
    have hg : sl2F5GenT ∈ Subgroup.center G120 := by rw [htop]; exact Subgroup.mem_top _
    exact absurd ((sl2_f5_center_order_two_and_unique_involution.1 sl2F5GenT).mp hg) (by decide)

/-! ## Section 5: Simplicity and Order `60` of the Central Quotient `SL_2(𝔽_5) ⧸ Z(SL_2(𝔽_5))` -/

/-- Central quotient `PSL2F5 := SL_2(𝔽_5) ⧸ Subgroup.center SL_2(𝔽_5)`. -/
abbrev PSL2F5 := G120 ⧸ Subgroup.center G120

private theorem card_psl2F5_eq_60 : Nat.card PSL2F5 = 60 := by
  have h1 : Nat.card G120 = 120 := by
    rw [Nat.card_eq_fintype_card, sl2_f5_card_120_and_fin120_equivalence.1]
  have h2 : Nat.card (Subgroup.center G120) = 2 := by
    rw [Nat.card_eq_fintype_card, sl2_f5_center_order_two_and_unique_involution.2.2.1]
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G120)
  rw [h1, h2] at hmul
  change Nat.card (G120 ⧸ Subgroup.center G120) = 60
  omega

private theorem psl2F5_isSimpleGroup : IsSimpleGroup PSL2F5 where
  exists_pair_ne := by
    refine ⟨(1 : PSL2F5), (sl2F5GenT : PSL2F5), ?_⟩
    intro heq
    have hsym := heq.symm
    rw [QuotientGroup.eq_one_iff] at hsym
    exact absurd ((sl2_f5_center_order_two_and_unique_involution.1 sl2F5GenT).mp hsym) (by decide)
  eq_bot_or_eq_top_of_normal M hM := by
    let π : G120 →* PSL2F5 := QuotientGroup.mk' (Subgroup.center G120)
    let N : Subgroup G120 := M.comap π
    have hN_norm : N.Normal :=
      ⟨fun n hn g => by
        change π (g * n * g⁻¹) ∈ M
        rw [map_mul, map_mul, map_inv]
        exact hM.conj_mem (π n) hn (π g)⟩
    have hcent_le : Subgroup.center G120 ≤ N := by
      intro z hz
      change π z ∈ M
      have hπz : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
      rw [hπz]
      exact M.one_mem
    rcases @sl2F5_normal_trichotomy N hN_norm with hbot | hcent | htop
    · exfalso
      have hm1 : (-1 : G120) ∈ N := hcent_le
        ((sl2_f5_center_order_two_and_unique_involution.1 (-1)).mpr (Or.inr rfl))
      rw [hbot, Subgroup.mem_bot] at hm1
      exact absurd hm1 (by decide)
    · left
      rw [Subgroup.eq_bot_iff_forall]
      intro q hq
      induction q using QuotientGroup.induction_on with
      | H g =>
        have hgN : g ∈ N := hq
        rw [hcent] at hgN
        exact (QuotientGroup.eq_one_iff g).mpr hgN
    · right
      rw [eq_top_iff]
      intro q _
      induction q using QuotientGroup.induction_on with
      | H g =>
        have hgN : g ∈ N := by rw [htop]; exact Subgroup.mem_top g
        exact hgN

/-- **Theorem 5 (`sl2_f5_central_quotient_simple_order_sixty`)**:
The central quotient `PSL2F5 = G120 ⧸ Subgroup.center G120` has exact order `60` and is a
finite simple group (`IsSimpleGroup PSL2F5`). -/
theorem sl2_f5_central_quotient_simple_order_sixty :
    Nat.card PSL2F5 = 60 ∧
    IsSimpleGroup PSL2F5 :=
  ⟨card_psl2F5_eq_60, psl2F5_isSimpleGroup⟩

end SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
