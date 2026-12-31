module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters.SL2F5Order120UniqueCentralInvolutionAndQuaternionSubgroup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Paper3A.CompLists
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-
This module also holds the two companion modules on conjugacy classes and on the character table
(separate files in the Zenodo snapshot). Lean numbers auxiliary definitions per module, and one
module lets the registry comparison match every definition by name.
-/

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

/-!
# Complete `9 × 9` Irreducible Character Table of `SL_2(𝔽_5)` over `ZPhi = ℤ[φ]`, Orthogonality, and Spinor Symmetric Power Decompositions

This module constructs the golden quadratic integer ring `ZPhi = ℤ[φ]` (`φ^2 = φ + 1`) and proves
the complete `9 × 9` irreducible character laws of `G120 = Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`:

1. `zphi_golden_ring_galois_involution_and_norm`:
   `CommRing` structure on `ZPhi`, involutive Galois ring automorphism `conjPhi` (`⟨a, b⟩ ↦ ⟨a + b, -b⟩`),
   `phiVal ^ 2 = phiVal + 1`, `phiVal + conjPhi phiVal = 1`, `phiVal * conjPhi phiVal = -1`, and
   multiplicative norm `normPhi z = z.re ^ 2 + z.re * z.im - z.im ^ 2`.
2. `sl2_f5_nine_irreducible_characters_central_parity_and_degree_squares_120`:
   The `9` irreducible characters `charSL2F5 : Fin 9 → G120 → ZPhi` of degrees
   `[1, 3, 3, 4, 5, 2, 2, 4, 6]` satisfy `1^2 + 3^2 + 3^2 + 4^2 + 5^2 = 60` (even projective sector
   with `χ(-g) = χ(g)`), `2^2 + 2^2 + 4^2 + 6^2 = 60` (odd faithful spinor sector with
   `χ(-g) = -χ(g)`), total degree-square sum `120`, conjugation invariance, and `χ(g⁻¹) = χ(g)`.
3. `sl2_f5_character_table_complete_row_orthogonality`:
   Complete `120`-element first orthogonality relation for all `i, j : Fin 9`:
   `∑ g : G120, charSL2F5 i g * charSL2F5 j g⁻¹ = if i = j then 120 else 0`.
4. `sl2_f5_character_table_complete_column_orthogonality`:
   Centralizer subgroup orders `[120, 120, 4, 6, 6, 10, 10, 10, 10]` and complete column
   orthogonality `∑ i : Fin 9, charSL2F5 i g * charSL2F5 i h⁻¹` across all `g, h : G120`.
5. `sl2_f5_spinor_symmetric_powers_and_tensor_product_decompositions`:
   Clebsch-Gordan symmetric powers `Sym^0 .. Sym^5` of the faithful `2`-dimensional spinor
   character `χ_{2+} = charSL2F5 5` realizing degrees `1, 2, 3, 4, 5, 6` (`χ_1, χ_{2+}, χ_{3+},
   χ_{4s}, χ_5, χ_6`), Adams identity `2 * Sym^2(χ_{2+})(g) = χ_{2+}(g)^2 + χ_{2+}(g^2)`, and
   spinor product `χ_{2+} * χ_{2-} = χ_4`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

namespace SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-! ## Section 1: Golden Quadratic Integer Ring `ZPhi = ℤ[φ]` (`φ^2 = φ + 1`) -/

/-- Golden quadratic integer ring `ℤ[φ]` with `φ^2 = φ + 1`. -/
structure ZPhi where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace ZPhi

@[ext] theorem ext {x y : ZPhi} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; cases hre; cases him; rfl

instance : Zero ZPhi := ⟨⟨0, 0⟩⟩
instance : One ZPhi := ⟨⟨1, 0⟩⟩
instance : Add ZPhi := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg ZPhi := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub ZPhi := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul ZPhi :=
  ⟨fun u v => ⟨u.re * v.re + u.im * v.im, u.re * v.im + u.im * v.re + u.im * v.im⟩⟩
instance : NatCast ZPhi := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
instance : IntCast ZPhi := ⟨fun k => ⟨k, 0⟩⟩
instance : SMul ℕ ZPhi := ⟨fun n z => ⟨(n : ℤ) * z.re, (n : ℤ) * z.im⟩⟩
instance : SMul ℤ ZPhi := ⟨fun k z => ⟨k * z.re, k * z.im⟩⟩

@[simp] private theorem zero_re : (0 : ZPhi).re = 0 := rfl
@[simp] private theorem zero_im : (0 : ZPhi).im = 0 := rfl
@[simp] private theorem one_re : (1 : ZPhi).re = 1 := rfl
@[simp] private theorem one_im : (1 : ZPhi).im = 0 := rfl
@[simp] private theorem add_re (u v : ZPhi) : (u + v).re = u.re + v.re := rfl
@[simp] private theorem add_im (u v : ZPhi) : (u + v).im = u.im + v.im := rfl
@[simp] private theorem neg_re (u : ZPhi) : (-u).re = -u.re := rfl
@[simp] private theorem neg_im (u : ZPhi) : (-u).im = -u.im := rfl
@[simp] private theorem sub_re (u v : ZPhi) : (u - v).re = u.re - v.re := rfl
@[simp] private theorem sub_im (u v : ZPhi) : (u - v).im = u.im - v.im := rfl
@[simp] private theorem mul_re (u v : ZPhi) :
    (u * v).re = u.re * v.re + u.im * v.im := rfl
@[simp] private theorem mul_im (u v : ZPhi) :
    (u * v).im = u.re * v.im + u.im * v.re + u.im * v.im := rfl
@[simp] private theorem natCast_re (n : ℕ) : (n : ZPhi).re = (n : ℤ) := rfl
@[simp] private theorem natCast_im (n : ℕ) : (n : ZPhi).im = 0 := rfl
@[simp] private theorem intCast_re (k : ℤ) : (k : ZPhi).re = k := rfl
@[simp] private theorem intCast_im (k : ℤ) : (k : ZPhi).im = 0 := rfl
@[simp] private theorem nsmul_re (n : ℕ) (z : ZPhi) : (n • z).re = (n : ℤ) * z.re := rfl
@[simp] private theorem nsmul_im (n : ℕ) (z : ZPhi) : (n • z).im = (n : ℤ) * z.im := rfl
@[simp] private theorem zsmul_re (k : ℤ) (z : ZPhi) : (k • z).re = k * z.re := rfl
@[simp] private theorem zsmul_im (k : ℤ) (z : ZPhi) : (k • z).im = k * z.im := rfl

instance instCommRing : CommRing ZPhi where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n z := n • z
  nsmul_zero z := by ext <;> simp
  nsmul_succ n z := by ext <;> simp <;> ring
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul k z := k • z
  zsmul_zero' z := by ext <;> simp
  zsmul_succ' n z := by ext <;> simp <;> ring
  zsmul_neg' n z := by ext <;> simp [Int.negSucc_eq] <;> ring
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast n := (n : ZPhi)
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast k := (k : ZPhi)
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]
  mul_comm a b := by ext <;> simp <;> ring

end ZPhi

/-- Golden generator `φ` (`(1 + √5)/2`) in `ZPhi`. -/
def phiVal : ZPhi := ⟨0, 1⟩

/-- Galois conjugate `φ' = 1 - φ` (`(1 - √5)/2`) in `ZPhi`. -/
def phiConjVal : ZPhi := ⟨1, -1⟩

/-- Galois involution `a + b φ ↦ (a + b) - b φ` (`φ ↦ 1 - φ`) on `ZPhi`. -/
def conjPhi (z : ZPhi) : ZPhi := ⟨z.re + z.im, -z.im⟩

/-- Algebraic norm `N(a + b φ) = a^2 + a b - b^2` on `ZPhi`. -/
def normPhi (z : ZPhi) : ℤ := z.re ^ 2 + z.re * z.im - z.im ^ 2

theorem conjPhi_involutive (z : ZPhi) : conjPhi (conjPhi z) = z := by
  ext <;> simp [conjPhi]

/-- Galois conjugation packaged as a ring automorphism `ZPhi ≃+* ZPhi`. -/
def conjPhiRingEquiv : ZPhi ≃+* ZPhi where
  toFun := conjPhi
  invFun := conjPhi
  left_inv := conjPhi_involutive
  right_inv := conjPhi_involutive
  map_mul' u v := by ext <;> simp [conjPhi] <;> ring
  map_add' u v := by ext <;> simp [conjPhi] <;> ring

private theorem mul_conjPhi_eq_normPhi (z : ZPhi) :
    z * conjPhi z = (normPhi z : ZPhi) := by
  change z * conjPhi z = ⟨normPhi z, 0⟩
  ext <;> dsimp [conjPhi, normPhi] <;> ring

private theorem normPhi_mul (u v : ZPhi) :
    normPhi (u * v) = normPhi u * normPhi v := by
  simp [normPhi]
  ring

/-- **Theorem 1 (`zphi_golden_ring_galois_involution_and_norm`)**:
`ZPhi` is a commutative ring generated by `phiVal` (`phiVal ^ 2 = phiVal + 1`), `conjPhi` is an
involutive ring automorphism with `conjPhi phiVal = phiConjVal`, `phiVal + phiConjVal = 1`, and
`phiVal * phiConjVal = -1`, and `normPhi` satisfies `z * conjPhi z = normPhi z`,
`normPhi phiVal = -1`, and `normPhi (u * v) = normPhi u * normPhi v`. -/
theorem zphi_golden_ring_galois_involution_and_norm :
    phiVal ^ 2 = phiVal + 1 ∧
    conjPhi phiVal = phiConjVal ∧
    (∀ z : ZPhi, conjPhi (conjPhi z) = z) ∧
    (∀ u v : ZPhi, conjPhi (u + v) = conjPhi u + conjPhi v ∧
      conjPhi (u * v) = conjPhi u * conjPhi v) ∧
    phiVal + phiConjVal = 1 ∧
    phiVal * phiConjVal = -1 ∧
    normPhi phiVal = -1 ∧
    (∀ z : ZPhi, z * conjPhi z = (normPhi z : ZPhi)) ∧
    (∀ u v : ZPhi, normPhi (u * v) = normPhi u * normPhi v) := by
  refine ⟨by decide, by decide, conjPhi_involutive,
    fun u v => ⟨conjPhiRingEquiv.map_add u v, conjPhiRingEquiv.map_mul u v⟩,
    by decide, by decide, by decide, mul_conjPhi_eq_normPhi, normPhi_mul⟩

/-! ## Section 2: Complete `9 × 9` Irreducible Character Table and Central Parity Dichotomy -/

/-- `9 × 9` irreducible character table of `SL_2(𝔽_5)` over `ZPhi`:
- Rows `0..4` (even projective `A_5` sector, `χ(-g) = χ(g)`): degrees `1, 3, 3, 4, 5`
- Rows `5..8` (odd faithful spinor sector, `χ(-g) = -χ(g)`): degrees `2, 2, 4, 6`
- Columns `0..8`: classes `1A, 2A(-I), 4A, 6A, 3A, 5A, 5B, 10A, 10B`. -/
def charTableSL2F5 : Fin 9 → Fin 9 → ZPhi
  | ⟨0, _⟩ => ![1, 1, 1, 1, 1, 1, 1, 1, 1]
  | ⟨1, _⟩ => ![3, 3, -1, 0, 0, phiVal, phiConjVal, phiVal, phiConjVal]
  | ⟨2, _⟩ => ![3, 3, -1, 0, 0, phiConjVal, phiVal, phiConjVal, phiVal]
  | ⟨3, _⟩ => ![4, 4, 0, 1, 1, -1, -1, -1, -1]
  | ⟨4, _⟩ => ![5, 5, 1, -1, -1, 0, 0, 0, 0]
  | ⟨5, _⟩ => ![2, -2, 0, 1, -1, -phiVal, -phiConjVal, phiVal, phiConjVal]
  | ⟨6, _⟩ => ![2, -2, 0, 1, -1, -phiConjVal, -phiVal, phiConjVal, phiVal]
  | ⟨7, _⟩ => ![4, -4, 0, -1, 1, -1, -1, 1, 1]
  | ⟨8, _⟩ => ![6, -6, 0, 0, 0, 1, 1, -1, -1]

/-- Irreducible character `i : Fin 9` evaluated at `g : G120`. -/
def charSL2F5 (i : Fin 9) (g : G120) : ZPhi :=
  charTableSL2F5 i (sl2F5ClassIdx g)

private theorem charSL2F5_conj (i : Fin 9) (h g : G120) :
    charSL2F5 i (h * g * h⁻¹) = charSL2F5 i g := by
  unfold charSL2F5
  have hconj : IsConj g (h * g * h⁻¹) := isConj_iff.mpr ⟨h, rfl⟩
  rw [(sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.1 g (h * g * h⁻¹)).mp hconj]

private theorem charSL2F5_inv (i : Fin 9) (g : G120) :
    charSL2F5 i g⁻¹ = charSL2F5 i g := by
  unfold charSL2F5
  rw [sl2_f5_real_classes_and_central_negation_involution.1 g]

private theorem charTableSL2F5_neg_parity :
    ∀ (i c : Fin 9),
      charTableSL2F5 i (sl2F5NegClassSwap c) =
        if i.val < 5 then charTableSL2F5 i c else - charTableSL2F5 i c := by
  decide

private theorem charSL2F5_neg_parity (i : Fin 9) (g : G120) :
    charSL2F5 i (-g) = if i.val < 5 then charSL2F5 i g else - charSL2F5 i g := by
  unfold charSL2F5
  rw [sl2_f5_real_classes_and_central_negation_involution.2.2.2 g]
  exact charTableSL2F5_neg_parity i (sl2F5ClassIdx g)

/-- **Theorem 2 (`sl2_f5_nine_irreducible_characters_central_parity_and_degree_squares_120`)**:
`charSL2F5 0..8` have degrees `[1, 3, 3, 4, 5, 2, 2, 4, 6]` with even sector degree-square sum
`1^2 + 3^2 + 3^2 + 4^2 + 5^2 = 60`, odd spinor sector degree-square sum
`2^2 + 2^2 + 4^2 + 6^2 = 60`, total `∑ i, (charSL2F5 i 1)^2 = 120`, conjugation invariance,
inverse symmetry `charSL2F5 i g⁻¹ = charSL2F5 i g`, and central `-1` parity dichotomy
`charSL2F5 i (-g) = if i.val < 5 then charSL2F5 i g else - charSL2F5 i g`. -/
theorem sl2_f5_nine_irreducible_characters_central_parity_and_degree_squares_120 :
    (![charSL2F5 0 1, charSL2F5 1 1, charSL2F5 2 1, charSL2F5 3 1, charSL2F5 4 1,
        charSL2F5 5 1, charSL2F5 6 1, charSL2F5 7 1, charSL2F5 8 1] =
      ![(1 : ZPhi), 3, 3, 4, 5, 2, 2, 4, 6]) ∧
    1 ^ 2 + 3 ^ 2 + 3 ^ 2 + 4 ^ 2 + 5 ^ 2 = 60 ∧
    2 ^ 2 + 2 ^ 2 + 4 ^ 2 + 6 ^ 2 = 60 ∧
    (∑ i : Fin 9, (charSL2F5 i 1) ^ 2) = (120 : ZPhi) ∧
    (∀ (i : Fin 9) (h g : G120), charSL2F5 i (h * g * h⁻¹) = charSL2F5 i g) ∧
    (∀ (i : Fin 9) (g : G120), charSL2F5 i g⁻¹ = charSL2F5 i g) ∧
    (∀ (i : Fin 9) (g : G120),
      charSL2F5 i (-g) = if i.val < 5 then charSL2F5 i g else - charSL2F5 i g) := by
  exact ⟨by decide, by decide, by decide, by decide,
    charSL2F5_conj, charSL2F5_inv, charSL2F5_neg_parity⟩

/-! ## Section 3: Complete `120`-Element Row Orthogonality -/

private theorem sum_sl2F5_by_class (F : Fin 9 → ZPhi) :
    (∑ g : G120, F (sl2F5ClassIdx g)) =
      ∑ c : Fin 9, (sl2F5ClassSize c : ZPhi) * F c := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset G120))
    (t := (Finset.univ : Finset (Fin 9)))
    (g := sl2F5ClassIdx)
    (f := fun g => F (sl2F5ClassIdx g))
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro c _
  have hconst :
      (∑ g ∈ Finset.univ.filter (fun g : G120 => sl2F5ClassIdx g = c), F (sl2F5ClassIdx g)) =
        ∑ _g ∈ sl2F5ClassFinset c, F c := by
    unfold sl2F5ClassFinset
    apply Finset.sum_congr rfl
    intro g hg
    rw [(Finset.mem_filter.mp hg).2]
  rw [hconst, Finset.sum_const,
    sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.2.2.1 c, nsmul_eq_mul]

private theorem row_weighted_orthogonality_sl2F5 :
    ∀ i j : Fin 9,
      (∑ c : Fin 9, (sl2F5ClassSize c : ZPhi) * (charTableSL2F5 i c * charTableSL2F5 j c)) =
        if i = j then (120 : ZPhi) else 0 := by
  decide

/-- **Theorem 3 (`sl2_f5_character_table_complete_row_orthogonality`)**:
Complete first orthogonality relation summed over all `120` elements of `G120 = SL_2(𝔽_5)`:
for all `i, j : Fin 9`,
`∑ g : G120, charSL2F5 i g * charSL2F5 j g⁻¹ = if i = j then 120 else 0`. -/
theorem sl2_f5_character_table_complete_row_orthogonality (i j : Fin 9) :
    (∑ g : G120, charSL2F5 i g * charSL2F5 j g⁻¹) =
      if i = j then (120 : ZPhi) else 0 := by
  have hinv_eq :
      (∑ g : G120, charSL2F5 i g * charSL2F5 j g⁻¹) =
        ∑ g : G120, charTableSL2F5 i (sl2F5ClassIdx g) * charTableSL2F5 j (sl2F5ClassIdx g) := by
    apply Finset.sum_congr rfl
    intro g _
    rw [charSL2F5_inv j g]
    rfl
  rw [hinv_eq, sum_sl2F5_by_class (fun c => charTableSL2F5 i c * charTableSL2F5 j c)]
  exact row_weighted_orthogonality_sl2F5 i j

/-! ## Section 4: Centralizer Subgroup Orders and Complete Column Orthogonality -/

/-- Centralizer subgroup `C_{G120}(g) = { u : G120 | u * g = g * u }`. -/
def sl2F5Centralizer (g : G120) : Subgroup G120 where
  carrier := { u | u * g = g * u }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b) * g = g * (a * b)
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    change a⁻¹ * g = g * a⁻¹
    calc
      a⁻¹ * g = a⁻¹ * (g * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * g) * a⁻¹ := by rw [ha]
      _ = g * a⁻¹ := by group

instance instDecidablePredMemSL2F5Centralizer (g : G120) :
    DecidablePred (· ∈ sl2F5Centralizer g) :=
  fun u => inferInstanceAs (Decidable (u * g = g * u))

/-- Centralizer orders `[120, 120, 4, 6, 6, 10, 10, 10, 10]` across the `9` classes of `G120`. -/
def sl2F5CentralizerOrder : Fin 9 → ℕ
  | ⟨0, _⟩ => 120
  | ⟨1, _⟩ => 120
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 6
  | ⟨5, _⟩ => 10
  | ⟨6, _⟩ => 10
  | ⟨7, _⟩ => 10
  | ⟨8, _⟩ => 10

private theorem card_centralizer_rep_sl2F5 (c : Fin 9) :
    Fintype.card (sl2F5Centralizer (sl2F5ClassRep c)) = sl2F5CentralizerOrder c := by
  have heq : { k : Fin 120 //
      sl2F5EquivFin120 k * sl2F5ClassRep c = sl2F5ClassRep c * sl2F5EquivFin120 k } ≃
      sl2F5Centralizer (sl2F5ClassRep c) :=
    sl2F5EquivFin120.subtypeEquiv (fun _ => Iff.rfl)
  rw [← Fintype.card_congr heq, Fintype.card_subtype]
  fin_cases c <;> decide

private def centralizerConjEquivSL2F5 (r g w : G120) (hw : w * r * w⁻¹ = g) :
    sl2F5Centralizer r ≃ sl2F5Centralizer g where
  toFun u :=
    ⟨w * u.1 * w⁻¹, by
      change (w * u.1 * w⁻¹) * g = g * (w * u.1 * w⁻¹)
      have hu : u.1 * r = r * u.1 := u.2
      calc
        (w * u.1 * w⁻¹) * g = w * (u.1 * r) * w⁻¹ := by rw [← hw]; group
        _ = w * (r * u.1) * w⁻¹ := by rw [hu]
        _ = g * (w * u.1 * w⁻¹) := by rw [← hw]; group⟩
  invFun v :=
    ⟨w⁻¹ * v.1 * w, by
      change (w⁻¹ * v.1 * w) * r = r * (w⁻¹ * v.1 * w)
      have hv : v.1 * g = g * v.1 := v.2
      have hwr : r = w⁻¹ * g * w := by rw [← hw]; group
      calc
        (w⁻¹ * v.1 * w) * r = w⁻¹ * (v.1 * g) * w := by rw [hwr]; group
        _ = w⁻¹ * (g * v.1) * w := by rw [hv]
        _ = r * (w⁻¹ * v.1 * w) := by rw [hwr]; group⟩
  left_inv u := by apply Subtype.ext; group
  right_inv v := by apply Subtype.ext; group

private theorem card_sl2F5Centralizer (g : G120) :
    Fintype.card (sl2F5Centralizer g) = sl2F5CentralizerOrder (sl2F5ClassIdx g) := by
  let c := sl2F5ClassIdx g
  let r := sl2F5ClassRep c
  have hconj : IsConj r g :=
    (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.1 r g).mpr
      (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.1 c)
  obtain ⟨w, hw⟩ := isConj_iff.mp hconj
  rw [← Fintype.card_congr (centralizerConjEquivSL2F5 r g w hw)]
  exact card_centralizer_rep_sl2F5 c

private theorem column_orthogonality_sl2F5_table :
    ∀ c₁ c₂ : Fin 9,
      (∑ i : Fin 9, charTableSL2F5 i c₁ * charTableSL2F5 i c₂) =
        if c₁ = c₂ then (sl2F5CentralizerOrder c₁ : ZPhi) else 0 := by
  decide

/-- **Theorem 4 (`sl2_f5_character_table_complete_column_orthogonality`)**:
Every centralizer `sl2F5Centralizer g` has exact order `sl2F5CentralizerOrder (sl2F5ClassIdx g)`
(`[120, 120, 4, 6, 6, 10, 10, 10, 10]` with `sl2F5ClassSize c * sl2F5CentralizerOrder c = 120`),
and for all `g, h : G120`, the column orthogonality sum equals `(Fintype.card (sl2F5Centralizer g) : ZPhi)`
when `sl2F5ClassIdx g = sl2F5ClassIdx h` and `0` otherwise. -/
theorem sl2_f5_character_table_complete_column_orthogonality :
    (∀ c : Fin 9, sl2F5ClassSize c * sl2F5CentralizerOrder c = 120) ∧
    (∀ g : G120, Fintype.card (sl2F5Centralizer g) = sl2F5CentralizerOrder (sl2F5ClassIdx g)) ∧
    (∀ g h : G120,
      (∑ i : Fin 9, charSL2F5 i g * charSL2F5 i h⁻¹) =
        if sl2F5ClassIdx g = sl2F5ClassIdx h then
          (Fintype.card (sl2F5Centralizer g) : ZPhi)
        else 0) := by
  refine ⟨by decide, card_sl2F5Centralizer, ?_⟩
  intro g h
  have hsum :
      (∑ i : Fin 9, charSL2F5 i g * charSL2F5 i h⁻¹) =
        ∑ i : Fin 9, charTableSL2F5 i (sl2F5ClassIdx g) * charTableSL2F5 i (sl2F5ClassIdx h) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [charSL2F5_inv i h]
    rfl
  rw [hsum, card_sl2F5Centralizer g]
  exact column_orthogonality_sl2F5_table (sl2F5ClassIdx g) (sl2F5ClassIdx h)

/-! ## Section 5: Clebsch-Gordan Symmetric Powers `Sym^0 .. Sym^5` of `χ_{2+}` and Spinor Tensor Product -/

/-- Clebsch-Gordan / Chebyshev symmetric power characters `Sym^k(χ_{2+})` of the faithful
`2`-dimensional spinor character `χ_{2+} = charSL2F5 5` (`⋀^2(χ_{2+}) = 1` on `SL_2`). -/
def symPowSpinor : ℕ → G120 → ZPhi
  | 0, _ => 1
  | 1, g => charSL2F5 5 g
  | k + 2, g => charSL2F5 5 g * symPowSpinor (k + 1) g - symPowSpinor k g

private theorem symPowSpinor_conj (k : ℕ) (w r : G120) :
    symPowSpinor k (w * r * w⁻¹) = symPowSpinor k r := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => exact charSL2F5_conj 5 w r
    | m + 2 =>
      simp only [symPowSpinor]
      rw [charSL2F5_conj 5 w r, ih (m + 1) (by omega), ih m (by omega)]

private theorem spinor_sq_adams_conj (w r : G120) :
    charSL2F5 5 ((w * r * w⁻¹) ^ 2) = charSL2F5 5 (r ^ 2) := by
  have hsq : (w * r * w⁻¹) ^ 2 = w * r ^ 2 * w⁻¹ := by simp only [sq]; group
  rw [hsq, charSL2F5_conj 5 w (r ^ 2)]

private theorem spinor_clebsch_gordan_reps :
    ∀ c : Fin 9,
      let r := sl2F5ClassRep c
      symPowSpinor 0 r = charSL2F5 0 r ∧
      symPowSpinor 1 r = charSL2F5 5 r ∧
      symPowSpinor 2 r = charSL2F5 1 r ∧
      symPowSpinor 3 r = charSL2F5 7 r ∧
      symPowSpinor 4 r = charSL2F5 4 r ∧
      symPowSpinor 5 r = charSL2F5 8 r ∧
      2 * symPowSpinor 2 r = charSL2F5 5 r ^ 2 + charSL2F5 5 (r ^ 2) ∧
      charSL2F5 5 r * charSL2F5 6 r = charSL2F5 3 r ∧
      charSL2F5 6 r = conjPhi (charSL2F5 5 r) := by
  decide

/-- **Theorem 5 (`sl2_f5_spinor_symmetric_powers_and_tensor_product_decompositions`)**:
For every `g : G120`, the symmetric powers `symPowSpinor 0..5` of the faithful `2`-dimensional
spinor character `χ_{2+} = charSL2F5 5` equal the irreducible characters of degrees
`1, 2, 3, 4, 5, 6` (`χ_1, χ_{2+}, χ_{3+}, χ_{4s}, χ_5, χ_6`), satisfy the Adams second-power
identity `2 * Sym^2(χ_{2+})(g) = χ_{2+}(g)^2 + χ_{2+}(g^2)`, and satisfy the Galois-conjugate
spinor tensor factorization `χ_{2+} * χ_{2-} = χ_4` (`charSL2F5 6 g = conjPhi (charSL2F5 5 g)`). -/
theorem sl2_f5_spinor_symmetric_powers_and_tensor_product_decompositions (g : G120) :
    symPowSpinor 0 g = charSL2F5 0 g ∧
    symPowSpinor 1 g = charSL2F5 5 g ∧
    symPowSpinor 2 g = charSL2F5 1 g ∧
    symPowSpinor 3 g = charSL2F5 7 g ∧
    symPowSpinor 4 g = charSL2F5 4 g ∧
    symPowSpinor 5 g = charSL2F5 8 g ∧
    2 * symPowSpinor 2 g = charSL2F5 5 g ^ 2 + charSL2F5 5 (g ^ 2) ∧
    charSL2F5 5 g * charSL2F5 6 g = charSL2F5 3 g ∧
    charSL2F5 6 g = conjPhi (charSL2F5 5 g) := by
  let c := sl2F5ClassIdx g
  let r := sl2F5ClassRep c
  have hconj : IsConj r g :=
    (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.1 r g).mpr
      (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.1 c)
  obtain ⟨w, hw⟩ := isConj_iff.mp hconj
  have hrep := spinor_clebsch_gordan_reps c
  dsimp only at hrep
  rw [← hw,
    symPowSpinor_conj 0 w r, symPowSpinor_conj 1 w r, symPowSpinor_conj 2 w r,
    symPowSpinor_conj 3 w r, symPowSpinor_conj 4 w r, symPowSpinor_conj 5 w r,
    spinor_sq_adams_conj w r,
    charSL2F5_conj 0 w r, charSL2F5_conj 1 w r, charSL2F5_conj 3 w r,
    charSL2F5_conj 4 w r, charSL2F5_conj 5 w r, charSL2F5_conj 6 w r,
    charSL2F5_conj 7 w r, charSL2F5_conj 8 w r]
  exact hrep

end SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-!
# Characters of `SL₂(𝔽₅)` as complex class functions, genuineness, and computed `λ`/`σ` tables

* `zphiToC : ZPhi →+* ℂ` (`φ ↦ (1 + √5)/2`), injective.
* `chi i g` : the nine table characters of the imported package, as complex class functions on
  the actual group `G120 = SL₂(ZMod 5)`.
* `IsGenuine f` : `f` is a `ℕ`-combination of the nine `chi i`.
* `extPow j f g = lamSeq (i ↦ f (g ^ i)) j`, `symPow j f g = symSeq (i ↦ f (g ^ i)) j`:
  `Λ^j`, `Sym^j` from the Adams operations `ψ^i f (g) = f (g ^ i)` by Newton's identities.
* `genuine_iff` : for class functions with `ZPhi` values, genuineness is decided by the nine
  multiplicities `∑_c |C_c| F(c) χ_l(c) ∈ 120 ℕ`.
* Computed `λ` tables (exact division, verified recursion) and `σ` tables (order-`D` recurrence),
  with soundness theorems connecting them to `extPow`, `symPow`.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
open Finset

/-! ## `ZPhi` basics and the embedding into `ℂ` -/

theorem zre_add (u v : ZPhi) : (u + v).re = u.re + v.re := rfl
theorem zim_add (u v : ZPhi) : (u + v).im = u.im + v.im := rfl
theorem zre_mul (u v : ZPhi) : (u * v).re = u.re * v.re + u.im * v.im := rfl
theorem zim_mul (u v : ZPhi) : (u * v).im = u.re * v.im + u.im * v.re + u.im * v.im := rfl
theorem zre_one : (1 : ZPhi).re = 1 := rfl
theorem zim_one : (1 : ZPhi).im = 0 := rfl
theorem zre_zero : (0 : ZPhi).re = 0 := rfl
theorem zim_zero : (0 : ZPhi).im = 0 := rfl
theorem zre_neg (u : ZPhi) : (-u).re = -u.re := rfl
theorem zim_neg (u : ZPhi) : (-u).im = -u.im := rfl
theorem zre_sub (u v : ZPhi) : (u - v).re = u.re - v.re := rfl
theorem zim_sub (u v : ZPhi) : (u - v).im = u.im - v.im := rfl

theorem zre_120 : (120 : ZPhi).re = 120 := rfl
theorem zim_120 : (120 : ZPhi).im = 0 := rfl
theorem zre_intCast (k : ℤ) : (k : ZPhi).re = k := rfl
theorem zim_intCast (k : ℤ) : (k : ZPhi).im = 0 := rfl

theorem zre_natCast (n : ℕ) : (n : ZPhi).re = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, zre_add, ih, zre_one]; push_cast; ring

theorem zim_natCast (n : ℕ) : (n : ZPhi).im = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, zim_add, ih, zim_one]; ring

theorem zre_zsmul (k : ℤ) (u : ZPhi) : (k • u).re = k * u.re := by
  rw [zsmul_eq_mul, zre_mul, zre_intCast, zim_intCast]; ring

theorem zim_zsmul (k : ℤ) (u : ZPhi) : (k • u).im = k * u.im := by
  rw [zsmul_eq_mul, zim_mul, zre_intCast, zim_intCast]; ring

/-- The golden ratio `(1 + √5) / 2` as a complex number. -/
noncomputable def phiC : ℂ := (Real.goldenRatio : ℂ)

theorem phiC_sq : phiC ^ 2 = phiC + 1 := by
  unfold phiC
  exact_mod_cast Real.goldenRatio_sq

/-- The ring embedding `ℤ[φ] → ℂ`, `a + b φ ↦ a + b (1 + √5)/2`. -/
noncomputable def zphiToC : ZPhi →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * phiC
  map_one' := by
    show ((1 : ZPhi).re : ℂ) + ((1 : ZPhi).im : ℂ) * phiC = 1
    rw [zre_one, zim_one]
    simp
  map_mul' u v := by
    simp only [zre_mul, zim_mul]
    push_cast
    linear_combination (-(↑u.im * ↑v.im) : ℂ) * phiC_sq
  map_zero' := by
    show ((0 : ZPhi).re : ℂ) + ((0 : ZPhi).im : ℂ) * phiC = 0
    rw [zre_zero, zim_zero]
    simp
  map_add' u v := by
    simp only [zre_add, zim_add]
    push_cast
    ring

theorem zphiToC_apply (z : ZPhi) : zphiToC z = (z.re : ℂ) + (z.im : ℂ) * phiC := rfl

theorem zphiToC_eq_zero (z : ZPhi) (h : zphiToC z = 0) : z = 0 := by
  rw [zphiToC_apply] at h
  have hre : ((z.re : ℝ) + (z.im : ℝ) * Real.goldenRatio : ℝ) = 0 := by
    have := congrArg Complex.re h
    simpa [phiC] using this
  by_cases him : z.im = 0
  · rw [him] at hre
    simp at hre
    ext
    · exact hre
    · exact him
  · exfalso
    have hirr := (irrational_iff_ne_rational Real.goldenRatio).1 Real.goldenRatio_irrational
      (-z.re) z.im him
    apply hirr
    have him' : (z.im : ℝ) ≠ 0 := by exact_mod_cast him
    rw [eq_div_iff him']
    push_cast
    linarith

theorem zphiToC_injective : Function.Injective zphiToC := by
  intro u v h
  have := zphiToC_eq_zero (u - v) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

/-! ## Power maps on classes -/

/-- `powShort c` lists the classes of `r_c ^ m` for `0 ≤ m < ord(c)`. -/
def powShort : Fin 9 → List (Fin 9) :=
  ![[0], [0, 1], [0, 2, 1, 2], [0, 3, 4, 1, 4, 3], [0, 4, 4], [0, 5, 6, 6, 5], [0, 6, 5, 5, 6],
    [0, 7, 6, 8, 5, 1, 5, 8, 6, 7], [0, 8, 5, 7, 6, 1, 6, 7, 5, 8]]

/-- Class of `g ^ n` in terms of the class of `g`. -/
def powClass (n : ℕ) (c : Fin 9) : Fin 9 := (powShort c).getD (n % sl2F5ClassOrder c) 0

theorem powShort_rep :
    ∀ c : Fin 9, ∀ m, m < sl2F5ClassOrder c →
      sl2F5ClassIdx (sl2F5ClassRep c ^ m) = (powShort c).getD m 0 := by
  decide +kernel

theorem classIdx_pow (g : G120) (n : ℕ) : sl2F5ClassIdx (g ^ n) = powClass n (sl2F5ClassIdx g) := by
  set c := sl2F5ClassIdx g
  have hconj : IsConj (sl2F5ClassRep c) g :=
    (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.1 _ g).2
      (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.1 c)
  obtain ⟨w, hw⟩ := isConj_iff.mp hconj
  have hpow : g ^ n = w * (sl2F5ClassRep c ^ n) * w⁻¹ := by
    rw [← hw, conj_pow]
  have hord : orderOf (sl2F5ClassRep c) = sl2F5ClassOrder c := by
    have := sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.2.2.2.2 (sl2F5ClassRep c)
    rwa [sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.1 c] at this
  have hcls : sl2F5ClassIdx (w * (sl2F5ClassRep c ^ n) * w⁻¹) = sl2F5ClassIdx (sl2F5ClassRep c ^ n) := by
    symm
    apply (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.1 _ _).1
    exact isConj_iff.mpr ⟨w, rfl⟩
  rw [hpow, hcls, ← pow_mod_orderOf, hord, powClass]
  apply powShort_rep
  apply Nat.mod_lt
  rw [← hord]
  exact orderOf_pos _

theorem classOrder_dvd_60 : ∀ c : Fin 9, sl2F5ClassOrder c ∣ 60 := by decide +kernel

theorem powClass_add_60 (n : ℕ) (c : Fin 9) : powClass (n + 60) c = powClass n c := by
  obtain ⟨k, hk⟩ := classOrder_dvd_60 c
  unfold powClass
  rw [show n + 60 = n + sl2F5ClassOrder c * k by omega, Nat.add_mul_mod_self_left]

/-! ## Characters as class functions; genuineness -/

/-- The nine characters of the imported table as complex class functions on `G120`. -/
noncomputable def chi (i : Fin 9) (g : G120) : ℂ := zphiToC (charSL2F5 i g)

/-- Class function with `ZPhi` class values `F`. -/
noncomputable def classFn (F : Fin 9 → ZPhi) (g : G120) : ℂ := zphiToC (F (sl2F5ClassIdx g))

theorem chi_eq_classFn (i : Fin 9) : chi i = classFn (charTableSL2F5 i) := rfl

/-- Genuine: a `ℕ`-combination of the nine irreducible characters. -/
def IsGenuine (f : G120 → ℂ) : Prop := ∃ n : Fin 9 → ℕ, ∀ g, f g = ∑ i, (n i : ℂ) * chi i g

/-- `120 × multiplicity` of the `l`-th character in the class function with values `F`. -/
def multZ (F : Fin 9 → ZPhi) (l : Fin 9) : ZPhi :=
  ∑ c, ((sl2F5ClassSize c : ℕ) : ZPhi) * F c * charTableSL2F5 l c

/-- Nonnegative multiples of `120` in `ℤ ⊂ ℤ[φ]`. -/
def inS120 (z : ZPhi) : Prop := z.im = 0 ∧ 0 ≤ z.re ∧ (120 : ℤ) ∣ z.re

instance (z : ZPhi) : Decidable (inS120 z) := by unfold inS120; infer_instance

/-- `inS120` as an additive submonoid. -/
def S120 : AddSubmonoid ZPhi where
  carrier := {z | inS120 z}
  add_mem' := by
    intro a b ha hb
    change inS120 a at ha
    change inS120 b at hb
    change inS120 (a + b)
    unfold inS120 at *
    rw [zre_add, zim_add]
    refine ⟨by rw [ha.1, hb.1]; ring, by linarith [ha.2.1, hb.2.1], dvd_add ha.2.2 hb.2.2⟩
  zero_mem' := by
    change inS120 0
    exact ⟨rfl, le_refl _, dvd_zero _⟩

theorem mem_S120 (z : ZPhi) : z ∈ S120 ↔ inS120 z := Iff.rfl

theorem row_orth_tab :
    ∀ i j : Fin 9, ∑ c, ((sl2F5ClassSize c : ℕ) : ZPhi) * charTableSL2F5 i c * charTableSL2F5 j c =
      if i = j then 120 else 0 := by
  decide +kernel

theorem col_orth_tab :
    ∀ c c' : Fin 9, ∑ i, ((sl2F5ClassSize c : ℕ) : ZPhi) * charTableSL2F5 i c * charTableSL2F5 i c' =
      if c = c' then 120 else 0 := by
  decide +kernel

theorem zphi_cancel_120 (u v : ZPhi) (h : (120 : ZPhi) * u = 120 * v) : u = v := by
  have h1 := congrArg ZPhi.re h
  have h2 := congrArg ZPhi.im h
  have e120re : (120 : ZPhi).re = 120 := by rw [show (120 : ZPhi) = ((120 : ℕ) : ZPhi) by rfl, zre_natCast]; rfl
  have e120im : (120 : ZPhi).im = 0 := by rw [show (120 : ZPhi) = ((120 : ℕ) : ZPhi) by rfl, zim_natCast]
  simp only [zre_mul, zim_mul, e120re, e120im] at h1 h2
  ext <;> omega

theorem multZ_comb (n : Fin 9 → ℤ) (l : Fin 9) :
    multZ (fun c => ∑ i, (n i : ZPhi) * charTableSL2F5 i c) l = 120 * (n l : ZPhi) := by
  unfold multZ
  have : ∀ c, ((sl2F5ClassSize c : ℕ) : ZPhi) * (∑ i, (n i : ZPhi) * charTableSL2F5 i c) *
      charTableSL2F5 l c =
      ∑ i, (n i : ZPhi) * (((sl2F5ClassSize c : ℕ) : ZPhi) * charTableSL2F5 i c * charTableSL2F5 l c) := by
    intro c
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [← mul_sum, row_orth_tab]
  simp [mul_comm]

theorem classvec_eq_comb (F : Fin 9 → ZPhi) (n : Fin 9 → ℤ)
    (h : ∀ l, multZ F l = 120 * (n l : ZPhi)) :
    F = fun c => ∑ i, (n i : ZPhi) * charTableSL2F5 i c := by
  funext c
  apply zphi_cancel_120
  have key : (120 : ZPhi) * F c = ∑ l, multZ F l * charTableSL2F5 l c := by
    unfold multZ
    simp_rw [sum_mul]
    rw [Finset.sum_comm]
    have : ∀ c', ∑ l, ((sl2F5ClassSize c' : ℕ) : ZPhi) * F c' * charTableSL2F5 l c' * charTableSL2F5 l c =
        F c' * ∑ l, ((sl2F5ClassSize c' : ℕ) : ZPhi) * charTableSL2F5 l c' * charTableSL2F5 l c := by
      intro c'
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      ring
    simp_rw [this, col_orth_tab]
    simp [mul_comm]
  rw [key, mul_sum]
  apply sum_congr rfl
  intro l _
  rw [h l]
  ring

/-- Genuineness of a `ZPhi`-valued class function is decided by its nine multiplicities. -/
theorem genuine_iff (F : Fin 9 → ZPhi) : IsGenuine (classFn F) ↔ ∀ l, inS120 (multZ F l) := by
  constructor
  · rintro ⟨n, hn⟩ l
    have hF : F = fun c => ∑ i, ((n i : ℤ) : ZPhi) * charTableSL2F5 i c := by
      funext c
      apply zphiToC_injective
      have := hn (sl2F5ClassRep c)
      rw [classFn, sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.1 c] at this
      rw [this, map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_mul, chi, charSL2F5, sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.1 c]
      simp
    rw [hF, multZ_comb]
    refine ⟨?_, ?_, ?_⟩
    · rw [zim_mul, zre_intCast, zim_intCast, zre_120, zim_120]
      ring
    · rw [zre_mul, zre_intCast, zim_intCast, zim_120, mul_zero, add_zero, zre_120]
      positivity
    · rw [zre_mul, zre_intCast, zim_intCast, zim_120, mul_zero, add_zero, zre_120]
      exact dvd_mul_right _ _
  · intro h
    choose k hk using fun l => (h l).2.2
    have hpos : ∀ l, 0 ≤ k l := by
      intro l
      have := (h l).2.1
      rw [hk l] at this
      omega
    have hm : ∀ l, multZ F l = 120 * ((k l : ℤ) : ZPhi) := by
      intro l
      ext
      · rw [zre_mul, zre_intCast, zim_intCast, hk l]
        have e : (120 : ZPhi).re = 120 := by
          rw [show (120 : ZPhi) = ((120 : ℕ) : ZPhi) by rfl, zre_natCast]; rfl
        rw [e]; ring
      · rw [zim_mul, zre_intCast, zim_intCast, (h l).1]
        have e : (120 : ZPhi).im = 0 := by
          rw [show (120 : ZPhi) = ((120 : ℕ) : ZPhi) by rfl, zim_natCast]
        rw [e]; ring
    have hF := classvec_eq_comb F k hm
    refine ⟨fun l => (k l).toNat, ?_⟩
    intro g
    rw [classFn, hF]
    simp only [map_sum, map_mul, map_intCast]
    apply sum_congr rfl
    intro i _
    rw [chi, charSL2F5]
    congr 1
    have h1 : (((k i).toNat : ℤ) : ℂ) = ((k i : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg (hpos i)]
    rw [← h1, Int.cast_natCast]

/-- Decidable form. -/
def genB (F : Fin 9 → ZPhi) : Bool := decide (∀ l, inS120 (multZ F l))

theorem genuine_iff_genB (F : Fin 9 → ZPhi) : IsGenuine (classFn F) ↔ genB F = true := by
  rw [genuine_iff, genB, decide_eq_true_iff]

/-! ## Spin virtual characters and power operations -/

/-- `X = a U + b U' + c W + d V` (rows `5, 6, 7, 8` of the table). -/
noncomputable def spinChar (a b c d : ℤ) (g : G120) : ℂ :=
  a * chi 5 g + b * chi 6 g + c * chi 7 g + d * chi 8 g

/-- Degree `N = 2a + 2b + 4c + 6d`. -/
def degree (a b c d : ℤ) : ℤ := 2 * a + 2 * b + 4 * c + 6 * d

def spinVec (a b c d : ℤ) (k : Fin 9) : ZPhi :=
  (a : ZPhi) * charTableSL2F5 5 k + (b : ZPhi) * charTableSL2F5 6 k +
    (c : ZPhi) * charTableSL2F5 7 k + (d : ZPhi) * charTableSL2F5 8 k

theorem spinChar_eq (a b c d : ℤ) : spinChar a b c d = classFn (spinVec a b c d) := by
  funext g
  simp [spinChar, classFn, spinVec, chi, charSL2F5, map_add, map_mul, map_intCast]

/-- `Λ^j f` : `g ↦ λ_j` of the power sums `f (g ^ i)` (Adams operations `ψ^i`). -/
noncomputable def extPow (j : ℕ) (f : G120 → ℂ) (g : G120) : ℂ := lamSeq (fun i => f (g ^ i)) j

/-- `Sym^j f` : `g ↦ σ_j` of the power sums `f (g ^ i)`. -/
noncomputable def symPow (j : ℕ) (f : G120 → ℂ) (g : G120) : ℂ := symSeq (fun i => f (g ^ i)) j

/-- Tensor power `X^{⊗ j}`. -/
noncomputable def tensPow (j : ℕ) (f : G120 → ℂ) (g : G120) : ℂ := f g ^ j

theorem classFn_pow_apply (F : Fin 9 → ZPhi) (g : G120) (i : ℕ) :
    classFn F (g ^ i) = zphiToC (F (powClass i (sl2F5ClassIdx g))) := by
  rw [classFn, classIdx_pow]

/-! ## Computed `λ` tables -/

def negOnePow (n : ℕ) : ZPhi := if n % 2 = 0 then 1 else -1

theorem zphiToC_negOnePow (n : ℕ) : zphiToC (negOnePow n) = (-1) ^ n := by
  unfold negOnePow
  rcases Nat.even_or_odd n with h | h
  · have h' : n % 2 = 0 := Nat.even_iff.mp h
    simp only [h', ↓reduceIte, map_one, h.neg_one_pow]
  · have h' : ¬ n % 2 = 0 := by rw [Nat.odd_iff] at h; omega
    simp only [h', ↓reduceIte, map_neg, map_one, h.neg_one_pow]

/-- Signed power sums `q_i = (-1)^(i+1) F(class of g^i)`. -/
def qZ (F : Fin 9 → ZPhi) (c : Fin 9) (i : ℕ) : ZPhi := negOnePow (i + 1) * F (powClass i c)

/-- Exact division by a natural number (checked separately). -/
def zdivN (z : ZPhi) (m : ℕ) : ZPhi := ⟨z.re / (m : ℤ), z.im / (m : ℤ)⟩

/-- Dot product specialized to `ZPhi` (direct instances, fast kernel evaluation). -/
def dotZ : List ZPhi → List ZPhi → ZPhi
  | x :: a, y :: b => x * y + dotZ a b
  | _, _ => 0

theorem dotZ_eq_dotL (a b : List ZPhi) : dotZ a b = dotL a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [dotZ, dotL_nil_left]
  | cons x a ih =>
    cases b with
    | nil => simp [dotZ, dotL_nil_right]
    | cons y b => rw [dotZ, dotL_cons, ih b]

def newtonRev (ql : List ZPhi) : ℕ → List ZPhi
  | 0 => [1]
  | m + 1 => zdivN (dotZ ql (newtonRev ql m)) (m + 1) :: newtonRev ql m

def qList (F : Fin 9 → ZPhi) (c : Fin 9) (J : ℕ) : List ZPhi :=
  (List.range J).map (fun i => qZ F c (i + 1))

/-- `λ_0, …, λ_J` at class `c`. -/
def lamTab (F : Fin 9 → ZPhi) (c : Fin 9) (J : ℕ) : List ZPhi := (newtonRev (qList F c J) J).reverse

def lamZ (F : Fin 9 → ZPhi) (c : Fin 9) (J j : ℕ) : ZPhi := (lamTab F c J).getD j 0

/-- The computed table satisfies Newton's recursion exactly for `m < J`. -/
def NewtonOK (F : Fin 9 → ZPhi) (c : Fin 9) (J : ℕ) : Prop :=
  ∀ m, m < J → ((m : ZPhi) + 1) * lamZ F c J (m + 1) =
    ∑ i ∈ range (m + 1), qZ F c (i + 1) * lamZ F c J (m - i)

instance (F : Fin 9 → ZPhi) (c : Fin 9) (J : ℕ) : Decidable (NewtonOK F c J) := by
  unfold NewtonOK; infer_instance

theorem newtonRev_tail (ql : List ZPhi) (m : ℕ) : ∃ l, newtonRev ql m = l ++ [1] := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨_ :: l, by rw [newtonRev, hl]; rfl⟩

theorem lamZ_zero (F : Fin 9 → ZPhi) (c : Fin 9) (J : ℕ) : lamZ F c J 0 = 1 := by
  unfold lamZ lamTab
  obtain ⟨l, hl⟩ := newtonRev_tail (qList F c J) J
  rw [hl, List.reverse_append]
  rfl

theorem lam_classFn (F : Fin 9 → ZPhi) (c : Fin 9) (J : ℕ) (hok : NewtonOK F c J) :
    ∀ j, j ≤ J → lamSeq (fun i => zphiToC (F (powClass i c))) j = zphiToC (lamZ F c J j) := by
  intro j hj
  have h := newton_map_upto zphiToC (qZ F c) (lamZ F c J) J (lamZ_zero F c J) hok j hj
  rw [h]
  unfold lamSeq
  congr 1
  funext i
  rw [qZ, map_mul, zphiToC_negOnePow]

theorem negOnePow_add_60 (n : ℕ) : negOnePow (n + 60) = negOnePow n := by
  unfold negOnePow
  congr 1
  simp [Nat.add_mod]

/-- Window check: Newton's recursion for `D ≤ n < D + 60` with `λ_j = 0` beyond `D`. -/
def WindowOK (F : Fin 9 → ZPhi) (c : Fin 9) (D : ℕ) : Prop :=
  ∀ n, n < 60 → ∑ m ∈ range (D + 1), qZ F c (D + n - m + 1) * lamZ F c D m = 0

instance (F : Fin 9 → ZPhi) (c : Fin 9) (D : ℕ) : Decidable (WindowOK F c D) := by
  unfold WindowOK; infer_instance

/-- Periodic vanishing for class `c`: `λ_j = 0` for `j > D`, and `λ_j` equals the table for `j ≤ D`. -/
theorem lam_classFn_vanish (F : Fin 9 → ZPhi) (c : Fin 9) (D : ℕ) (hok : NewtonOK F c D)
    (hw : WindowOK F c D) :
    lamSeq (fun i => zphiToC (F (powClass i c))) =
      fun j => if j ≤ D then zphiToC (lamZ F c D j) else 0 := by
  unfold lamSeq
  symm
  apply newton_vanish _ D 60 (by norm_num)
  · intro i _
    simp only
    rw [powClass_add_60, show i + 60 + 1 = (i + 1) + 60 by ring, ← zphiToC_negOnePow,
      ← zphiToC_negOnePow, negOnePow_add_60]
  · simp [lamZ_zero]
  · intro j hj
    simp [show ¬ j ≤ D by omega]
  · intro n hn
    by_cases hnD : n < D
    · have hall : ∀ j, j ≤ D →
          (if j ≤ D then zphiToC (lamZ F c D j) else 0) = zphiToC (lamZ F c D j) := by
        intro j hj
        simp only [hj, ↓reduceIte]
      rw [hall (n + 1) (by omega)]
      rw [sum_congr rfl (fun i hi => by
        rw [hall (n - i) (by have := mem_range.mp hi; omega)])]
      have := congrArg zphiToC (hok n hnD)
      simp only [map_mul, map_add, map_natCast, map_one, map_sum] at this
      rw [this]
      apply sum_congr rfl
      intro i _
      rw [qZ, map_mul, zphiToC_negOnePow]
    · have hsupp : ∀ j, D < j →
          (fun j => if j ≤ D then zphiToC (lamZ F c D j) else 0) j = 0 := by
        intro j hj
        simp [show ¬ j ≤ D by omega]
      have hwin := newton_sum_window
        (fun i => (-1) ^ (i + 1) * zphiToC (F (powClass i c)))
        (fun j => if j ≤ D then zphiToC (lamZ F c D j) else 0) D n (by omega) hsupp
      beta_reduce
      beta_reduce at hwin
      rw [hwin]
      simp only [show ¬ (n + 1 ≤ D) by omega, ↓reduceIte, mul_zero]
      have := congrArg zphiToC (hw (n - D) (by omega))
      rw [map_sum, map_zero] at this
      rw [← this]
      apply sum_congr rfl
      intro m hm
      have hmD : m ≤ D := by have := mem_range.mp hm; omega
      simp only [hmD, ↓reduceIte, map_mul, qZ, zphiToC_negOnePow]
      rw [show D + (n - D) - m + 1 = n - m + 1 by omega]

/-! ## Computed `σ` tables -/

/-- Recurrence coefficients `c_i = (-1)^i λ_{i+1}`, `i < D`. -/
def symCoeffs (F : Fin 9 → ZPhi) (c : Fin 9) (D : ℕ) : List ZPhi :=
  (List.range D).map (fun i => negOnePow i * lamZ F c D (i + 1))

theorem symCoeffs_length (F : Fin 9 → ZPhi) (c : Fin 9) (D : ℕ) : (symCoeffs F c D).length = D := by
  simp [symCoeffs]

/-- `Sym^j` at class `c` follows the order-`D` recurrence with the computed coefficients. -/
theorem sym_classFn (F : Fin 9 → ZPhi) (c : Fin 9) (D : ℕ) (hok : NewtonOK F c D)
    (hw : WindowOK F c D) (m : ℕ) :
    symSeq (fun i => zphiToC (F (powClass i c))) m =
      zphiToC (linRec (fun i => (symCoeffs F c D).getD i 0) D m) := by
  have hlam := lam_classFn_vanish F c D hok hw
  have hvan : ∀ j, D < j → lamSeq (fun i => zphiToC (F (powClass i c))) j = 0 := by
    intro j hj
    rw [hlam]
    simp [show ¬ j ≤ D by omega]
  rw [symSeq_eq_linRec _ D hvan, linRec_map]
  refine congrFun (linRec_congr _ _ D ?_) m
  intro i hi
  rw [hlam]
  simp only [show i + 1 ≤ D by omega, ↓reduceIte]
  rw [symCoeffs, List.getD_eq_getElem _ _ (by simp; omega)]
  simp [map_mul, zphiToC_negOnePow]

end Paper3A
