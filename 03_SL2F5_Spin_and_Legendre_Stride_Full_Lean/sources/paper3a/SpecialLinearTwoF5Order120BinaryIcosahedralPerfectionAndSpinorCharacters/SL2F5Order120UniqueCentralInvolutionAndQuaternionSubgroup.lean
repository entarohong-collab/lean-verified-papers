module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Order-120 Binary Icosahedral Group `SL_2(𝔽_5)`, Unique Central Involution, Non-Split `A_5` Extension, and Quaternion `Q_8` Sylow-2 Subgroup

This module establishes the foundational finite-group, central-involution, non-splitting, and
Sylow-`2` quaternion structure of `G120 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)` over pure
`Mathlib`:

1. `sl2_f5_card_120_and_fin120_equivalence`:
   `Fintype.card G120 = 120 = (25 - 1) * (25 - 5) / 4` together with an explicit computable
   bijection `sl2F5EquivFin120 : Fin 120 ≃ G120` sending `0 ↦ 1` and `1 ↦ -1`.
2. `sl2_f5_center_order_two_and_unique_involution`:
   `Subgroup.center G120` equals `{1, -1}` of order `2` (`-1` given by `!![4, 0; 0, 4]`), and
   `G120` satisfies the generalized quaternion unique-involution law
   `∀ g : G120, g ^ 2 = 1 ↔ g = 1 ∨ g = -1`, so `-1` is the unique element of order `2` in `G120`.
3. `sl2_f5_nonsplit_extension_no_nontrivial_hom_from_a5`:
   Every group homomorphism `φ : alternatingGroup (Fin 5) →* G120` is trivial (`φ = 1`), proving
   that `SL_2(𝔽_5)` admits no injective section from `A_5` (non-split central extension).
4. `sl2_f5_sylow_two_order_eight_isomorphic_to_quaternion_q8`:
   The explicit diagonal-and-antidiagonal subgroup `sylowTwoSL2F5 : Subgroup G120` has order `8`
   and coprime index `15`, and is multiplicatively isomorphic to `QuaternionGroup 2` (`Q_8`).
5. `sl2_f5_no_dihedral_d4_embedding`:
   `DihedralGroup 4` contains `5` elements of order `2` whereas `G120` contains exactly `1`,
   proving `¬ ∃ ψ : DihedralGroup 4 →* G120, Function.Injective ψ`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

namespace SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Concrete order-`120` binary icosahedral group `SL_2(𝔽_5)`. -/
abbrev G120 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)

/-! ## Section 1: Base-`5` Matrix Encoding and Explicit `Fin 120 ≃ SL_2(𝔽_5)` Bijection -/

/-- Base-`5` encoding of a `2 × 2` matrix over `ZMod 5` into `Fin 625`. -/
def code4OfMat5 (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) : Fin 625 :=
  ⟨(M 0 0).val + 5 * (M 0 1).val + 25 * (M 1 0).val + 125 * (M 1 1).val, by
    have h00 : (M 0 0).val < 5 := ZMod.val_lt (M 0 0)
    have h01 : (M 0 1).val < 5 := ZMod.val_lt (M 0 1)
    have h10 : (M 1 0).val < 5 := ZMod.val_lt (M 1 0)
    have h11 : (M 1 1).val < 5 := ZMod.val_lt (M 1 1)
    omega⟩

/-- Decode `c : Fin 625` into a `2 × 2` matrix over `ZMod 5`. -/
def mat5OfCode4 (c : Fin 625) : Matrix (Fin 2) (Fin 2) (ZMod 5)
  | ⟨0, _⟩, ⟨0, _⟩ => ((Nat.mod c.val 5 : ℕ) : ZMod 5)
  | ⟨0, _⟩, ⟨1, _⟩ => ((Nat.mod (c.val / 5) 5 : ℕ) : ZMod 5)
  | ⟨1, _⟩, ⟨0, _⟩ => ((Nat.mod (c.val / 25) 5 : ℕ) : ZMod 5)
  | ⟨1, _⟩, ⟨1, _⟩ => ((Nat.mod (c.val / 125) 5 : ℕ) : ZMod 5)

private theorem code4OfMat5_mat5OfCode4 :
    ∀ c : Fin 625, code4OfMat5 (mat5OfCode4 c) = c := by
  decide

private theorem card_mat2_zmod5 : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 5)) = 625 := by
  change Fintype.card (Fin 2 → Fin 2 → ZMod 5) = 625
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  rfl

private theorem mat5OfCode4_bijective : Function.Bijective mat5OfCode4 := by
  have hinj : Function.Injective mat5OfCode4 :=
    Function.LeftInverse.injective code4OfMat5_mat5OfCode4
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, (Fintype.card_fin 625).trans card_mat2_zmod5.symm⟩

private theorem mat5OfCode4_code4OfMat5 (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    mat5OfCode4 (code4OfMat5 M) = M := by
  obtain ⟨c, rfl⟩ := mat5OfCode4_bijective.2 M
  rw [code4OfMat5_mat5OfCode4]

/-- The `120` base-`5` codes of `SL_2(𝔽_5)` (`0 ↦ I_2 = 126`, `1 ↦ -I_2 = 504`). -/
def sl2F5CodeArr : Array ℕ :=
#[
  126, 504, 45, 46, 47, 48, 49, 60, 61, 62, 63, 64, 90, 91, 92, 93, 94, 105, 106, 107, 108, 109, 131, 136, 141,
  146, 151, 157, 163, 169, 170, 176, 183, 185, 192, 199, 201, 209, 212, 215, 223, 226, 230, 239, 243, 247, 253, 258, 263, 268,
  273, 278, 281, 289, 292, 295, 303, 309, 310, 316, 322, 328, 332, 336, 340, 349, 353, 355, 362, 369, 371, 377, 382, 387, 392,
  397, 402, 409, 411, 418, 420, 427, 431, 435, 444, 448, 452, 458, 464, 465, 471, 477, 480, 488, 491, 499, 509, 514, 519, 524,
  529, 533, 537, 541, 545, 554, 557, 560, 568, 571, 579, 581, 588, 590, 597, 604, 605, 611, 617, 623
]

/-- Lookup table (`625` entries) mapping each base-`5` code to its `Fin 120` index (`0` off `SL_2`). -/
def code625ToIdx120Arr : Array ℕ :=
#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 4, 5, 6,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 9, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 14, 15, 16, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 17, 18, 19, 20, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 23, 0, 0, 0, 0, 24, 0, 0, 0, 0, 25, 0, 0, 0,
  0, 26, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 29, 30, 0, 0, 0, 0,
  0, 31, 0, 0, 0, 0, 0, 0, 32, 0, 33, 0, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 0, 0, 35,
  0, 36, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 38, 0, 0, 39, 0, 0, 0, 0, 0, 0, 0, 40, 0,
  0, 41, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 44, 0, 0, 0, 45, 0, 0,
  0, 0, 0, 46, 0, 0, 0, 0, 47, 0, 0, 0, 0, 48, 0, 0, 0, 0, 49, 0, 0, 0, 0, 50, 0,
  0, 0, 0, 51, 0, 0, 52, 0, 0, 0, 0, 0, 0, 0, 53, 0, 0, 54, 0, 0, 55, 0, 0, 0, 0,
  0, 0, 0, 56, 0, 0, 0, 0, 0, 57, 58, 0, 0, 0, 0, 0, 59, 0, 0, 0, 0, 0, 60, 0, 0,
  0, 0, 0, 61, 0, 0, 0, 62, 0, 0, 0, 63, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 65,
  0, 0, 0, 66, 0, 67, 0, 0, 0, 0, 0, 0, 68, 0, 0, 0, 0, 0, 0, 69, 0, 70, 0, 0, 0,
  0, 0, 71, 0, 0, 0, 0, 72, 0, 0, 0, 0, 73, 0, 0, 0, 0, 74, 0, 0, 0, 0, 75, 0, 0,
  0, 0, 76, 0, 0, 0, 0, 0, 0, 77, 0, 78, 0, 0, 0, 0, 0, 0, 79, 0, 80, 0, 0, 0, 0,
  0, 0, 81, 0, 0, 0, 82, 0, 0, 0, 83, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 85, 0,
  0, 0, 86, 0, 0, 0, 0, 0, 87, 0, 0, 0, 0, 0, 88, 89, 0, 0, 0, 0, 0, 90, 0, 0, 0,
  0, 0, 91, 0, 0, 92, 0, 0, 0, 0, 0, 0, 0, 93, 0, 0, 94, 0, 0, 0, 0, 0, 0, 0, 95,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 96, 0, 0, 0, 0, 97, 0, 0, 0, 0, 98, 0, 0, 0, 0, 99,
  0, 0, 0, 0, 100, 0, 0, 0, 101, 0, 0, 0, 102, 0, 0, 0, 103, 0, 0, 0, 104, 0, 0, 0, 0,
  0, 0, 0, 0, 105, 0, 0, 106, 0, 0, 107, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 109, 0, 0, 0,
  0, 0, 0, 0, 110, 0, 111, 0, 0, 0, 0, 0, 0, 112, 0, 113, 0, 0, 0, 0, 0, 0, 114, 0, 0,
  0, 0, 0, 0, 115, 116, 0, 0, 0, 0, 0, 117, 0, 0, 0, 0, 0, 118, 0, 0, 0, 0, 0, 119, 0
]

/-- Base-`5` code in `Fin 625` attached to `k : Fin 120`. -/
def sl2F5CodeFin625 (k : Fin 120) : Fin 625 :=
  ⟨Nat.mod (sl2F5CodeArr.getD k.val 126) 625, Nat.mod_lt _ (by decide)⟩

/-- Underlying `2 × 2` matrix over `ZMod 5` for `k : Fin 120`. -/
def sl2F5MatOfIdx (k : Fin 120) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  mat5OfCode4 (sl2F5CodeFin625 k)

private theorem sl2F5MatOfIdx_det2 :
    ∀ k : Fin 120,
      sl2F5MatOfIdx k 0 0 * sl2F5MatOfIdx k 1 1 -
        sl2F5MatOfIdx k 0 1 * sl2F5MatOfIdx k 1 0 = 1 := by
  decide

theorem sl2F5MatOfIdx_det (k : Fin 120) : (sl2F5MatOfIdx k).det = 1 := by
  rw [Matrix.det_fin_two]
  exact sl2F5MatOfIdx_det2 k

/-- Map `k : Fin 120` to `G120 = SL_2(𝔽_5)`. -/
def sl2F5OfFin120 (k : Fin 120) : G120 :=
  ⟨sl2F5MatOfIdx k, sl2F5MatOfIdx_det k⟩

/-- Map `g : G120` to its canonical index in `Fin 120`. -/
def fin120OfSL2F5 (g : G120) : Fin 120 :=
  ⟨Nat.mod (code625ToIdx120Arr.getD (code4OfMat5 g.1).val 0) 120, Nat.mod_lt _ (by decide)⟩

theorem fin120OfSL2F5_sl2F5OfFin120 :
    ∀ k : Fin 120, fin120OfSL2F5 (sl2F5OfFin120 k) = k := by
  decide

private theorem code625_det_one_roundtrip :
    ∀ c : Fin 625,
      mat5OfCode4 c 0 0 * mat5OfCode4 c 1 1 - mat5OfCode4 c 0 1 * mat5OfCode4 c 1 0 = 1 →
        sl2F5MatOfIdx ⟨Nat.mod (code625ToIdx120Arr.getD c.val 0) 120, Nat.mod_lt _ (by decide)⟩ =
          mat5OfCode4 c := by
  decide

theorem sl2F5OfFin120_fin120OfSL2F5 (g : G120) :
    sl2F5OfFin120 (fin120OfSL2F5 g) = g := by
  apply Subtype.ext
  have hc_eq : mat5OfCode4 (code4OfMat5 g.1) = g.1 := mat5OfCode4_code4OfMat5 g.1
  have hdet : (mat5OfCode4 (code4OfMat5 g.1)).det = 1 := by
    rw [hc_eq]
    exact g.2
  rw [Matrix.det_fin_two] at hdet
  have hmat := code625_det_one_roundtrip (code4OfMat5 g.1) hdet
  change sl2F5MatOfIdx (fin120OfSL2F5 g) = g.1
  unfold fin120OfSL2F5
  exact hmat.trans hc_eq

/-- Explicit bijection `Fin 120 ≃ G120`. -/
def sl2F5EquivFin120 : Fin 120 ≃ G120 where
  toFun := sl2F5OfFin120
  invFun := fin120OfSL2F5
  left_inv := fin120OfSL2F5_sl2F5OfFin120
  right_inv := sl2F5OfFin120_fin120OfSL2F5

/-- **Theorem 1 (`sl2_f5_card_120_and_fin120_equivalence`)**:
`SL_2(𝔽_5)` has exact order `120 = (25 - 1) * (25 - 5) / 4`, with `sl2F5EquivFin120 0 = 1`,
`sl2F5EquivFin120 1 = -1`, and `(1 : G120) ≠ -1`. -/
theorem sl2_f5_card_120_and_fin120_equivalence :
    Fintype.card G120 = 120 ∧
    (25 - 1) * (25 - 5) / 4 = 120 ∧
    sl2F5EquivFin120 ⟨0, by decide⟩ = 1 ∧
    sl2F5EquivFin120 ⟨1, by decide⟩ = -1 ∧
    (1 : G120) ≠ -1 := by
  have hcard : Fintype.card G120 = 120 := by
    rw [← Fintype.card_congr sl2F5EquivFin120, Fintype.card_fin]
  exact ⟨hcard, by decide, by decide, by decide, by decide⟩

/-! ## Section 2: Center `{1, -1}` of Order `2` and Generalized Quaternion Unique Involution -/

/-- Generator `S = !![0, 4; 1, 0]` (`= !![0, -1; 1, 0]`) of `SL_2(𝔽_5)`. -/
def sl2F5GenS : G120 := ⟨!![0, 4; 1, 0], by decide⟩

/-- Generator `T = !![1, 1; 0, 1]` of `SL_2(𝔽_5)`. -/
def sl2F5GenT : G120 := ⟨!![1, 1; 0, 1], by decide⟩

private theorem zmod5_sq_eq_one : ∀ a : ZMod 5, a * a = 1 → a = 1 ∨ a = -1 := by
  decide

private theorem sl2F5_mem_center_iff (z : G120) :
    z ∈ Subgroup.center G120 ↔ z = 1 ∨ z = -1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hz
    have hT := congrArg Subtype.val (hz sl2F5GenT)
    have hS := congrArg Subtype.val (hz sl2F5GenS)
    have hT00 : (sl2F5GenT.1 * z.1) 0 0 = (z.1 * sl2F5GenT.1) 0 0 := congrFun (congrFun hT 0) 0
    have hT01 : (sl2F5GenT.1 * z.1) 0 1 = (z.1 * sl2F5GenT.1) 0 1 := congrFun (congrFun hT 0) 1
    have hS00 : (sl2F5GenS.1 * z.1) 0 0 = (z.1 * sl2F5GenS.1) 0 0 := congrFun (congrFun hS 0) 0
    simp only [sl2F5GenT, sl2F5GenS, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hT00 hT01 hS00
    have hz10 : z.1 1 0 = 0 := by linear_combination hT00
    have hz00_11 : z.1 0 0 = z.1 1 1 := by linear_combination -hT01
    have hz01 : z.1 0 1 = 0 := by linear_combination -hS00 + 4 * hz10
    have hdet : z.1 0 0 * z.1 0 0 = 1 := by
      have hd := z.2
      rw [Matrix.det_fin_two, ← hz00_11, hz01, hz10] at hd
      linear_combination hd
    rcases zmod5_sq_eq_one (z.1 0 0) hdet with ha1 | ha4
    · left
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact ha1
      · exact hz01
      · exact hz10
      · exact hz00_11.symm.trans ha1
    · right
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · simpa using ha4
      · simpa using hz01
      · simpa using hz10
      · have h11 : z.1 1 1 = -1 := hz00_11.symm.trans ha4
        simpa using h11
  · rintro (rfl | rfl) g
    · simp
    · apply Subtype.ext
      simp [Matrix.SpecialLinearGroup.coe_neg]

private theorem card_center_sl2F5 : Fintype.card (Subgroup.center G120) = 2 := by
  have heq : { k : Fin 120 // sl2F5EquivFin120 k = 1 ∨ sl2F5EquivFin120 k = -1 } ≃
      Subgroup.center G120 :=
    sl2F5EquivFin120.subtypeEquiv (fun k => (sl2F5_mem_center_iff (sl2F5EquivFin120 k)).symm)
  rw [← Fintype.card_congr heq, Fintype.card_subtype]
  decide

private theorem sl2F5_sq_eq_one_fin120 :
    ∀ k : Fin 120,
      (sl2F5EquivFin120 k) ^ 2 = 1 ↔ (sl2F5EquivFin120 k = 1 ∨ sl2F5EquivFin120 k = -1) := by
  decide

private theorem sl2F5_sq_eq_one_iff (g : G120) :
    g ^ 2 = 1 ↔ g = 1 ∨ g = -1 := by
  let k := sl2F5EquivFin120.symm g
  have hk : sl2F5EquivFin120 k = g := sl2F5EquivFin120.apply_symm_apply g
  have h := sl2F5_sq_eq_one_fin120 k
  rwa [hk] at h

private theorem sl2F5_unique_involution_iff (g : G120) :
    (g ≠ 1 ∧ g ^ 2 = 1) ↔ g = -1 := by
  rw [sl2F5_sq_eq_one_iff]
  constructor
  · rintro ⟨hne1, rfl | rfl⟩
    · exact False.elim (hne1 rfl)
    · rfl
  · rintro rfl
    exact ⟨by decide, Or.inr rfl⟩

/-- **Theorem 2 (`sl2_f5_center_order_two_and_unique_involution`)**:
`Subgroup.center G120` is `{1, -1}` of order `2` with `(-1 : G120).1 = !![4, 0; 0, 4]`,
`g ^ 2 = 1 ↔ g = 1 ∨ g = -1` holds for all `g : G120`, and `-1` is the unique element of
order `2` in `G120` (involution count `= 1`). -/
theorem sl2_f5_center_order_two_and_unique_involution :
    (∀ z : G120, z ∈ Subgroup.center G120 ↔ z = 1 ∨ z = -1) ∧
    (-1 : G120).1 = !![4, 0; 0, 4] ∧
    Fintype.card (Subgroup.center G120) = 2 ∧
    (∀ g : G120, g ^ 2 = 1 ↔ g = 1 ∨ g = -1) ∧
    (∀ g : G120, (g ≠ 1 ∧ g ^ 2 = 1) ↔ g = -1) ∧
    (Finset.univ.filter (fun g : G120 => g ≠ 1 ∧ g ^ 2 = 1)).card = 1 := by
  refine ⟨sl2F5_mem_center_iff, by decide, card_center_sl2F5,
    sl2F5_sq_eq_one_iff, sl2F5_unique_involution_iff, ?_⟩
  have hfilt : Finset.univ.filter (fun g : G120 => g ≠ 1 ∧ g ^ 2 = 1) = {-1} := by
    ext g
    simp [sl2F5_unique_involution_iff]
  rw [hfilt, Finset.card_singleton]

/-! ## Section 3: Non-Splitting of `SL_2(𝔽_5)` over `A_5` (`Hom(A_5, SL_2(𝔽_5)) = {1}`) -/

private theorem swap_mul_swap_mem_a5 {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul,
    Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
  decide

private def swapPairA5 (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d) :
    alternatingGroup (Fin 5) :=
  ⟨Equiv.swap a b * Equiv.swap c d, swap_mul_swap_mem_a5 hab hcd⟩

private def d15InvA5 : Fin 15 → alternatingGroup (Fin 5)
  | ⟨0, _⟩ => swapPairA5 0 1 2 3 (by decide) (by decide)
  | ⟨1, _⟩ => swapPairA5 0 1 2 4 (by decide) (by decide)
  | ⟨2, _⟩ => swapPairA5 0 1 3 4 (by decide) (by decide)
  | ⟨3, _⟩ => swapPairA5 0 2 1 3 (by decide) (by decide)
  | ⟨4, _⟩ => swapPairA5 0 2 1 4 (by decide) (by decide)
  | ⟨5, _⟩ => swapPairA5 0 2 3 4 (by decide) (by decide)
  | ⟨6, _⟩ => swapPairA5 0 3 1 2 (by decide) (by decide)
  | ⟨7, _⟩ => swapPairA5 0 3 1 4 (by decide) (by decide)
  | ⟨8, _⟩ => swapPairA5 0 3 2 4 (by decide) (by decide)
  | ⟨9, _⟩ => swapPairA5 0 4 1 2 (by decide) (by decide)
  | ⟨10, _⟩ => swapPairA5 0 4 1 3 (by decide) (by decide)
  | ⟨11, _⟩ => swapPairA5 0 4 2 3 (by decide) (by decide)
  | ⟨12, _⟩ => swapPairA5 1 2 3 4 (by decide) (by decide)
  | ⟨13, _⟩ => swapPairA5 1 3 2 4 (by decide) (by decide)
  | ⟨14, _⟩ => swapPairA5 1 4 2 3 (by decide) (by decide)

private def conj15WitA5 : Fin 15 → alternatingGroup (Fin 5)
  | ⟨0, _⟩ => swapPairA5 0 1 0 1 (by decide) (by decide)
  | ⟨1, _⟩ => swapPairA5 0 1 3 4 (by decide) (by decide)
  | ⟨2, _⟩ => swapPairA5 0 1 2 4 (by decide) (by decide)
  | ⟨3, _⟩ => swapPairA5 0 1 0 2 (by decide) (by decide)
  | ⟨4, _⟩ => swapPairA5 0 3 0 4 (by decide) (by decide)
  | ⟨5, _⟩ => swapPairA5 0 3 1 4 (by decide) (by decide)
  | ⟨6, _⟩ => swapPairA5 0 1 0 3 (by decide) (by decide)
  | ⟨7, _⟩ => swapPairA5 0 2 0 4 (by decide) (by decide)
  | ⟨8, _⟩ => swapPairA5 0 2 1 4 (by decide) (by decide)
  | ⟨9, _⟩ => swapPairA5 0 2 3 4 (by decide) (by decide)
  | ⟨10, _⟩ => swapPairA5 0 3 2 4 (by decide) (by decide)
  | ⟨11, _⟩ => swapPairA5 0 1 0 4 (by decide) (by decide)
  | ⟨12, _⟩ => swapPairA5 0 2 2 4 (by decide) (by decide)
  | ⟨13, _⟩ => swapPairA5 0 3 3 4 (by decide) (by decide)
  | ⟨14, _⟩ => swapPairA5 0 1 1 4 (by decide) (by decide)

private def cyc3_A5 : alternatingGroup (Fin 5) :=
  swapPairA5 1 2 2 3 (by decide) (by decide)

private theorem invU0_cyc3_pts :
    (d15InvA5 0).1 0 ≠ 0 ∧
    (∀ x : Fin 5, ((d15InvA5 0) ^ 2).1 x = x) ∧
    (∀ x : Fin 5,
      (cyc3_A5 * (cyc3_A5 * d15InvA5 0 * cyc3_A5⁻¹) * cyc3_A5⁻¹).1 x =
        (d15InvA5 0 * (cyc3_A5 * d15InvA5 0 * cyc3_A5⁻¹)).1 x) := by
  decide

private theorem conj15_hits_all_d15_pts :
    ∀ (r : Fin 15) (x : Fin 5),
      (conj15WitA5 r * d15InvA5 0 * (conj15WitA5 r)⁻¹).1 x = (d15InvA5 r).1 x := by
  decide

private def r1Lookup125Arr : Array ℕ :=
#[
  0, 0, 0, 0, 0, 0, 0, 11, 14, 13, 0, 12, 0, 14, 13, 0, 12, 6, 0, 13, 0, 12, 9, 14, 0,
  0, 0, 12, 13, 14, 0, 0, 0, 0, 0, 14, 0, 0, 3, 4, 11, 0, 13, 0, 12, 8, 0, 14, 12, 0,
  0, 10, 0, 13, 14, 14, 0, 0, 12, 12, 0, 0, 0, 0, 0, 5, 13, 0, 0, 7, 5, 14, 0, 10, 0,
  0, 6, 12, 0, 14, 2, 0, 14, 0, 8, 11, 14, 0, 0, 12, 0, 0, 0, 0, 0, 13, 13, 13, 0, 0,
  0, 9, 12, 13, 0, 2, 0, 13, 11, 0, 8, 13, 0, 12, 0, 14, 14, 14, 0, 0, 0, 0, 0, 0, 0
]

private def r2Lookup125Arr : Array ℕ :=
#[
  0, 0, 0, 0, 0, 0, 0, 8, 4, 3, 0, 5, 0, 3, 4, 0, 4, 0, 0, 5, 0, 3, 1, 5, 0,
  0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 13, 0, 0, 0, 1, 9, 0, 11, 0, 7, 6, 0, 8, 10, 0,
  0, 7, 0, 1, 0, 14, 0, 0, 9, 6, 0, 0, 0, 0, 0, 4, 8, 0, 0, 2, 3, 11, 0, 2, 0,
  0, 3, 1, 0, 2, 1, 0, 7, 0, 5, 10, 10, 0, 0, 8, 0, 0, 0, 0, 0, 12, 6, 9, 0, 0,
  0, 4, 0, 2, 0, 0, 0, 10, 5, 0, 7, 7, 0, 11, 0, 12, 9, 6, 0, 0, 0, 0, 0, 0, 0
]

private def r1OfTriple5 (p₀ p₁ p₂ : Fin 5) : Fin 15 :=
  ⟨Nat.mod (r1Lookup125Arr.getD (p₀.val + 5 * p₁.val + 25 * p₂.val) 0) 15,
    Nat.mod_lt _ (by decide)⟩

private def r2OfTriple5 (p₀ p₁ p₂ : Fin 5) : Fin 15 :=
  ⟨Nat.mod (r2Lookup125Arr.getD (p₀.val + 5 * p₁.val + 25 * p₂.val) 0) 15,
    Nat.mod_lt _ (by decide)⟩

private theorem d15_prod_hits_triple5 :
    ∀ p₀ p₁ p₂ : Fin 5, p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
      let w := d15InvA5 (r1OfTriple5 p₀ p₁ p₂) * d15InvA5 (r2OfTriple5 p₀ p₁ p₂)
      w.1 0 = p₀ ∧ w.1 1 = p₁ ∧ w.1 2 = p₂ := by
  decide

private theorem a5_perm_eq_one_of_fix_012
    (τ : alternatingGroup (Fin 5))
    (h0 : τ.1 0 = 0) (h1 : τ.1 1 = 1) (h2 : τ.1 2 = 2) :
    τ = 1 := by
  have h3_in_34 : τ.1 3 = 3 ∨ τ.1 3 = 4 := by
    generalize hy : τ.1 3 = y
    fin_cases y
    · exfalso; have := τ.1.injective (hy.trans h0.symm); omega
    · exfalso; have := τ.1.injective (hy.trans h1.symm); omega
    · exfalso; have := τ.1.injective (hy.trans h2.symm); omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h3_in_34 with h33 | h34
  · have h44 : τ.1 4 = 4 := by
      generalize hz : τ.1 4 = z
      fin_cases z
      · exfalso; have := τ.1.injective (hz.trans h0.symm); omega
      · exfalso; have := τ.1.injective (hz.trans h1.symm); omega
      · exfalso; have := τ.1.injective (hz.trans h2.symm); omega
      · exfalso; have := τ.1.injective (hz.trans h33.symm); omega
      · rfl
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
    · exact h33
    · exact h44
  · exfalso
    have h43 : τ.1 4 = 3 := by
      generalize hz : τ.1 4 = z
      fin_cases z
      · exfalso; have := τ.1.injective (hz.trans h0.symm); omega
      · exfalso; have := τ.1.injective (hz.trans h1.symm); omega
      · exfalso; have := τ.1.injective (hz.trans h2.symm); omega
      · rfl
      · exfalso; have := τ.1.injective (hz.trans h34.symm); omega
    have hswap : τ.1 = Equiv.swap 3 4 := by
      apply Equiv.Perm.ext
      intro x
      fin_cases x
      · exact h0
      · exact h1
      · exact h2
      · exact h34
      · exact h43
    have hsign : Equiv.Perm.sign τ.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp τ.2
    rw [hswap, Equiv.Perm.sign_swap (by decide)] at hsign
    exact absurd hsign (by decide)

private theorem a5_eq_of_eq_on_012
    (σ w : alternatingGroup (Fin 5))
    (h0 : w.1 0 = σ.1 0) (h1 : w.1 1 = σ.1 1) (h2 : w.1 2 = σ.1 2) :
    σ = w := by
  have hτ : w⁻¹ * σ = 1 := by
    apply a5_perm_eq_one_of_fix_012 (w⁻¹ * σ)
    · change (w.1)⁻¹ (σ.1 0) = 0
      rw [← h0]
      exact w.1.symm_apply_apply 0
    · change (w.1)⁻¹ (σ.1 1) = 1
      rw [← h1]
      exact w.1.symm_apply_apply 1
    · change (w.1)⁻¹ (σ.1 2) = 2
      rw [← h2]
      exact w.1.symm_apply_apply 2
  exact (inv_mul_eq_one.mp hτ).symm

/-- **Theorem 3 (`sl2_f5_nonsplit_extension_no_nontrivial_hom_from_a5`)**:
Every group homomorphism `φ : alternatingGroup (Fin 5) →* G120` is trivial (`φ = 1`); in
particular, there is no injective homomorphism `alternatingGroup (Fin 5) →* G120` and no
splitting section from `A_5` into `SL_2(𝔽_5)`. -/
theorem sl2_f5_nonsplit_extension_no_nontrivial_hom_from_a5 :
    (∀ φ : alternatingGroup (Fin 5) →* G120, φ = 1) ∧
    ¬ ∃ s : alternatingGroup (Fin 5) →* G120, Function.Injective s := by
  have htriv : ∀ φ : alternatingGroup (Fin 5) →* G120, φ = 1 := by
    intro φ
    let u0 := d15InvA5 0
    have hu_sq : u0 ^ 2 = 1 := by
      apply Subtype.ext
      apply Equiv.Perm.ext
      exact invU0_cyc3_pts.2.1
    have hconj_prod :
        cyc3_A5 * (cyc3_A5 * u0 * cyc3_A5⁻¹) * cyc3_A5⁻¹ =
          u0 * (cyc3_A5 * u0 * cyc3_A5⁻¹) := by
      apply Subtype.ext
      apply Equiv.Perm.ext
      exact invU0_cyc3_pts.2.2
    have hφu_sq : (φ u0) ^ 2 = 1 := by
      rw [← map_pow, hu_sq, map_one]
    have hφu_cent : φ u0 ∈ Subgroup.center G120 :=
      (sl2F5_mem_center_iff (φ u0)).mpr ((sl2F5_sq_eq_one_iff (φ u0)).mp hφu_sq)
    let vA5 := cyc3_A5 * u0 * cyc3_A5⁻¹
    have hφv : φ vA5 = φ u0 := by
      dsimp [vA5]
      rw [map_mul, map_mul, map_inv]
      have hcomm : φ cyc3_A5 * φ u0 = φ u0 * φ cyc3_A5 :=
        (Subgroup.mem_center_iff.mp hφu_cent) (φ cyc3_A5)
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    have hφuv : φ (u0 * vA5) = φ u0 := by
      rw [← hconj_prod, map_mul, map_mul, map_inv, hφv]
      have hcomm : φ cyc3_A5 * φ u0 = φ u0 * φ cyc3_A5 :=
        (Subgroup.mem_center_iff.mp hφu_cent) (φ cyc3_A5)
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    have hidem : φ u0 * φ u0 = φ u0 * 1 := by
      calc
        φ u0 * φ u0 = φ u0 * φ vA5 := by rw [hφv]
        _ = φ (u0 * vA5) := (map_mul φ u0 vA5).symm
        _ = φ u0 * 1 := by rw [hφuv, mul_one]
    have hφu_one : φ u0 = 1 := mul_left_cancel hidem
    have hφ_d15 : ∀ r : Fin 15, φ (d15InvA5 r) = 1 := by
      intro r
      have hr : conj15WitA5 r * u0 * (conj15WitA5 r)⁻¹ = d15InvA5 r := by
        apply Subtype.ext
        apply Equiv.Perm.ext
        exact conj15_hits_all_d15_pts r
      rw [← hr, map_mul, map_mul, map_inv, hφu_one, mul_one, mul_inv_cancel]
    apply MonoidHom.ext
    intro σ
    have h01 : σ.1 0 ≠ σ.1 1 := fun h => absurd (σ.1.injective h) (by decide)
    have h02 : σ.1 0 ≠ σ.1 2 := fun h => absurd (σ.1.injective h) (by decide)
    have h12 : σ.1 1 ≠ σ.1 2 := fun h => absurd (σ.1.injective h) (by decide)
    let r₁ := r1OfTriple5 (σ.1 0) (σ.1 1) (σ.1 2)
    let r₂ := r2OfTriple5 (σ.1 0) (σ.1 1) (σ.1 2)
    have hpts := d15_prod_hits_triple5 (σ.1 0) (σ.1 1) (σ.1 2) h01 h02 h12
    have hσ_eq : σ = d15InvA5 r₁ * d15InvA5 r₂ :=
      a5_eq_of_eq_on_012 σ (d15InvA5 r₁ * d15InvA5 r₂) hpts.1 hpts.2.1 hpts.2.2
    rw [hσ_eq, map_mul, hφ_d15 r₁, hφ_d15 r₂, mul_one, MonoidHom.one_apply]
  refine ⟨htriv, ?_⟩
  rintro ⟨s, hs_inj⟩
  have hs1 : s = 1 := htriv s
  have heq : s (d15InvA5 0) = s 1 := by rw [hs1]; rfl
  have hu_eq1 : d15InvA5 0 = 1 := hs_inj heq
  have h00 : (d15InvA5 0).1 0 = 0 := Equiv.congr_fun (congrArg Subtype.val hu_eq1) 0
  exact invU0_cyc3_pts.1 h00

/-! ## Section 4: Order-`8` Sylow-`2` Subgroup `sylowTwoSL2F5 ≃* QuaternionGroup 2` and `D_4` Exclusion -/

/-- Predicate characterizing the `8` diagonal or anti-diagonal matrices in `SL_2(𝔽_5)`. -/
def isDiagOrAntiDiagSL2F5 (g : G120) : Prop :=
  (g.1 0 1 = 0 ∧ g.1 1 0 = 0) ∨ (g.1 0 0 = 0 ∧ g.1 1 1 = 0)

instance instDecidablePredIsDiagOrAntiDiagSL2F5 : DecidablePred isDiagOrAntiDiagSL2F5 :=
  fun g => inferInstanceAs (Decidable ((g.1 0 1 = 0 ∧ g.1 1 0 = 0) ∨ (g.1 0 0 = 0 ∧ g.1 1 1 = 0)))

theorem isDiagOrAntiDiag_mul {g h : G120}
    (hg : isDiagOrAntiDiagSL2F5 g) (hh : isDiagOrAntiDiagSL2F5 h) :
    isDiagOrAntiDiagSL2F5 (g * h) := by
  unfold isDiagOrAntiDiagSL2F5 at hg hh ⊢
  rcases hg with ⟨hg01, hg10⟩ | ⟨hg00, hg11⟩ <;> rcases hh with ⟨hh01, hh10⟩ | ⟨hh00, hh11⟩
  · left
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hg01, hg10, hh01, hh10]
  · right
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hg01, hg10, hh00, hh11]
  · right
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hg00, hg11, hh01, hh10]
  · left
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hg00, hg11, hh00, hh11]

private theorem isDiagOrAntiDiag_inv_fin120 :
    ∀ k : Fin 120,
      isDiagOrAntiDiagSL2F5 (sl2F5EquivFin120 k) →
        isDiagOrAntiDiagSL2F5 ((sl2F5EquivFin120 k)⁻¹) := by
  decide

/-- Concrete Sylow-`2` subgroup of `SL_2(𝔽_5)` generated by `!![2, 0; 0, 3]` and `!![0, 4; 1, 0]`. -/
def sylowTwoSL2F5 : Subgroup G120 where
  carrier := { g | isDiagOrAntiDiagSL2F5 g }
  one_mem' := Or.inl ⟨rfl, rfl⟩
  mul_mem' {g h} hg hh := isDiagOrAntiDiag_mul hg hh
  inv_mem' {g} hg := by
    let k := sl2F5EquivFin120.symm g
    have hk : sl2F5EquivFin120 k = g := sl2F5EquivFin120.apply_symm_apply g
    have hinv := isDiagOrAntiDiag_inv_fin120 k (by rwa [hk])
    rwa [hk] at hinv

instance instDecidablePredMemSylowTwoSL2F5 : DecidablePred (· ∈ sylowTwoSL2F5) :=
  fun g => inferInstanceAs (Decidable (isDiagOrAntiDiagSL2F5 g))

private theorem card_sylowTwoSL2F5 : Fintype.card sylowTwoSL2F5 = 8 := by
  have heq : { k : Fin 120 // isDiagOrAntiDiagSL2F5 (sl2F5EquivFin120 k) } ≃ sylowTwoSL2F5 :=
    sl2F5EquivFin120.subtypeEquiv (fun _ => Iff.rfl)
  rw [← Fintype.card_congr heq, Fintype.card_subtype]
  decide

private theorem index_sylowTwoSL2F5 : sylowTwoSL2F5.index = 15 := by
  have hmul := Subgroup.index_mul_card sylowTwoSL2F5
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_sylowTwoSL2F5, sl2_f5_card_120_and_fin120_equivalence.1] at hmul
  omega

/-- Generator `J = !![2, 0; 0, 3]` of order `4` in `sylowTwoSL2F5`. -/
def jQuatSL2F5 : sylowTwoSL2F5 :=
  ⟨⟨!![2, 0; 0, 3], by decide⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Generator `I = !![0, 4; 1, 0]` of order `4` in `sylowTwoSL2F5`. -/
def iQuatSL2F5 : sylowTwoSL2F5 :=
  ⟨⟨!![0, 4; 1, 0], by decide⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Explicit bijection `Fin 8 ≃ QuaternionGroup 2` (`0..3 ↦ a i`, `4..7 ↦ xa (i - 4)`). -/
def fin8EquivQ8 : Fin 8 ≃ QuaternionGroup 2 where
  toFun k :=
    if k.val < 4 then
      QuaternionGroup.a (k.val : ZMod 4)
    else
      QuaternionGroup.xa ((k.val - 4 : ℕ) : ZMod 4)
  invFun
    | QuaternionGroup.a i => ⟨i.val, by have h := ZMod.val_lt i; omega⟩
    | QuaternionGroup.xa i => ⟨i.val + 4, by have h := ZMod.val_lt i; omega⟩
  left_inv k := by
    fin_cases k <;> rfl
  right_inv x := by
    cases x with
    | a i => fin_cases i <;> rfl
    | xa i => fin_cases i <;> rfl

/-- Explicit map `QuaternionGroup 2 → sylowTwoSL2F5` (`a i ↦ J^i`, `xa i ↦ I * J^i`). -/
def q8ToSylowTwoFun : QuaternionGroup 2 → sylowTwoSL2F5
  | QuaternionGroup.a i => jQuatSL2F5 ^ i.val
  | QuaternionGroup.xa i => iQuatSL2F5 * jQuatSL2F5 ^ i.val

private theorem q8ToSylowTwoFun_mul_fin8 :
    ∀ u v : Fin 8,
      (q8ToSylowTwoFun (fin8EquivQ8 u * fin8EquivQ8 v)).1.1 =
        (q8ToSylowTwoFun (fin8EquivQ8 u)).1.1 * (q8ToSylowTwoFun (fin8EquivQ8 v)).1.1 := by
  decide

private theorem q8ToSylowTwoFun_inj_fin8 :
    ∀ u v : Fin 8,
      (q8ToSylowTwoFun (fin8EquivQ8 u)).1.1 = (q8ToSylowTwoFun (fin8EquivQ8 v)).1.1 →
        u = v := by
  decide

/-- Group homomorphism `QuaternionGroup 2 →* sylowTwoSL2F5`. -/
def q8ToSylowTwoHom : QuaternionGroup 2 →* sylowTwoSL2F5 where
  toFun := q8ToSylowTwoFun
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    decide
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    let u := fin8EquivQ8.symm x
    let v := fin8EquivQ8.symm y
    have hu : fin8EquivQ8 u = x := fin8EquivQ8.apply_symm_apply x
    have hv : fin8EquivQ8 v = y := fin8EquivQ8.apply_symm_apply y
    have hmul := q8ToSylowTwoFun_mul_fin8 u v
    rwa [hu, hv] at hmul

theorem q8ToSylowTwoHom_bijective : Function.Bijective q8ToSylowTwoHom := by
  have hinj : Function.Injective q8ToSylowTwoHom := by
    intro x y hxy
    let u := fin8EquivQ8.symm x
    let v := fin8EquivQ8.symm y
    have hu : fin8EquivQ8 u = x := fin8EquivQ8.apply_symm_apply x
    have hv : fin8EquivQ8 v = y := fin8EquivQ8.apply_symm_apply y
    have hmat : (q8ToSylowTwoFun x).1.1 = (q8ToSylowTwoFun y).1.1 :=
      congrArg (fun z : sylowTwoSL2F5 => z.1.1) hxy
    rw [← hu, ← hv] at hmat
    have huv := q8ToSylowTwoFun_inj_fin8 u v hmat
    rw [← hu, ← hv, huv]
  let _ : Fintype (QuaternionGroup 2) := Fintype.ofEquiv (Fin 8) fin8EquivQ8
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [card_sylowTwoSL2F5, ← Fintype.card_congr fin8EquivQ8, Fintype.card_fin]

/-- Explicit multiplicative isomorphism `sylowTwoSL2F5 ≃* QuaternionGroup 2`. -/
noncomputable def sylowTwoSL2F5MulEquivQ8 : sylowTwoSL2F5 ≃* QuaternionGroup 2 :=
  (MulEquiv.ofBijective q8ToSylowTwoHom q8ToSylowTwoHom_bijective).symm

/-- **Theorem 4 (`sl2_f5_sylow_two_order_eight_isomorphic_to_quaternion_q8`)**:
`sylowTwoSL2F5` has order `8` and odd index `15` (`Nat.Coprime 8 15`), so it is a Sylow-`2`
subgroup of `SL_2(𝔽_5)`, and is multiplicatively isomorphic to `QuaternionGroup 2` (`Q_8`). -/
theorem sl2_f5_sylow_two_order_eight_isomorphic_to_quaternion_q8 :
    Fintype.card sylowTwoSL2F5 = 8 ∧
    sylowTwoSL2F5.index = 15 ∧
    Nat.Coprime 8 15 ∧
    jQuatSL2F5.1 ^ 2 = -1 ∧
    iQuatSL2F5.1 ^ 2 = -1 ∧
    jQuatSL2F5 * iQuatSL2F5 = iQuatSL2F5 * jQuatSL2F5 ^ 3 ∧
    Nonempty (sylowTwoSL2F5 ≃* QuaternionGroup 2) := by
  exact ⟨card_sylowTwoSL2F5, index_sylowTwoSL2F5, by decide,
    by decide, by decide, by decide, ⟨sylowTwoSL2F5MulEquivQ8⟩⟩

/-- Explicit bijection `Fin 8 ≃ DihedralGroup 4` (`0..3 ↦ r i`, `4..7 ↦ sr (i - 4)`). -/
def fin8EquivD4SL2 : Fin 8 ≃ DihedralGroup 4 where
  toFun k :=
    if k.val < 4 then
      DihedralGroup.r (k.val : ZMod 4)
    else
      DihedralGroup.sr ((k.val - 4 : ℕ) : ZMod 4)
  invFun
    | DihedralGroup.r i => ⟨i.val, by have h := ZMod.val_lt i; omega⟩
    | DihedralGroup.sr i => ⟨i.val + 4, by have h := ZMod.val_lt i; omega⟩
  left_inv k := by
    fin_cases k <;> rfl
  right_inv x := by
    cases x with
    | r i => fin_cases i <;> rfl
    | sr i => fin_cases i <;> rfl

/-- **Theorem 5 (`sl2_f5_no_dihedral_d4_embedding`)**:
`DihedralGroup 4` has exactly `5` elements of order `2` (`x ≠ 1 ∧ x ^ 2 = 1`), whereas `G120`
has only `1` (`-1`), proving that `DihedralGroup 4` admits no injective group homomorphism into
`SL_2(𝔽_5)`. -/
theorem sl2_f5_no_dihedral_d4_embedding :
    (Finset.univ.filter (fun k : Fin 8 =>
      fin8EquivD4SL2 k ≠ 1 ∧ (fin8EquivD4SL2 k) ^ 2 = 1)).card = 5 ∧
    ¬ ∃ ψ : DihedralGroup 4 →* G120, Function.Injective ψ := by
  refine ⟨by decide, ?_⟩
  rintro ⟨ψ, hψ_inj⟩
  let s1 : DihedralGroup 4 := DihedralGroup.sr 0
  let s2 : DihedralGroup 4 := DihedralGroup.sr 1
  have hs_props : s1 ≠ 1 ∧ s1 ^ 2 = 1 ∧ s2 ≠ 1 ∧ s2 ^ 2 = 1 ∧ s1 ≠ s2 := by
    decide
  have hψ1 : ψ s1 = -1 := by
    apply (sl2F5_unique_involution_iff (ψ s1)).mp
    refine ⟨?_, by rw [← map_pow, hs_props.2.1, map_one]⟩
    intro h1
    exact hs_props.1 (hψ_inj (h1.trans (map_one ψ).symm))
  have hψ2 : ψ s2 = -1 := by
    apply (sl2F5_unique_involution_iff (ψ s2)).mp
    refine ⟨?_, by rw [← map_pow, hs_props.2.2.2.1, map_one]⟩
    intro h1
    exact hs_props.2.2.1 (hψ_inj (h1.trans (map_one ψ).symm))
  exact hs_props.2.2.2.2 (hψ_inj (hψ1.trans hψ2.symm))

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

end SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
