import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters.SL2F5NineConjugacyClassesPerfectionAndNonsimplicity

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
@[ext]
structure ZPhi where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace ZPhi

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

private theorem conjPhi_involutive (z : ZPhi) : conjPhi (conjPhi z) = z := by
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
