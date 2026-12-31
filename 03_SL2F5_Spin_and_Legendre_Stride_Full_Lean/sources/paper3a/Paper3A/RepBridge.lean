module

public import Paper3A.RepCheck
public import Mathlib.RepresentationTheory.Character

@[expose] public section


/-!
# `IsGenuine` is "character of an actual representation"

We realize each of the nine table rows `chi i` as the character of an explicit matrix
representation of `G120` over `ℂ`:

* `U`  : `g ↦ ½ M(q(g))`, `M(a + b i + c j + d k) = [[a + b i, c + d i], [-c + d i, a - b i]]`,
  with `q : G120 → 2I ⊂ ℍ` checked in `RepCheck` (row 5);
* `U'` : the same with the Galois conjugation `√5 ↦ -√5` (row 6);
* `Sym² U`, `Sym³ U`, `Sym⁴ U`, `Sym² U'` (rows 1, 7, 4, 2), via explicit symmetric power matrices;
* `U ⊗ U'`, `U' ⊗ Sym² U` (rows 3, 8), via Kronecker products; the trivial representation (row 0).

Then, with Mathlib's `FDRep.scalar_product_char_eq_finrank_equivariant` and the column
orthogonality of the imported table, every character of a finite-dimensional complex
representation is an `ℕ`-combination of the rows, and conversely (direct sums).  Result:

`isGenuine_iff_rep : IsGenuine f ↔ ∃ V : FDRep ℂ G120, V.character = f`.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
open Finset

/-! ## 1. Group-level consequences of the kernel checks -/

theorem ofFin_toFin (g : G120) : sl2F5OfFin120 (fin120OfSL2F5 g) = g :=
  sl2F5EquivFin120.apply_symm_apply g

theorem qG_right (g : G120) (b : Bool) : dblQ (qG (g * gen b)) = ham (qG g) (qG (gen b)) := by
  have h := check_right (fin120OfSL2F5 g) b
  rw [ofFin_toFin] at h
  exact h

theorem qnorm_qG (g : G120) : qnorm (qG g) = 4 := check_norm (fin120OfSL2F5 g)

theorem qG_trace (g : G120) : (qG g).a = charSL2F5 5 g := by
  have h := check_trace (fin120OfSL2F5 g)
  rw [ofFin_toFin] at h
  exact h

/-- A map out of `G120` that is multiplicative on the right by the generators is a hom. -/
theorem mul_of_gens {M : Type*} [Monoid M] (F : G120 → M) (h1 : F 1 = 1)
    (hg : ∀ g b, F (g * gen b) = F g * F (gen b)) : ∀ g h, F (g * h) = F g * F h := by
  have hw : ∀ (w : List Bool) (g : G120), F (g * wordProd w) = F g * F (wordProd w) := by
    intro w
    induction w with
    | nil => intro g; simp [wordProd, h1]
    | cons b w ih =>
      intro g
      have e1 : F (wordProd w * gen b) = F (wordProd w) * F (gen b) := hg _ b
      simp only [wordProd]
      rw [← mul_assoc, hg, ih, e1, mul_assoc]
  intro g h
  have hh : h = wordProd (wordData.getD (fin120OfSL2F5 h).val []) := by
    rw [check_words, ofFin_toFin]
  rw [hh]
  exact hw _ g

/-! ## 2. The quaternion representation -/

noncomputable def Umat (p : Quat ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p.a + p.b * Complex.I, p.c + p.d * Complex.I; -p.c + p.d * Complex.I, p.a - p.b * Complex.I]

theorem Umat_ham (p q : Quat ℂ) : Umat (ham p q) = Umat p * Umat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Umat, ham, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

theorem Umat_dbl (p : Quat ℂ) : Umat (dblQ p) = (2 : ℂ) • Umat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Umat, dblQ] <;> ring

noncomputable def Ufun (ψ : ZPhi →+* ℂ) (g : G120) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • Umat ((qG g).map ψ)

theorem Ufun_one (ψ : ZPhi →+* ℂ) : Ufun ψ 1 = 1 := by
  have h2 : ψ 2 = 2 := by
    rw [show (2 : ZPhi) = 1 + 1 by decide, map_add, map_one]; norm_num
  unfold Ufun
  rw [check_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Umat, Quat.map, h2]

theorem Ufun_gen (ψ : ZPhi →+* ℂ) (g : G120) (b : Bool) :
    Ufun ψ (g * gen b) = Ufun ψ g * Ufun ψ (gen b) := by
  have h := congrArg (fun p => Umat (p.map ψ)) (qG_right g b)
  simp only [dblQ_map, ham_map, Umat_dbl, Umat_ham] at h
  unfold Ufun
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← h, smul_smul]
  congr 1
  norm_num

/-- `g ↦ ½ M(ψ(q(g)))` as a monoid hom `G120 →* M₂(ℂ)`. -/
noncomputable def Uhom (ψ : ZPhi →+* ℂ) : G120 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := Ufun ψ
  map_one' := Ufun_one ψ
  map_mul' := mul_of_gens (Ufun ψ) (Ufun_one ψ) (Ufun_gen ψ)

theorem Uhom_apply (ψ : ZPhi →+* ℂ) (g : G120) : Uhom ψ g = Ufun ψ g := rfl

theorem Uhom_trace (ψ : ZPhi →+* ℂ) (g : G120) : (Uhom ψ g).trace = ψ (qG g).a := by
  rw [Uhom_apply]
  simp [Ufun, Umat, Matrix.trace_fin_two, Quat.map]
  ring

theorem Uhom_det (ψ : ZPhi →+* ℂ) (g : G120) : (Uhom ψ g).det = 1 := by
  have hn := qnorm_map ψ (qG g)
  rw [qnorm_qG] at hn
  simp only [qnorm, Quat.map, map_ofNat] at hn
  rw [Uhom_apply]
  simp [Ufun, Umat, Matrix.det_fin_two, Quat.map]
  linear_combination (-(1 / 4 : ℂ)) * hn -
    (1 / 4 : ℂ) * (ψ (qG g).b ^ 2 + ψ (qG g).d ^ 2) * Complex.I_mul_I

/-! ## 3. Symmetric powers and Kronecker products of matrix representations -/

def sym2Of {R : Type} [CommRing R] (a b c d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a ^ 2, a * b, b ^ 2;
    2 * a * c, a * d + b * c, 2 * b * d;
    c ^ 2, c * d, d ^ 2]

def sym3Of {R : Type} [CommRing R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a ^ 3, a ^ 2 * b, a * b ^ 2, b ^ 3;
    3 * a ^ 2 * c, a ^ 2 * d + 2 * a * b * c, 2 * a * b * d + b ^ 2 * c, 3 * b ^ 2 * d;
    3 * a * c ^ 2, 2 * a * c * d + b * c ^ 2, a * d ^ 2 + 2 * b * c * d, 3 * b * d ^ 2;
    c ^ 3, c ^ 2 * d, c * d ^ 2, d ^ 3]

def sym4Of {R : Type} [CommRing R] (a b c d : R) : Matrix (Fin 5) (Fin 5) R :=
  !![a ^ 4, a ^ 3 * b, a ^ 2 * b ^ 2, a * b ^ 3, b ^ 4;
    4 * a ^ 3 * c, a ^ 3 * d + 3 * a ^ 2 * b * c, 2 * a ^ 2 * b * d + 2 * a * b ^ 2 * c,
      3 * a * b ^ 2 * d + b ^ 3 * c, 4 * b ^ 3 * d;
    6 * a ^ 2 * c ^ 2, 3 * a ^ 2 * c * d + 3 * a * b * c ^ 2,
      a ^ 2 * d ^ 2 + 4 * a * b * c * d + b ^ 2 * c ^ 2, 3 * a * b * d ^ 2 + 3 * b ^ 2 * c * d,
      6 * b ^ 2 * d ^ 2;
    4 * a * c ^ 3, 3 * a * c ^ 2 * d + b * c ^ 3, 2 * a * c * d ^ 2 + 2 * b * c ^ 2 * d,
      a * d ^ 3 + 3 * b * c * d ^ 2, 4 * b * d ^ 3;
    c ^ 4, c ^ 3 * d, c ^ 2 * d ^ 2, c * d ^ 3, d ^ 4]

def sym2M (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  sym2Of (M 0 0) (M 0 1) (M 1 0) (M 1 1)

def sym3M (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  sym3Of (M 0 0) (M 0 1) (M 1 0) (M 1 1)

def sym4M (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  sym4Of (M 0 0) (M 0 1) (M 1 0) (M 1 1)

theorem sym2M_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : sym2M (M * N) = sym2M M * sym2M N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2M, sym2Of, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem sym3M_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : sym3M (M * N) = sym3M M * sym3M N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3M, sym3Of, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem sym4M_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : sym4M (M * N) = sym4M M * sym4M N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym4M, sym4Of, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem sym2M_one : sym2M 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2M, sym2Of]

theorem sym3M_one : sym3M 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym3M, sym3Of]

theorem sym4M_one : sym4M 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym4M, sym4Of]

theorem sym2M_trace (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (sym2M M).trace = M.trace ^ 2 - M.det := by
  simp [sym2M, sym2Of, Matrix.trace, Fin.sum_univ_succ, Matrix.det_fin_two]
  ring

theorem sym3M_trace (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (sym3M M).trace = M.trace ^ 3 - 2 * M.trace * M.det := by
  simp [sym3M, sym3Of, Matrix.trace, Fin.sum_univ_succ, Matrix.det_fin_two]
  ring

theorem sym4M_trace (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (sym4M M).trace = M.trace ^ 4 - 3 * M.trace ^ 2 * M.det + M.det ^ 2 := by
  simp [sym4M, sym4Of, Matrix.trace, Fin.sum_univ_succ, Matrix.det_fin_two]
  ring

def sym2Hom : Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin 3) (Fin 3) ℂ := ⟨⟨sym2M, sym2M_one⟩, sym2M_mul⟩
def sym3Hom : Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin 4) (Fin 4) ℂ := ⟨⟨sym3M, sym3M_one⟩, sym3M_mul⟩
def sym4Hom : Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin 5) (Fin 5) ℂ := ⟨⟨sym4M, sym4M_one⟩, sym4M_mul⟩

/-- Kronecker (tensor) product of two matrix representations. -/
noncomputable def kronHom {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ρ : G120 →* Matrix ι ι ℂ) (σ : G120 →* Matrix κ κ ℂ) : G120 →* Matrix (ι × κ) (ι × κ) ℂ where
  toFun g := Matrix.kronecker (ρ g) (σ g)
  map_one' := by simp only [map_one]; exact Matrix.one_kronecker_one
  map_mul' g h := by simp only [map_mul]; exact Matrix.mul_kronecker_mul _ _ _ _

theorem kronHom_trace {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ρ : G120 →* Matrix ι ι ℂ) (σ : G120 →* Matrix κ κ ℂ) (g : G120) :
    (kronHom ρ σ g).trace = (ρ g).trace * (σ g).trace :=
  Matrix.trace_kronecker _ _

/-! ## 4. Matrix characters and their closure under sums -/

/-- A finite-dimensional matrix representation of `G120` over `ℂ`. -/
structure MatRep where
  ι : Type
  [instF : Fintype ι]
  [instD : DecidableEq ι]
  ρ : G120 →* Matrix ι ι ℂ

attribute [instance] MatRep.instF MatRep.instD

def IsMatChar (f : G120 → ℂ) : Prop := ∃ R : MatRep, ∀ g, f g = (R.ρ g).trace

theorem IsMatChar.zero : IsMatChar (fun _ => 0) :=
  ⟨⟨Empty, 1⟩, fun g => by simp [Matrix.trace]⟩

noncomputable def addHom (R S : MatRep) : G120 →* Matrix (R.ι ⊕ S.ι) (R.ι ⊕ S.ι) ℂ where
  toFun g := Matrix.fromBlocks (R.ρ g) 0 0 (S.ρ g)
  map_one' := by simp only [map_one]; exact Matrix.fromBlocks_one
  map_mul' g h := by simp [Matrix.fromBlocks_multiply]

theorem IsMatChar.add {f h : G120 → ℂ} (hf : IsMatChar f) (hh : IsMatChar h) :
    IsMatChar (fun g => f g + h g) := by
  obtain ⟨R, hR⟩ := hf
  obtain ⟨S, hS⟩ := hh
  refine ⟨⟨R.ι ⊕ S.ι, addHom R S⟩, fun g => ?_⟩
  show f g + h g = (Matrix.fromBlocks (R.ρ g) 0 0 (S.ρ g)).trace
  simp [Matrix.trace, Fintype.sum_sum_type, hR g, hS g]

theorem IsMatChar.congr {f h : G120 → ℂ} (hf : IsMatChar f) (e : ∀ g, f g = h g) :
    IsMatChar h := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨R, fun g => (e g).symm.trans (hR g)⟩

theorem IsMatChar.nsmul {f : G120 → ℂ} (hf : IsMatChar f) (n : ℕ) :
    IsMatChar (fun g => (n : ℂ) * f g) := by
  induction n with
  | zero => exact IsMatChar.zero.congr (fun g => by simp)
  | succ n ih => exact (ih.add hf).congr (fun g => by push_cast; ring)

theorem IsMatChar.sum (s : Finset (Fin 9)) (F : Fin 9 → G120 → ℂ) (hF : ∀ i, IsMatChar (F i)) :
    IsMatChar (fun g => ∑ i ∈ s, F i g) := by
  induction s using Finset.induction_on with
  | empty => exact IsMatChar.zero.congr (fun g => by simp)
  | insert a s ha ih =>
    exact ((hF a).add ih).congr (fun g => by rw [Finset.sum_insert ha])

/-! ## 5. The nine rows are matrix characters -/

noncomputable def psiC : ZPhi →+* ℂ := zphiToC
noncomputable def psiC' : ZPhi →+* ℂ := zphiToC.comp conjPhiRingEquiv.toRingHom

theorem psiC'_apply (z : ZPhi) : psiC' z = zphiToC (conjPhi z) := rfl

theorem chi5_eq (g : G120) : (Uhom psiC g).trace = chi 5 g := by
  rw [Uhom_trace, qG_trace]; rfl

theorem chi6_eq (g : G120) : (Uhom psiC' g).trace = chi 6 g := by
  rw [Uhom_trace, qG_trace, psiC'_apply, ← (sl2_f5_spinor_symmetric_powers_and_tensor_product_decompositions g).2.2.2.2.2.2.2.2]; rfl

theorem chi1_eq (g : G120) : chi 1 g = chi 5 g ^ 2 - 1 := by
  have h : charSL2F5 1 g = charSL2F5 5 g * charSL2F5 5 g - 1 := by
    rw [← (sl2_f5_spinor_symmetric_powers_and_tensor_product_decompositions g).2.2.1]; rfl
  simp only [chi, h, map_sub, map_mul, map_one]
  ring

theorem chi7_eq (g : G120) : chi 7 g = chi 5 g ^ 3 - 2 * chi 5 g := by
  have h : charSL2F5 7 g =
      charSL2F5 5 g * (charSL2F5 5 g * charSL2F5 5 g - 1) - charSL2F5 5 g := by
    rw [← (sl2_f5_spinor_symmetric_powers_and_tensor_product_decompositions g).2.2.2.1]; rfl
  simp only [chi, h, map_sub, map_mul, map_one]
  ring

theorem chi4_eq (g : G120) : chi 4 g = chi 5 g ^ 4 - 3 * chi 5 g ^ 2 + 1 := by
  have h : charSL2F5 4 g =
      charSL2F5 5 g * (charSL2F5 5 g * (charSL2F5 5 g * charSL2F5 5 g - 1) - charSL2F5 5 g) -
        (charSL2F5 5 g * charSL2F5 5 g - 1) := by
    rw [← (sl2_f5_spinor_symmetric_powers_and_tensor_product_decompositions g).2.2.2.2.1]; rfl
  simp only [chi, h, map_sub, map_mul, map_one]
  ring

theorem table_row2 : ∀ c : Fin 9,
    charTableSL2F5 2 c = charTableSL2F5 6 c * charTableSL2F5 6 c - 1 := by decide +kernel

theorem table_row8 : ∀ c : Fin 9,
    charTableSL2F5 8 c = charTableSL2F5 6 c * charTableSL2F5 1 c := by decide +kernel

theorem table_row0 : ∀ c : Fin 9, charTableSL2F5 0 c = 1 := by decide +kernel

theorem chi2_eq (g : G120) : chi 2 g = chi 6 g ^ 2 - 1 := by
  have h : charSL2F5 2 g = charSL2F5 6 g * charSL2F5 6 g - 1 := table_row2 _
  simp only [chi, h, map_sub, map_mul, map_one]
  ring

theorem chi8_eq (g : G120) : chi 8 g = chi 6 g * chi 1 g := by
  have h : charSL2F5 8 g = charSL2F5 6 g * charSL2F5 1 g := table_row8 _
  simp only [chi, h, map_mul]

theorem chi3_eq (g : G120) : chi 3 g = chi 5 g * chi 6 g := by
  unfold chi
  rw [← (sl2_f5_spinor_symmetric_powers_and_tensor_product_decompositions g).2.2.2.2.2.2.2.1, map_mul]

theorem chi0_eq (g : G120) : chi 0 g = 1 := by
  have h : charSL2F5 0 g = 1 := table_row0 _
  simp only [chi, h, map_one]

theorem mc0 : IsMatChar (chi 0) := ⟨⟨Fin 1, 1⟩, fun g => by simp [chi0_eq]⟩

theorem mc1 : IsMatChar (chi 1) := by
  refine ⟨⟨Fin 3, sym2Hom.comp (Uhom psiC)⟩, fun g => ?_⟩
  show _ = (sym2M (Uhom psiC g)).trace
  rw [sym2M_trace, Uhom_det, chi5_eq, chi1_eq]

theorem mc2 : IsMatChar (chi 2) := by
  refine ⟨⟨Fin 3, sym2Hom.comp (Uhom psiC')⟩, fun g => ?_⟩
  show _ = (sym2M (Uhom psiC' g)).trace
  rw [sym2M_trace, Uhom_det, chi6_eq, chi2_eq]

theorem mc3 : IsMatChar (chi 3) := by
  refine ⟨⟨Fin 2 × Fin 2, kronHom (Uhom psiC) (Uhom psiC')⟩, fun g => ?_⟩
  show _ = (kronHom (Uhom psiC) (Uhom psiC') g).trace
  rw [kronHom_trace, chi5_eq, chi6_eq]
  exact chi3_eq g

theorem mc4 : IsMatChar (chi 4) := by
  refine ⟨⟨Fin 5, sym4Hom.comp (Uhom psiC)⟩, fun g => ?_⟩
  show _ = (sym4M (Uhom psiC g)).trace
  rw [sym4M_trace, Uhom_det, chi5_eq, chi4_eq]
  ring

theorem mc5 : IsMatChar (chi 5) := ⟨⟨Fin 2, Uhom psiC⟩, fun g => (chi5_eq g).symm⟩

theorem mc6 : IsMatChar (chi 6) := ⟨⟨Fin 2, Uhom psiC'⟩, fun g => (chi6_eq g).symm⟩

theorem mc7 : IsMatChar (chi 7) := by
  refine ⟨⟨Fin 4, sym3Hom.comp (Uhom psiC)⟩, fun g => ?_⟩
  show _ = (sym3M (Uhom psiC g)).trace
  rw [sym3M_trace, Uhom_det, chi5_eq, chi7_eq]
  ring

theorem mc8 : IsMatChar (chi 8) := by
  refine ⟨⟨Fin 2 × Fin 3, kronHom (Uhom psiC') (sym2Hom.comp (Uhom psiC))⟩, fun g => ?_⟩
  show _ = (kronHom (Uhom psiC') (sym2Hom.comp (Uhom psiC)) g).trace
  rw [kronHom_trace, chi6_eq]
  show _ = chi 6 g * (sym2M (Uhom psiC g)).trace
  rw [sym2M_trace, Uhom_det, chi5_eq, chi8_eq, chi1_eq]

theorem chi_matChar : ∀ i : Fin 9, IsMatChar (chi i) := by
  intro i
  fin_cases i
  exacts [mc0, mc1, mc2, mc3, mc4, mc5, mc6, mc7, mc8]

/-! ## 6. From matrix representations to `FDRep` -/

noncomputable def toRep {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G120 →* Matrix ι ι ℂ) :
    Representation ℂ G120 (ι → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] _).toRingEquiv.toMonoidHom.comp ρ

noncomputable def toFD (R : MatRep) : FDRep ℂ G120 := FDRep.of (toRep R.ρ)

theorem toFD_char (R : MatRep) (g : G120) : (toFD R).character g = (R.ρ g).trace := by
  show LinearMap.trace ℂ (R.ι → ℂ) (toRep R.ρ g) = _
  exact Matrix.trace_toLin'_eq (R.ρ g)

theorem IsMatChar.rep {f : G120 → ℂ} (hf : IsMatChar f) : ∃ V : FDRep ℂ G120, V.character = f := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨toFD R, funext fun g => (toFD_char R g).trans (hR g).symm⟩

/-- The representation realizing row `i`. -/
noncomputable def Wrep (i : Fin 9) : FDRep ℂ G120 := toFD (Classical.choose (chi_matChar i))

theorem Wrep_char (i : Fin 9) (g : G120) : (Wrep i).character g = chi i g :=
  (toFD_char _ g).trans (Classical.choose_spec (chi_matChar i) g).symm

/-! ## 7. The bridge -/

theorem card_G120 : Nat.card G120 = 120 := by
  rw [Nat.card_eq_fintype_card]
  exact sl2_f5_card_120_and_fin120_equivalence.1

theorem isGenuine_matChar {f : G120 → ℂ} (hf : IsGenuine f) : IsMatChar f := by
  obtain ⟨n, hn⟩ := hf
  have h := IsMatChar.sum Finset.univ (fun i g => (n i : ℂ) * chi i g)
    (fun i => (chi_matChar i).nsmul (n i))
  exact h.congr (fun g => (hn g).symm)

theorem col_orth_C (g h : G120) :
    ∑ i, chi i h⁻¹ * chi i g =
      if sl2F5ClassIdx g = sl2F5ClassIdx h then
        ((sl2F5CentralizerOrder (sl2F5ClassIdx g) : ℕ) : ℂ) else 0 := by
  have h3 := sl2_f5_character_table_complete_column_orthogonality.2.2 g h
  have h2 := sl2_f5_character_table_complete_column_orthogonality.2.1 g
  rw [h2] at h3
  have := congrArg zphiToC h3
  rw [map_sum] at this
  simp only [map_mul] at this
  rw [show (∑ i, chi i h⁻¹ * chi i g) = ∑ i, zphiToC (charSL2F5 i g) * zphiToC (charSL2F5 i h⁻¹)
    from Finset.sum_congr rfl (fun i _ => by simp only [chi]; ring)]
  rw [this]
  split_ifs <;> simp

theorem char_expand (V : FDRep ℂ G120) (g : G120) :
    V.character g = ∑ i, ((Module.finrank ℂ (Wrep i ⟶ V) : ℕ) : ℂ) * chi i g := by
  have : Invertible ((Nat.card G120 : ℂ)) := invertibleOfNonzero (by rw [card_G120]; norm_num)
  have hsp : ∀ i, ((Module.finrank ℂ (Wrep i ⟶ V) : ℕ) : ℂ) =
      (120 : ℂ)⁻¹ * ∑ h, V.character h * chi i h⁻¹ := by
    intro i
    rw [← FDRep.scalar_product_char_eq_finrank_equivariant (Wrep i) V, card_G120]
    simp only [Wrep_char]
    norm_num
  simp only [hsp]
  have swap : ∑ i, ((120 : ℂ)⁻¹ * ∑ h, V.character h * chi i h⁻¹) * chi i g =
      (120 : ℂ)⁻¹ * ∑ h, V.character h * ∑ i, chi i h⁻¹ * chi i g := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [swap]
  simp only [col_orth_C, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hconst : ∀ h ∈ Finset.univ.filter (fun h => sl2F5ClassIdx g = sl2F5ClassIdx h),
      V.character h * ((sl2F5CentralizerOrder (sl2F5ClassIdx g) : ℕ) : ℂ) =
        V.character g * ((sl2F5CentralizerOrder (sl2F5ClassIdx g) : ℕ) : ℂ) := by
    intro h hh
    have hc := (Finset.mem_filter.mp hh).2
    have hconj := (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.1 g h).2 hc
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    rw [FDRep.char_conj]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfil : (Finset.univ.filter (fun h => sl2F5ClassIdx g = sl2F5ClassIdx h)) =
      sl2F5ClassFinset (sl2F5ClassIdx g) := by
    unfold sl2F5ClassFinset
    exact Finset.filter_congr (fun h _ => eq_comm)
  rw [hfil, sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.2.2.2.1]
  have h120 : ((sl2F5ClassSize (sl2F5ClassIdx g) : ℕ) : ℂ) *
      ((sl2F5CentralizerOrder (sl2F5ClassIdx g) : ℕ) : ℂ) = 120 := by
    exact_mod_cast sl2_f5_character_table_complete_column_orthogonality.1 (sl2F5ClassIdx g)
  rw [show ((sl2F5ClassSize (sl2F5ClassIdx g) : ℕ) : ℂ) *
      (V.character g * ((sl2F5CentralizerOrder (sl2F5ClassIdx g) : ℕ) : ℂ)) =
      (((sl2F5ClassSize (sl2F5ClassIdx g) : ℕ) : ℂ) *
        ((sl2F5CentralizerOrder (sl2F5ClassIdx g) : ℕ) : ℂ)) * V.character g by ring, h120]
  rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

/-- **Bridge.** A class function on `G120` is an `ℕ`-combination of the nine table rows iff it is
the character of an actual finite-dimensional complex representation of `G120`. -/
theorem isGenuine_iff_rep (f : G120 → ℂ) : IsGenuine f ↔ ∃ V : FDRep ℂ G120, V.character = f := by
  constructor
  · intro hf
    exact (isGenuine_matChar hf).rep
  · rintro ⟨V, rfl⟩
    exact ⟨fun i => Module.finrank ℂ (Wrep i ⟶ V), char_expand V⟩

/-- The nine rows are characters of actual representations (`Wrep i`). -/
theorem chi_is_rep_char (i : Fin 9) : (Wrep i).character = chi i := funext (Wrep_char i)

end Paper3A
