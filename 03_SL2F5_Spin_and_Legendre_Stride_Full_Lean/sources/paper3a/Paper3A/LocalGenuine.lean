module

public import Paper3A.LocCheck

@[expose] public section


/-!
# Local genuineness of spin characters of `SL₂(𝔽₅)` ⟺ the restriction cone

`LocallyGenuine f` : on every proper subgroup `H`, `f|_H` is the character of an actual
finite-dimensional complex representation of `H` (Mathlib `FDRep ℂ H`).

Main result: `locallyGenuine_iff_cone : LocallyGenuine (spinChar a b c d) ↔ LocCone a b c d`.

* `(⇒)` : with `N = N_G(⟨x5⟩) ≅ 2.D10` and `T = N_G(Q8) ≅ 2.A4`, the five inequalities are the
  multiplicities `⟨X|_N, U⟩ = a+c+d`, `⟨X|_N, U'⟩ = b+c+d`, `⟨X|_N, L⟩ = 2d`, `⟨X|_T, U⟩ = a+b+d`,
  `⟨X|_T, W⟩ = 2(c+d)`, each equal to `dim Hom` by `FDRep.scalar_product_char_eq_finrank_equivariant`.
* `(⇐)` : let `H` be proper.  If `H` has no element of order 5 or 10, then on its classes
  `X = (a+b+d) U + (c+d) W`, a restriction of an actual representation of `G`.  Otherwise a
  Sylow-type argument (kernel certificates `cert1`, `certB`, `certQ`) conjugates `H` into `N`, and
  `X|_N = (a+c+d) U + (b+c+d) U' + d L` with the explicit integer representation `L` of `N`.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
open Finset

/-- Local genuineness: the restriction to every proper subgroup is the character of an actual
finite-dimensional complex representation. -/
def LocallyGenuine (f : G120 → ℂ) : Prop :=
  ∀ H : Subgroup G120, H ≠ ⊤ → ∃ V : FDRep ℂ H, ∀ h : H, V.character h = f h

/-! ## 0. Group-level facts -/

theorem ix_of (k : Fin 120) : ix (sl2F5OfFin120 k) = k := sl2F5EquivFin120.symm_apply_apply k

theorem of_ix (g : G120) : sl2F5OfFin120 (ix g) = g := ofFin_toFin g

theorem classIdx_eq (g : G120) : sl2F5ClassIdx g = clsTab (ix g) := by
  have h := cls_tab (ix g)
  rwa [of_ix] at h

theorem inv_eq_pow119 (g : G120) : g⁻¹ = g ^ 119 := by
  have h120 : g ^ 120 = 1 := by
    have h := pow_card_eq_one (x := g)
    rwa [sl2_f5_card_120_and_fin120_equivalence.1] at h
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ]
  exact h120

theorem classIdx_inv (g : G120) : sl2F5ClassIdx g⁻¹ = sl2F5ClassIdx g := by
  rw [inv_eq_pow119, classIdx_pow, powClass_119]

theorem classIdx_conj (g h : G120) : sl2F5ClassIdx (g⁻¹ * h * g) = sl2F5ClassIdx h := by
  symm
  apply (sl2_f5_nine_conjugacy_classes_trace_and_quadratic_split.1 h _).1
  exact isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]⟩

theorem classFn_inv (F : Fin 9 → ZPhi) (g : G120) : classFn F g⁻¹ = classFn F g := by
  unfold classFn
  rw [classIdx_inv]

theorem classFn_conj (F : Fin 9 → ZPhi) (g h : G120) : classFn F (g⁻¹ * h * g) = classFn F h := by
  unfold classFn
  rw [classIdx_conj]

theorem chi_mul_classFn (i : Fin 9) (F : Fin 9 → ZPhi) (g : G120) :
    chi i g * classFn F g = classFn (fun c => charTableSL2F5 i c * F c) g := by
  rw [chi_eq_classFn]
  unfold classFn
  rw [map_mul]

theorem zphiToC_mk (z : ℤ) : zphiToC ⟨z, 0⟩ = (z : ℂ) := by
  rw [zphiToC_apply]
  simp

theorem natCast_toNat {z : ℤ} (h : 0 ≤ z) : ((z.toNat : ℕ) : ℂ) = (z : ℂ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]

/-! ## 1. Words and subgroups given by masks -/

theorem evalW_mem {H : Subgroup G120} {a b : G120} (ha : a ∈ H) (hb : b ∈ H) :
    ∀ w : List Bool, evalW a b w ∈ H
  | [] => H.one_mem
  | l :: w => H.mul_mem (evalW_mem ha hb w) (by cases l <;> simpa)

theorem evalW_conj (g a b : G120) :
    ∀ w : List Bool, g * evalW a b w * g⁻¹ = evalW (g * a * g⁻¹) (g * b * g⁻¹) w
  | [] => by simp [evalW]
  | l :: w => by
    have ih := evalW_conj g a b w
    simp only [evalW]
    rw [← ih]
    cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> group

section Mask

variable (m : Fin 120 → Bool) (a b : G120) (wd : Fin 120 → List Bool)

theorem mask_mul_word
    (hr : ∀ k : Fin 120, m k = true →
      m (ix (sl2F5OfFin120 k * a)) = true ∧ m (ix (sl2F5OfFin120 k * b)) = true) :
    ∀ (w : List Bool) (x : G120), m (ix x) = true → m (ix (x * evalW a b w)) = true
  | [], x, hx => by simpa [evalW] using hx
  | l :: w, x, hx => by
    have ih := mask_mul_word hr w x hx
    have hs := hr (ix (x * evalW a b w)) ih
    rw [of_ix] at hs
    show m (ix (x * (evalW a b w * (if l then b else a)))) = true
    rw [← mul_assoc]
    cases l
    · simpa using hs.1
    · simpa using hs.2

theorem mask_mul
    (hr : ∀ k : Fin 120, m k = true →
      m (ix (sl2F5OfFin120 k * a)) = true ∧ m (ix (sl2F5OfFin120 k * b)) = true)
    (hw : ∀ k : Fin 120, m k = true → evalW a b (wd k) = sl2F5OfFin120 k)
    {x y : G120} (hx : m (ix x) = true) (hy : m (ix y) = true) : m (ix (x * y)) = true := by
  have hy' := hw (ix y) hy
  rw [of_ix] at hy'
  rw [← hy']
  exact mask_mul_word m a b hr _ x hx

theorem mask_pow (h1 : m (ix 1) = true)
    (hr : ∀ k : Fin 120, m k = true →
      m (ix (sl2F5OfFin120 k * a)) = true ∧ m (ix (sl2F5OfFin120 k * b)) = true)
    (hw : ∀ k : Fin 120, m k = true → evalW a b (wd k) = sl2F5OfFin120 k)
    {x : G120} (hx : m (ix x) = true) : ∀ n : ℕ, m (ix (x ^ n)) = true
  | 0 => by simpa using h1
  | n + 1 => by
    rw [pow_succ]
    exact mask_mul m a b wd hr hw (mask_pow h1 hr hw hx n) hx

/-- The subgroup `{g | m (ix g)}`, from closure data (right multiplication by two generators and a
word for every element); inverses come from `g⁻¹ = g ^ 119`. -/
def maskSub (h1 : m (ix 1) = true)
    (hr : ∀ k : Fin 120, m k = true →
      m (ix (sl2F5OfFin120 k * a)) = true ∧ m (ix (sl2F5OfFin120 k * b)) = true)
    (hw : ∀ k : Fin 120, m k = true → evalW a b (wd k) = sl2F5OfFin120 k) : Subgroup G120 where
  carrier := {g | m (ix g) = true}
  one_mem' := h1
  mul_mem' := fun hx hy => mask_mul m a b wd hr hw hx hy
  inv_mem' := fun {x} hx => by
    show m (ix x⁻¹) = true
    rw [inv_eq_pow119]
    exact mask_pow m a b wd h1 hr hw hx 119

end Mask

/-- `N = N_G(⟨x5⟩)`, order 20 (`2.D10`). -/
def Nsub : Subgroup G120 := maskSub memN x5 yN wdN N_one N_right N_words

/-- `T = N_G(Q8)`, order 24 (`2.A4`). -/
def Tsub : Subgroup G120 := maskSub memT aT bT wdT T_one T_right T_words

theorem mem_Nsub (g : G120) : g ∈ Nsub ↔ memN (ix g) = true := Iff.rfl

theorem mem_Tsub (g : G120) : g ∈ Tsub ↔ memT (ix g) = true := Iff.rfl

instance : DecidablePred (· ∈ Nsub) := fun g => decidable_of_iff _ (mem_Nsub g).symm

instance : DecidablePred (· ∈ Tsub) := fun g => decidable_of_iff _ (mem_Tsub g).symm

theorem Nsub_ne_top : Nsub ≠ ⊤ := by
  intro h
  have hm : sl2F5OfFin120 ⟨2, by decide⟩ ∈ Nsub := by rw [h]; exact Subgroup.mem_top _
  have h2 : memN (ix (sl2F5OfFin120 ⟨2, by decide⟩)) = true := hm
  rw [ix_of, N_wit] at h2
  exact Bool.false_ne_true h2

theorem Tsub_ne_top : Tsub ≠ ⊤ := by
  intro h
  have hm : sl2F5OfFin120 ⟨3, by decide⟩ ∈ Tsub := by rw [h]; exact Subgroup.mem_top _
  have h2 : memT (ix (sl2F5OfFin120 ⟨3, by decide⟩)) = true := hm
  rw [ix_of, T_wit] at h2
  exact Bool.false_ne_true h2

/-! ## 2. Class sums over a mask subgroup -/

theorem sum_sub_classFn (H : Subgroup G120) [DecidablePred (· ∈ H)] (m : Fin 120 → Bool)
    (hm : ∀ g, g ∈ H ↔ m (ix g) = true) (F : Fin 9 → ZPhi) :
    ∑ n : H, classFn F n = zphiToC (sumMask m F) := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (by simp) (fun g => classFn F g)]
  rw [Finset.sum_filter, ← Equiv.sum_comp sl2F5EquivFin120]
  unfold sumMask
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  show (if sl2F5OfFin120 k ∈ H then classFn F (sl2F5OfFin120 k) else 0) =
    zphiToC (if m k = true then F (clsTab k) else 0)
  by_cases h : m k = true
  · have hmem : sl2F5OfFin120 k ∈ H := (hm _).2 (by rw [ix_of]; exact h)
    simp only [hmem, h, ↓reduceIte, classFn, cls_tab]
  · have hmem : sl2F5OfFin120 k ∉ H := fun hh => h (by have := (hm _).1 hh; rwa [ix_of] at this)
    simp only [hmem, h, Bool.false_eq_true, ↓reduceIte, map_zero]

theorem sum_spin (H : Subgroup G120) [DecidablePred (· ∈ H)] (m : Fin 120 → Bool)
    (hm : ∀ g, g ∈ H ↔ m (ix g) = true) (F : Fin 9 → ZPhi) (a b c d : ℤ) :
    ∑ n : H, spinChar a b c d n * classFn F n =
      a * zphiToC (sumMask m (fun k => charTableSL2F5 5 k * F k)) +
      b * zphiToC (sumMask m (fun k => charTableSL2F5 6 k * F k)) +
      c * zphiToC (sumMask m (fun k => charTableSL2F5 7 k * F k)) +
      d * zphiToC (sumMask m (fun k => charTableSL2F5 8 k * F k)) := by
  simp only [spinChar, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    chi_mul_classFn]
  rw [sum_sub_classFn H m hm, sum_sub_classFn H m hm, sum_sub_classFn H m hm,
    sum_sub_classFn H m hm]

theorem card_sub (H : Subgroup G120) [DecidablePred (· ∈ H)] (m : Fin 120 → Bool)
    (hm : ∀ g, g ∈ H ↔ m (ix g) = true) :
    (Nat.card H : ℂ) = zphiToC (sumMask m (fun _ => 1)) := by
  rw [← sum_sub_classFn H m hm]
  simp only [classFn, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Nat.card_eq_fintype_card]

theorem card_Nsub : (Nat.card Nsub : ℂ) = 20 := by
  rw [card_sub Nsub memN mem_Nsub, sum_N_card, zphiToC_mk]
  norm_num

theorem card_Tsub : (Nat.card Tsub : ℂ) = 24 := by
  rw [card_sub Tsub memT mem_Tsub, sum_T_card, zphiToC_mk]
  norm_num

/-! ## 3. Matrix representations of an arbitrary group -/

/-- A finite-dimensional matrix representation of `K` over `ℂ`. -/
structure MatRepOn (K : Type) [Group K] where
  ι : Type
  [instF : Fintype ι]
  [instD : DecidableEq ι]
  ρ : K →* Matrix ι ι ℂ

attribute [instance] MatRepOn.instF MatRepOn.instD

def IsMatCharOn (K : Type) [Group K] (f : K → ℂ) : Prop :=
  ∃ R : MatRepOn K, ∀ k, f k = (R.ρ k).trace

section MatOn

variable {K : Type} [Group K]

theorem IsMatCharOn.zero : IsMatCharOn K (fun _ => 0) :=
  ⟨⟨Empty, 1⟩, fun k => by simp [Matrix.trace]⟩

noncomputable def addHomOn (R S : MatRepOn K) : K →* Matrix (R.ι ⊕ S.ι) (R.ι ⊕ S.ι) ℂ where
  toFun g := Matrix.fromBlocks (R.ρ g) 0 0 (S.ρ g)
  map_one' := by simp only [map_one]; exact Matrix.fromBlocks_one
  map_mul' g h := by simp [Matrix.fromBlocks_multiply]

theorem IsMatCharOn.add {f h : K → ℂ} (hf : IsMatCharOn K f) (hh : IsMatCharOn K h) :
    IsMatCharOn K (fun g => f g + h g) := by
  obtain ⟨R, hR⟩ := hf
  obtain ⟨S, hS⟩ := hh
  refine ⟨⟨R.ι ⊕ S.ι, addHomOn R S⟩, fun g => ?_⟩
  show f g + h g = (Matrix.fromBlocks (R.ρ g) 0 0 (S.ρ g)).trace
  simp [Matrix.trace, Fintype.sum_sum_type, hR g, hS g]

theorem IsMatCharOn.congr {f h : K → ℂ} (hf : IsMatCharOn K f) (e : ∀ g, f g = h g) :
    IsMatCharOn K h := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨R, fun g => (e g).symm.trans (hR g)⟩

theorem IsMatCharOn.nsmul {f : K → ℂ} (hf : IsMatCharOn K f) (n : ℕ) :
    IsMatCharOn K (fun g => (n : ℂ) * f g) := by
  induction n with
  | zero => exact IsMatCharOn.zero.congr (fun g => by simp)
  | succ n ih => exact (ih.add hf).congr (fun g => by push_cast; ring)

theorem IsMatCharOn.comp {K' : Type} [Group K'] {f : K → ℂ} (hf : IsMatCharOn K f)
    (φ : K' →* K) : IsMatCharOn K' (fun g => f (φ g)) := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨⟨R.ι, R.ρ.comp φ⟩, fun g => hR (φ g)⟩

theorem IsMatChar.on {f : G120 → ℂ} (hf : IsMatChar f) : IsMatCharOn G120 f := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨⟨R.ι, R.ρ⟩, hR⟩

noncomputable def toRepOn {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : K →* Matrix ι ι ℂ) :
    Representation ℂ K (ι → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] _).toRingEquiv.toMonoidHom.comp ρ

noncomputable def toFDOn (R : MatRepOn K) : FDRep ℂ K := FDRep.of (toRepOn R.ρ)

theorem toFDOn_char (R : MatRepOn K) (g : K) : (toFDOn R).character g = (R.ρ g).trace := by
  show LinearMap.trace ℂ (R.ι → ℂ) (toRepOn R.ρ g) = _
  exact Matrix.trace_toLin'_eq (R.ρ g)

theorem IsMatCharOn.rep {f : K → ℂ} (hf : IsMatCharOn K f) :
    ∃ V : FDRep ℂ K, ∀ g, V.character g = f g := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨toFDOn R, fun g => (toFDOn_char R g).trans (hR g).symm⟩

end MatOn

/-! ## 4. The representation `L` of `N` -/

def m2C (x : M2) : Matrix (Fin 2) (Fin 2) ℂ := !![(x.p : ℂ), x.q; x.r, x.s]

theorem m2C_mul (x y : M2) : m2C (m2mul x y) = m2C x * m2C y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m2C, m2mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem m2C_id : m2C ⟨1, 0, 0, 1⟩ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m2C]

theorem m2C_trace (x : M2) : (m2C x).trace = ((x.p + x.s : ℤ) : ℂ) := by
  simp [m2C, Matrix.trace_fin_two]

noncomputable def Lfun (g : G120) : Matrix (Fin 2) (Fin 2) ℂ := m2C (Ld (ix g))

theorem Lfun_one : Lfun 1 = 1 := by
  unfold Lfun
  rw [L_one, m2C_id]

theorem Lfun_right {y : G120} (hy : memN (ix y) = true) :
    Lfun (y * x5) = Lfun y * Lfun x5 ∧ Lfun (y * yN) = Lfun y * Lfun yN := by
  have h := L_right (ix y) hy
  rw [of_ix] at h
  unfold Lfun
  rw [h.1, h.2, m2C_mul, m2C_mul]
  exact ⟨rfl, rfl⟩

theorem Lfun_mul_word :
    ∀ (w : List Bool) (x : G120), memN (ix x) = true →
      Lfun (x * evalW x5 yN w) = Lfun x * Lfun (evalW x5 yN w)
  | [], x, _ => by simp [evalW, Lfun_one]
  | l :: w, x, hx => by
    have ih := Lfun_mul_word w x hx
    have hxw : memN (ix (x * evalW x5 yN w)) = true := mask_mul_word memN x5 yN N_right w x hx
    have hw1 : memN (ix (1 * evalW x5 yN w)) = true :=
      mask_mul_word memN x5 yN N_right w 1 N_one
    rw [one_mul] at hw1
    show Lfun (x * (evalW x5 yN w * (if l then yN else x5))) =
      Lfun x * Lfun (evalW x5 yN w * (if l then yN else x5))
    rw [← mul_assoc]
    cases l
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(Lfun_right hxw).1, ih, (Lfun_right hw1).1, mul_assoc]
    · simp only [↓reduceIte]
      rw [(Lfun_right hxw).2, ih, (Lfun_right hw1).2, mul_assoc]

theorem Lfun_mul {x y : G120} (hx : memN (ix x) = true) (hy : memN (ix y) = true) :
    Lfun (x * y) = Lfun x * Lfun y := by
  have hy' := N_words (ix y) hy
  rw [of_ix] at hy'
  rw [← hy']
  exact Lfun_mul_word _ x hx

/-- The `2`-dimensional representation `L` of `N` (`L|_{C10}` = twice the sign character). -/
noncomputable def Lhom : Nsub →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun n := Lfun n
  map_one' := Lfun_one
  map_mul' x y := Lfun_mul x.2 y.2

theorem class_N {n : G120} (hn : n ∈ Nsub) :
    (sl2F5ClassIdx n).val ≠ 3 ∧ (sl2F5ClassIdx n).val ≠ 4 := by
  rw [classIdx_eq]
  exact (L_trace (ix n) hn).2

theorem Lhom_trace (n : Nsub) : (Lhom n).trace = classFn LZ n := by
  show (m2C (Ld (ix (n : G120)))).trace = classFn LZ n
  rw [m2C_trace, (L_trace (ix (n : G120)) n.2).1, classFn, classIdx_eq, LZ, zphiToC_mk]

theorem L_matChar : IsMatCharOn Nsub (fun n => classFn LZ n) :=
  ⟨⟨Fin 2, Lhom⟩, fun n => (Lhom_trace n).symm⟩

theorem chi_matCharOn (H : Subgroup G120) (i : Fin 9) : IsMatCharOn H (fun h => chi i h) :=
  (chi_matChar i).on.comp H.subtype

/-! ## 5. Local genuineness ⇒ cone -/

/-- A multiplicity against an actual representation is a natural number. -/
theorem mult_nonneg (H : Subgroup G120) [DecidablePred (· ∈ H)] (card : ℂ) (hc : card ≠ 0)
    (hcard : (Nat.card H : ℂ) = card) (f : G120 → ℂ) (V : FDRep ℂ H)
    (hV : ∀ h : H, V.character h = f h) (ψ : H → ℂ) (hψ : IsMatCharOn H ψ)
    (hinv : ∀ h : H, ψ h⁻¹ = ψ h) (z : ℤ) (hsum : ∑ h : H, f h * ψ h = card * z) : 0 ≤ z := by
  obtain ⟨W, hW⟩ := hψ.rep
  have : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (by rw [hcard]; exact hc)
  have hfr := FDRep.scalar_product_char_eq_finrank_equivariant W V
  simp only [hV, hW, hinv] at hfr
  rw [hsum, hcard, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hfr
  have hz : z = (Module.finrank ℂ (W ⟶ V) : ℤ) := by exact_mod_cast hfr
  rw [hz]
  exact Int.natCast_nonneg _

theorem cone_of_locallyGenuine (a b c d : ℤ) (h : LocallyGenuine (spinChar a b c d)) :
    LocCone a b c d := by
  obtain ⟨VN, hVN⟩ := h Nsub Nsub_ne_top
  obtain ⟨VT, hVT⟩ := h Tsub Tsub_ne_top
  have hinvN : ∀ (F : Fin 9 → ZPhi) (n : Nsub), classFn F ((n⁻¹ : Nsub) : G120) = classFn F n :=
    fun F n => classFn_inv F n
  have hinvT : ∀ (F : Fin 9 → ZPhi) (n : Tsub), classFn F ((n⁻¹ : Tsub) : G120) = classFn F n :=
    fun F n => classFn_inv F n
  have sN := sum_spin Nsub memN mem_Nsub
  have sT := sum_spin Tsub memT mem_Tsub
  have hUN := sum_N_U
  have hU'N := sum_N_U'
  have hLN := sum_N_L
  have hUT := sum_T_U
  have hWT := sum_T_W
  unfold rw2 at hUN hU'N hUT hWT
  unfold rwL at hLN
  -- `0 ≤ d` from `L` on `N`
  have hd : 0 ≤ 2 * d := by
    refine mult_nonneg Nsub 20 (by norm_num) card_Nsub _ VN hVN _ L_matChar
      (fun n => hinvN LZ n) (2 * d) ?_
    rw [sN LZ a b c d, hLN.1, hLN.2.1, hLN.2.2.1, hLN.2.2.2]
    simp only [zphiToC_mk]
    push_cast
    ring
  -- `0 ≤ c + d` from `W` on `T`
  have hcd : 0 ≤ 2 * (c + d) := by
    refine mult_nonneg Tsub 24 (by norm_num) card_Tsub _ VT hVT _ (chi_matCharOn Tsub 7)
      (fun n => hinvT _ n) (2 * (c + d)) ?_
    have e := sT (charTableSL2F5 7) a b c d
    simp only [← chi_eq_classFn] at e
    rw [e, hWT.1, hWT.2.1, hWT.2.2.1, hWT.2.2.2]
    simp only [zphiToC_mk]
    push_cast
    ring
  -- `0 ≤ a + c + d` from `U` on `N`
  have hacd : 0 ≤ a + c + d := by
    refine mult_nonneg Nsub 20 (by norm_num) card_Nsub _ VN hVN _ (chi_matCharOn Nsub 5)
      (fun n => hinvN _ n) (a + c + d) ?_
    have e := sN (charTableSL2F5 5) a b c d
    simp only [← chi_eq_classFn] at e
    rw [e, hUN.1, hUN.2.1, hUN.2.2.1, hUN.2.2.2]
    simp only [zphiToC_mk]
    push_cast
    ring
  -- `0 ≤ b + c + d` from `U'` on `N`
  have hbcd : 0 ≤ b + c + d := by
    refine mult_nonneg Nsub 20 (by norm_num) card_Nsub _ VN hVN _ (chi_matCharOn Nsub 6)
      (fun n => hinvN _ n) (b + c + d) ?_
    have e := sN (charTableSL2F5 6) a b c d
    simp only [← chi_eq_classFn] at e
    rw [e, hU'N.1, hU'N.2.1, hU'N.2.2.1, hU'N.2.2.2]
    simp only [zphiToC_mk]
    push_cast
    ring
  -- `0 ≤ a + b + d` from `U` on `T`
  have habd : 0 ≤ a + b + d := by
    refine mult_nonneg Tsub 24 (by norm_num) card_Tsub _ VT hVT _ (chi_matCharOn Tsub 5)
      (fun n => hinvT _ n) (a + b + d) ?_
    have e := sT (charTableSL2F5 5) a b c d
    simp only [← chi_eq_classFn] at e
    rw [e, hUT.1, hUT.2.1, hUT.2.2.1, hUT.2.2.2]
    simp only [zphiToC_mk]
    push_cast
    ring
  exact ⟨by omega, by omega, hacd, hbcd, habd⟩

/-! ## 6. Cone ⇒ local genuineness -/

/-- Conjugation `h ↦ g⁻¹ h g` from `H` into `K`. -/
def conjHom (H K : Subgroup G120) (g : G120) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) : H →* K where
  toFun h := ⟨g⁻¹ * h * g, hg h h.2⟩
  map_one' := by
    apply Subtype.ext
    show g⁻¹ * (1 : G120) * g = 1
    group
  map_mul' x y := by
    apply Subtype.ext
    show g⁻¹ * ((x : G120) * (y : G120)) * g = (g⁻¹ * (x : G120) * g) * (g⁻¹ * (y : G120) * g)
    group

theorem wordProd_conj_mem (H : Subgroup G120) (g : G120)
    (hS : g * sl2F5GenS * g⁻¹ ∈ H) (hT : g * sl2F5GenT * g⁻¹ ∈ H) :
    ∀ w : List Bool, g * wordProd w * g⁻¹ ∈ H
  | [] => by simp [wordProd]
  | b :: w => by
    have e : g * wordProd (b :: w) * g⁻¹ = (g * wordProd w * g⁻¹) * (g * gen b * g⁻¹) := by
      simp only [wordProd]
      group
    rw [e]
    refine H.mul_mem (wordProd_conj_mem H g hS hT w) ?_
    cases b
    · exact hS
    · exact hT

/-- A proper subgroup containing an element of order 5 or 10 is conjugate into `N`. -/
theorem conj_into_N (H : Subgroup G120) (hH : H ≠ ⊤) (x : G120) (hx : x ∈ H)
    (h5 : 5 ≤ (sl2F5ClassIdx x).val) : ∃ g : G120, ∀ h ∈ H, g⁻¹ * h * g ∈ Nsub := by
  have hk5 : 5 ≤ (clsTab (ix x)).val := by rwa [← classIdx_eq]
  have hc := cert1 (ix x) hk5
  rw [of_ix] at hc
  set g := el (cg (ix x)) with hgdef
  have hgx : g * x5 * g⁻¹ ∈ H := by
    rw [hc, mul_inv_cancel_right]
    exact Subgroup.pow_mem H hx _
  refine ⟨g, fun h hh => ?_⟩
  by_contra hy
  have hyN : memN (ix (g⁻¹ * h * g)) = false := Bool.eq_false_iff.mpr hy
  obtain ⟨hq, hyq⟩ := certB (ix (g⁻¹ * h * g)) hyN
  rw [of_ix] at hyq
  set kq : Fin 120 := ⟨qConj (ix (g⁻¹ * h * g)) % 120, Nat.mod_lt _ (by decide)⟩ with hkq
  have hel : el (qConj (ix (g⁻¹ * h * g))) = sl2F5OfFin120 kq := rfl
  rw [hel] at hyq
  obtain ⟨hS, hT⟩ := certQ kq hq
  have hqH : g * sl2F5OfFin120 kq * g⁻¹ ∈ H := by
    have e : sl2F5OfFin120 kq = (g⁻¹ * h * g) * x5 * (g⁻¹ * h * g)⁻¹ := by
      rw [hyq, mul_inv_cancel_right]
    have e2 : g * sl2F5OfFin120 kq * g⁻¹ = h * (g * x5 * g⁻¹) * h⁻¹ := by
      rw [e]
      group
    rw [e2]
    exact H.mul_mem (H.mul_mem hh hgx) (H.inv_mem hh)
  have hSm : g * sl2F5GenS * g⁻¹ ∈ H := by
    rw [← hS, evalW_conj]
    exact evalW_mem hgx hqH _
  have hTm : g * sl2F5GenT * g⁻¹ ∈ H := by
    rw [← hT, evalW_conj]
    exact evalW_mem hgx hqH _
  apply hH
  rw [eq_top_iff]
  intro z _
  have e : g * (g⁻¹ * z * g) * g⁻¹ = z := by group
  rw [← e]
  have hw := check_words (ix (g⁻¹ * z * g))
  rw [of_ix] at hw
  rw [← hw]
  exact wordProd_conj_mem H g hSm hTm _

theorem chi6_low (g : G120) (hg : (sl2F5ClassIdx g).val ≤ 4) : chi 6 g = chi 5 g := by
  rw [chi_eq_classFn, chi_eq_classFn]
  unfold classFn
  rw [(row_low _ hg).1]

theorem chi8_low (g : G120) (hg : (sl2F5ClassIdx g).val ≤ 4) : chi 8 g = chi 5 g + chi 7 g := by
  rw [chi_eq_classFn, chi_eq_classFn, chi_eq_classFn]
  unfold classFn
  rw [(row_low _ hg).2, map_add]

theorem chi7_N (g : G120) (h3 : (sl2F5ClassIdx g).val ≠ 3) (h4 : (sl2F5ClassIdx g).val ≠ 4) :
    chi 7 g = chi 5 g + chi 6 g := by
  rw [chi_eq_classFn, chi_eq_classFn, chi_eq_classFn]
  unfold classFn
  rw [(row_N _ h3 h4).1, map_add]

theorem chi8_N (g : G120) (h3 : (sl2F5ClassIdx g).val ≠ 3) (h4 : (sl2F5ClassIdx g).val ≠ 4) :
    chi 8 g = chi 5 g + chi 6 g + classFn LZ g := by
  rw [chi_eq_classFn, chi_eq_classFn, chi_eq_classFn]
  unfold classFn
  rw [(row_N _ h3 h4).2, map_add, map_add]

theorem spinChar_conj (a b c d : ℤ) (g h : G120) :
    spinChar a b c d (g⁻¹ * h * g) = spinChar a b c d h := by
  rw [spinChar_eq, classFn_conj]

theorem locallyGenuine_of_cone (a b c d : ℤ) (hloc : LocCone a b c d) :
    LocallyGenuine (spinChar a b c d) := by
  obtain ⟨hd, hcd, hacd, hbcd, habd⟩ := hloc
  intro H hH
  by_cases hA : ∃ x ∈ H, 5 ≤ (sl2F5ClassIdx x).val
  · -- conjugate into `N`
    obtain ⟨x, hx, h5⟩ := hA
    obtain ⟨g, hg⟩ := conj_into_N H hH x hx h5
    have hN : IsMatCharOn Nsub (fun n => ((a + c + d).toNat : ℂ) * chi 5 n +
        ((b + c + d).toNat : ℂ) * chi 6 n + (d.toNat : ℂ) * classFn LZ n) :=
      (((chi_matCharOn Nsub 5).nsmul _).add ((chi_matCharOn Nsub 6).nsmul _)).add
        (L_matChar.nsmul _)
    obtain ⟨V, hV⟩ := (hN.comp (conjHom H Nsub g hg)).rep
    refine ⟨V, fun h => ?_⟩
    rw [hV]
    show ((a + c + d).toNat : ℂ) * chi 5 (g⁻¹ * h * g) +
        ((b + c + d).toNat : ℂ) * chi 6 (g⁻¹ * h * g) +
        (d.toNat : ℂ) * classFn LZ (g⁻¹ * h * g) = spinChar a b c d h
    have hcl := class_N (hg h h.2)
    rw [← spinChar_conj a b c d g h, spinChar, chi7_N _ hcl.1 hcl.2, chi8_N _ hcl.1 hcl.2,
      natCast_toNat hacd, natCast_toNat hbcd, natCast_toNat hd]
    push_cast
    ring
  · -- no element of order 5 or 10: restriction of `(a+b+d) U + (c+d) W`
    have hG : IsMatChar (fun g => ((a + b + d).toNat : ℂ) * chi 5 g + ((c + d).toNat : ℂ) * chi 7 g) :=
      (mc5.nsmul _).add (mc7.nsmul _)
    obtain ⟨V, hV⟩ := (hG.on.comp H.subtype).rep
    refine ⟨V, fun h => ?_⟩
    rw [hV]
    show ((a + b + d).toNat : ℂ) * chi 5 h + ((c + d).toNat : ℂ) * chi 7 h = spinChar a b c d h
    have hl : (sl2F5ClassIdx (h : G120)).val ≤ 4 := by
      by_contra hc
      exact hA ⟨h, h.2, by omega⟩
    rw [spinChar, chi6_low _ hl, chi8_low _ hl, natCast_toNat habd, natCast_toNat hcd]
    push_cast
    ring

/-- **Local genuineness ⟺ the restriction cone** (paper §2). -/
theorem locallyGenuine_iff_cone (a b c d : ℤ) :
    LocallyGenuine (spinChar a b c d) ↔ LocCone a b c d :=
  ⟨cone_of_locallyGenuine a b c d, locallyGenuine_of_cone a b c d⟩

end Paper3A
