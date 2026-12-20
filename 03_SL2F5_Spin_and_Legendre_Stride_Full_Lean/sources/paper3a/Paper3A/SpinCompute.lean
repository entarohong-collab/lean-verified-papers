import Paper3A.CompLists
import SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters.SL2F5NineIrreducibleCharacterTableZPhiOrthogonalityAndSpinorTensor
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.Basic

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
