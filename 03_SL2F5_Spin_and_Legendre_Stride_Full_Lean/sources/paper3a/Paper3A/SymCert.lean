module

public import Paper3A.SpinCompute

@[expose] public section


/-!
# Genuineness closure and the finite-difference certificates

* `IsGenuine` is closed under `+`, `ℕ`-scaling, finite sums and products (fusion check).
* `LamOK F D` : Newton recursion exact up to `D + 60` and `λ_j = 0` on `(D, D + 60]` at every
  class; then `Λ^j` of `classFn F` is the computed table, and vanishes for `j > D`.
* `SymCertOK F Mv D r0` : `Δ_60^D σ ≡ 0` on `[0, D)` at every class, and the first `D` step-`60`
  differences of every multiplicity of `c ↦ Mv c · σ_j(c)` at every residue start
  `r0 + r` (`r < 60`) lie in `120 ℕ`.  Soundness: all `j ≥ r0` are genuine.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
open Finset

/-! ## Closure properties of `IsGenuine` -/

theorem IsGenuine.zero : IsGenuine (fun _ => 0) :=
  ⟨fun _ => 0, fun g => by simp⟩

theorem IsGenuine.add {f h : G120 → ℂ} (hf : IsGenuine f) (hh : IsGenuine h) :
    IsGenuine (fun g => f g + h g) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hh
  refine ⟨fun i => n i + m i, fun g => ?_⟩
  show f g + h g = ∑ i, ((n i + m i : ℕ) : ℂ) * chi i g
  rw [hn g, hm g, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem IsGenuine.nsmul {f : G120 → ℂ} (k : ℕ) (hf : IsGenuine f) :
    IsGenuine (fun g => (k : ℂ) * f g) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨fun i => k * n i, fun g => ?_⟩
  show (k : ℂ) * f g = ∑ i, ((k * n i : ℕ) : ℂ) * chi i g
  rw [hn g, mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem IsGenuine.congr {f h : G120 → ℂ} (hf : IsGenuine f) (e : ∀ g, f g = h g) :
    IsGenuine h := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, fun g => by rw [← e g, hn g]⟩

theorem IsGenuine.sum {ι : Type*} (s : Finset ι) (T : ι → G120 → ℂ)
    (h : ∀ i ∈ s, IsGenuine (T i)) : IsGenuine (fun g => ∑ i ∈ s, T i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsGenuine.zero
  | insert a s ha ih =>
    have h1 := h a (mem_insert_self a s)
    have h2 := ih (fun i hi => h i (mem_insert_of_mem hi))
    exact (IsGenuine.add h1 h2).congr (fun g => by rw [sum_insert ha])

theorem isGenuine_chi (i : Fin 9) : IsGenuine (chi i) := by
  refine ⟨fun l => if l = i then 1 else 0, fun g => ?_⟩
  simp

theorem fusion_check :
    ∀ i j l : Fin 9, inS120 (multZ (fun c => charTableSL2F5 i c * charTableSL2F5 j c) l) := by
  decide +kernel

theorem IsGenuine.chi_mul (i j : Fin 9) : IsGenuine (fun g => chi i g * chi j g) := by
  have h := (genuine_iff (fun c => charTableSL2F5 i c * charTableSL2F5 j c)).2 (fusion_check i j)
  exact h.congr (fun g => by
    show zphiToC (charTableSL2F5 i (sl2F5ClassIdx g) * charTableSL2F5 j (sl2F5ClassIdx g)) = _
    rw [map_mul]
    rfl)

theorem IsGenuine.chi_mul_right (i : Fin 9) {h : G120 → ℂ} (hh : IsGenuine h) :
    IsGenuine (fun g => chi i g * h g) := by
  obtain ⟨m, hm⟩ := hh
  have : IsGenuine (fun g => ∑ j, (m j : ℂ) * (chi i g * chi j g)) :=
    IsGenuine.sum _ _ (fun j _ => IsGenuine.nsmul (m j) (IsGenuine.chi_mul i j))
  refine this.congr (fun g => ?_)
  rw [hm g, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem IsGenuine.mul {f h : G120 → ℂ} (hf : IsGenuine f) (hh : IsGenuine h) :
    IsGenuine (fun g => f g * h g) := by
  obtain ⟨n, hn⟩ := hf
  have : IsGenuine (fun g => ∑ i, (n i : ℂ) * (chi i g * h g)) :=
    IsGenuine.sum _ _ (fun i _ => IsGenuine.nsmul (n i) (IsGenuine.chi_mul_right i hh))
  refine this.congr (fun g => ?_)
  rw [hn g, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem chi_zero_eq_one : ∀ g, chi 0 g = 1 := by
  intro g
  rw [chi, charSL2F5]
  have : ∀ c : Fin 9, charTableSL2F5 0 c = 1 := by decide
  rw [this, map_one]

theorem IsGenuine.one : IsGenuine (fun _ => 1) :=
  (isGenuine_chi 0).congr chi_zero_eq_one

theorem IsGenuine.pow {f : G120 → ℂ} (hf : IsGenuine f) (n : ℕ) : IsGenuine (fun g => f g ^ n) := by
  induction n with
  | zero => simpa using IsGenuine.one
  | succ n ih => exact (IsGenuine.mul ih hf).congr (fun g => by rw [pow_succ])

theorem isGenuine_classFn_of_genB (F : Fin 9 → ZPhi) (h : genB F = true) : IsGenuine (classFn F) :=
  (genuine_iff_genB F).2 h

/-! ## `λ`-certificates -/

/-- Newton recursion exact up to `D` and the window check on `[D, D + 60)`, at every class. -/
def LamOK (F : Fin 9 → ZPhi) (D : ℕ) : Prop :=
  ∀ c : Fin 9, NewtonOK F c D ∧ WindowOK F c D

instance (F : Fin 9 → ZPhi) (D : ℕ) : Decidable (LamOK F D) := by
  unfold LamOK; infer_instance

theorem LamOK.newton {F : Fin 9 → ZPhi} {D : ℕ} (h : LamOK F D) (c : Fin 9) :
    NewtonOK F c D := (h c).1

theorem LamOK.window {F : Fin 9 → ZPhi} {D : ℕ} (h : LamOK F D) (c : Fin 9) :
    WindowOK F c D := (h c).2

theorem extPow_classFn (F : Fin 9 → ZPhi) (D : ℕ) (h : LamOK F D) (j : ℕ) :
    extPow j (classFn F) = classFn (fun c => if j ≤ D then lamZ F c D j else 0) := by
  funext g
  simp only [extPow, classFn_pow_apply]
  rw [lam_classFn_vanish F _ D (h.newton _) (h.window _)]
  simp only [classFn]
  split_ifs <;> simp

theorem extPow_classFn_le (F : Fin 9 → ZPhi) (D : ℕ) (h : LamOK F D) (j : ℕ) (hj : j ≤ D) :
    extPow j (classFn F) = classFn (fun c => lamZ F c D j) := by
  rw [extPow_classFn F D h j]
  simp only [hj, ↓reduceIte]

/-- Palindromic `λ` tables. -/
def PalOK (F : Fin 9 → ZPhi) (D : ℕ) : Prop :=
  ∀ c : Fin 9, ∀ j, j < D + 1 → lamZ F c D (D - j) = lamZ F c D j

instance (F : Fin 9 → ZPhi) (D : ℕ) : Decidable (PalOK F D) := by
  unfold PalOK; infer_instance

theorem pal_extPow (F : Fin 9 → ZPhi) (D : ℕ) (h : LamOK F D) (hp : PalOK F D) (g : G120) :
    IsPal (fun j => extPow j (classFn F) g) D := by
  constructor
  · intro j hj
    simp only
    rw [extPow_classFn F D h j]
    simp [classFn, show ¬ j ≤ D by omega]
  · intro j hj
    simp only
    rw [extPow_classFn_le F D h j hj, extPow_classFn_le F D h (D - j) (by omega)]
    simp only [classFn]
    rw [hp _ j (by omega)]

/-! ## `σ`-certificates -/

/-- `σ_j` at class `c`, from the order-`D` recurrence. -/
def symZ (F : Fin 9 → ZPhi) (c : Fin 9) (D : ℕ) : ℕ → ZPhi :=
  linRec (fun i => (symCoeffs F c D).getD i 0) D

theorem symPow_classFn (F : Fin 9 → ZPhi) (D : ℕ) (h : LamOK F D) (j : ℕ) :
    symPow j (classFn F) = classFn (fun c => symZ F c D j) := by
  funext g
  simp only [symPow, classFn_pow_apply]
  show _ = zphiToC (symZ F (sl2F5ClassIdx g) D j)
  exact sym_classFn F _ D (h.newton _) (h.window _) j

/-- `ZPhi`-specialized reverse recurrence table (fast kernel evaluation). -/
def linRevZ (c : List ZPhi) : ℕ → List ZPhi
  | 0 => [1]
  | m + 1 => dotZ c (linRevZ c m) :: linRevZ c m

theorem linRevZ_eq (c : List ZPhi) (m : ℕ) : linRevZ c m = linRecRev c m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [linRevZ, linRecRev, ih, dotZ_eq_dotL]

/-- Cut a list into `n` rows of length `60`. -/
def chunk60 : ℕ → List ZPhi → List (List ZPhi)
  | 0, _ => []
  | n + 1, L => L.take 60 :: chunk60 n (L.drop 60)

/-- Lookup of index `j` in a row table. -/
def lk (R : List (List ZPhi)) (j : ℕ) : ZPhi := (R.getD (j / 60) []).getD (j % 60) 0

theorem lk_chunk60 (n : ℕ) : ∀ (L : List ZPhi) (j : ℕ), j < 60 * n → lk (chunk60 n L) j = L.getD j 0 := by
  induction n with
  | zero => intro L j hj; omega
  | succ n ih =>
    intro L j hj
    by_cases h60 : j < 60
    · have h1 : j / 60 = 0 := Nat.div_eq_of_lt h60
      have h2 : j % 60 = j := Nat.mod_eq_of_lt h60
      simp only [lk, chunk60, h1, h2, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp [h60]
    · have h1 : j / 60 = (j - 60) / 60 + 1 := by omega
      have h2 : j % 60 = (j - 60) % 60 := by omega
      have := ih (L.drop 60) (j - 60) (by omega)
      simp only [lk] at this ⊢
      rw [chunk60, h1, h2, List.getD_cons_succ, this, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      omega

/-- Rows of the `σ` table at class `c`: indices `0 … 60 n - 1`. -/
def symRows (F : Fin 9 → ZPhi) (c : Fin 9) (D n : ℕ) : List (List ZPhi) :=
  chunk60 n (linRevZ (symCoeffs F c D) (60 * n)).reverse

theorem lk_symRows (F : Fin 9 → ZPhi) (c : Fin 9) (D n j : ℕ) (hj : j < 60 * n) :
    lk (symRows F c D n) j = symZ F c D j := by
  rw [symRows, lk_chunk60 n _ j hj, linRevZ_eq]
  have := linRecTab_getD (symCoeffs F c D) (60 * n) j (by omega)
  rw [linRecTab, symCoeffs_length] at this
  exact this

/-- Explicit sum over the nine classes (direct `ZPhi` operations). -/
def sum9 (f : Fin 9 → ZPhi) : ZPhi := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

theorem sum9_eq (f : Fin 9 → ZPhi) : sum9 f = ∑ c, f c := by
  simp only [sum9, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_zero, add_assoc]
  rfl

/-- Weight `|C_c| · Mv(c) · χ_l(c)`. -/
def wgt (Mv : Fin 9 → ZPhi) (l c : Fin 9) : ZPhi :=
  ((sl2F5ClassSize c : ℕ) : ZPhi) * Mv c * charTableSL2F5 l c

/-- `120 ×` multiplicity of `χ_l` in `c ↦ Mv c · σ_j(c)`. -/
def symMult (F Mv : Fin 9 → ZPhi) (D : ℕ) (l : Fin 9) (j : ℕ) : ZPhi :=
  multZ (fun c => Mv c * symZ F c D j) l

def symMultRows (F Mv : Fin 9 → ZPhi) (D n : ℕ) (l : Fin 9) (j : ℕ) : ZPhi :=
  sum9 (fun c => wgt Mv l c * lk (symRows F c D n) j)

theorem symMultRows_eq (F Mv : Fin 9 → ZPhi) (D n : ℕ) (l : Fin 9) (j : ℕ) (hj : j < 60 * n) :
    symMultRows F Mv D n l j = symMult F Mv D l j := by
  unfold symMultRows symMult multZ
  rw [sum9_eq]
  apply sum_congr rfl
  intro c _
  rw [lk_symRows F c D n j hj, wgt]
  ring

/-- Step-`P` iterated difference, explicit form. -/
def dsum (f : ℕ → ZPhi) (P i n : ℕ) : ZPhi :=
  ∑ k ∈ range (i + 1), ((((-1 : ℤ) ^ (i - k) * (i.choose k : ℤ) : ℤ)) : ZPhi) * f (n + P * k)

/-- Fast form of `dsum`. -/
def dsumZ (f : ℕ → ZPhi) (P i n : ℕ) : ZPhi :=
  ((List.range (i + 1)).map
    (fun k => ((((-1 : ℤ) ^ (i - k) * (i.choose k : ℤ) : ℤ)) : ZPhi) * f (n + P * k))).foldr
    (· + ·) 0

theorem dsumZ_eq (f : ℕ → ZPhi) (P i n : ℕ) : dsumZ f P i n = dsum f P i n := by
  unfold dsumZ dsum
  rfl

theorem dsum_eq (f : ℕ → ZPhi) (P i n : ℕ) : dsum f P i n = (fwdDiff P)^[i] f n := by
  rw [fwdDiff_iter_eq_sum_shift, dsum]
  apply sum_congr rfl
  intro k _
  rw [zsmul_eq_mul, smul_eq_mul, mul_comm k P]

theorem dsum_congr (f f' : ℕ → ZPhi) (P i n : ℕ) (h : ∀ k, k ≤ i → f (n + P * k) = f' (n + P * k)) :
    dsum f P i n = dsum f' P i n := by
  unfold dsum
  apply sum_congr rfl
  intro k hk
  rw [h k (by have := mem_range.mp hk; omega)]

/-- The finite-difference certificate. -/
def SymCertOK (F Mv : Fin 9 → ZPhi) (D r0 : ℕ) : Prop :=
  (∀ c : Fin 9, ∀ u, u < D → dsumZ (fun j => lk (symRows F c D (D + 1)) j) 60 D u = 0) ∧
  (∀ l : Fin 9, ∀ r, r < 60 → ∀ i, i < D →
    inS120 (dsumZ (symMultRows F Mv D (D + 1) l) 60 i (r0 + r)))

instance (F Mv : Fin 9 → ZPhi) (D r0 : ℕ) : Decidable (SymCertOK F Mv D r0) := by
  unfold SymCertOK; infer_instance

theorem symZ_vanish (F : Fin 9 → ZPhi) (D r0 : ℕ) (hD : 1 ≤ D) (hD60 : D ≤ 60) (Mv : Fin 9 → ZPhi)
    (h : SymCertOK F Mv D r0) (c : Fin 9) :
    ∀ n, (fwdDiff 60)^[D] (symZ F c D) n = 0 := by
  apply fwdDiff_iter_vanish _ D 60 D hD
  intro u hu
  rw [← dsum_eq]
  have := h.1 c u hu
  rw [dsumZ_eq] at this
  rw [dsum_congr _ (fun j => lk (symRows F c D (D + 1)) j)]
  · exact this
  · intro k hk
    rw [lk_symRows F c D _ _ (by
      have : 60 * k ≤ 60 * D := Nat.mul_le_mul_left 60 hk
      have : 60 * (D + 1) = 60 * D + 60 := by ring
      omega)]
    rfl

theorem symMult_vanish (F Mv : Fin 9 → ZPhi) (D r0 : ℕ) (hD : 1 ≤ D) (hD60 : D ≤ 60)
    (h : SymCertOK F Mv D r0)
    (l : Fin 9) : ∀ n, (fwdDiff 60)^[D] (symMult F Mv D l) n = 0 := by
  intro n
  rw [← dsum_eq]
  unfold dsum symMult multZ
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro c _
  have hv := symZ_vanish F D r0 hD hD60 Mv h c n
  rw [← dsum_eq] at hv
  unfold dsum at hv
  have : ∑ k ∈ range (D + 1), ((((-1 : ℤ) ^ (D - k) * (D.choose k : ℤ) : ℤ)) : ZPhi) *
      (((sl2F5ClassSize c : ℕ) : ZPhi) * (Mv c * symZ F c D (n + 60 * k)) * charTableSL2F5 l c) =
      (((sl2F5ClassSize c : ℕ) : ZPhi) * Mv c * charTableSL2F5 l c) *
        ∑ k ∈ range (D + 1), ((((-1 : ℤ) ^ (D - k) * (D.choose k : ℤ) : ℤ)) : ZPhi) *
          symZ F c D (n + 60 * k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [this, hv, mul_zero]

theorem symCert_sound (F Mv : Fin 9 → ZPhi) (D r0 : ℕ) (hD : 1 ≤ D) (hD60 : D ≤ 60) (hr0 : r0 ≤ 60)
    (h : SymCertOK F Mv D r0) :
    ∀ j, r0 ≤ j → IsGenuine (classFn (fun c => Mv c * symZ F c D j)) := by
  intro j hj
  rw [genuine_iff]
  intro l
  have hvan := symMult_vanish F Mv D r0 hD hD60 h l
  set r := (j - r0) % 60 with hr
  set k := (j - r0) / 60 with hk
  have hj' : j = (r0 + r) + 60 * k := by omega
  have hr60 : r < 60 := Nat.mod_lt _ (by norm_num)
  let u : ℕ → ZPhi := fun k' => symMult F Mv D l ((r0 + r) + 60 * k')
  have hu : ∀ k', (fwdDiff 1)^[D] u k' = 0 := by
    intro k'
    rw [fwdDiff_iter_residue (symMult F Mv D l) (r0 + r) 60 D k']
    exact hvan _
  have hu0 : ∀ i, i < D → (fwdDiff 1)^[i] u 0 ∈ S120 := by
    intro i hi
    rw [fwdDiff_iter_residue (symMult F Mv D l) (r0 + r) 60 i 0, mul_zero, add_zero, ← dsum_eq]
    rw [dsum_congr _ (symMultRows F Mv D (D + 1) l)]
    · rw [← dsumZ_eq]
      exact h.2 l r hr60 i hi
    · intro k' hk'
      rw [symMultRows_eq F Mv D _ l _ (by
        have : 60 * k' ≤ 60 * i := Nat.mul_le_mul_left 60 hk'
        have : 60 * i ≤ 60 * (D - 1) := Nat.mul_le_mul_left 60 (by omega)
        have : 60 * (D - 1) + 60 = 60 * D := by
          rw [← Nat.mul_succ]; congr 1; omega
        have : 60 * (D + 1) = 60 * D + 60 := by ring
        omega)]
  have := mem_of_fwdDiff S120 u D hu hu0 k
  rw [mem_S120] at this
  show inS120 (symMult F Mv D l j)
  rw [hj']
  exact this

/-- Specialization: `Sym^j` itself (`Mv = 1`). -/
theorem symPow_genuine (F : Fin 9 → ZPhi) (D r0 : ℕ) (hD : 1 ≤ D) (hD60 : D ≤ 60) (hr0 : r0 ≤ 60)
    (hl : LamOK F D)
    (h : SymCertOK F (fun _ => 1) D r0) :
    ∀ j, r0 ≤ j → IsGenuine (symPow j (classFn F)) := by
  intro j hj
  rw [symPow_classFn F D hl j]
  exact (symCert_sound F _ D r0 hD hD60 hr0 h j hj).congr (fun g => by simp [classFn])

/-- Specialization: `X · Sym^j F`. -/
theorem mul_symPow_genuine (F Mv : Fin 9 → ZPhi) (D r0 : ℕ) (hD : 1 ≤ D) (hD60 : D ≤ 60) (hr0 : r0 ≤ 60)
    (hl : LamOK F D) (h : SymCertOK F Mv D r0) :
    ∀ j, r0 ≤ j → IsGenuine (fun g => classFn Mv g * symPow j (classFn F) g) := by
  intro j hj
  rw [symPow_classFn F D hl j]
  exact (symCert_sound F _ D r0 hD hD60 hr0 h j hj).congr (fun g => by simp [classFn, map_mul])

end Paper3A
