module

public import Paper3A.NewtonLambda

@[expose] public section


/-!
# Sequence lemmas behind the finite certificates

* `newton_vanish`: if the power sums are periodic and a finitely supported sequence satisfies the
  Newton recursion on an initial window of length `D + P`, it is the Newton sequence
  (so `λ_j = 0` for `j > D`; this is the "honest eigenvalue multiset of size `D`" statement).
* `symSeq_linrec`: if `λ_j = 0` for `j > D`, then `σ` satisfies the order-`D` linear recurrence
  coming from `σ_t · λ_{-t} = 1`.
* `linRec`: that recurrence as a function, its uniqueness and transport along ring maps.
* `fwdDiff_iter_vanish`: for such a recurrence, vanishing of `Δ_P^E s` on `[0, D)` propagates
  to all indices (this is the "quasi-polynomial of degree `< E` on each residue class mod `P`"
  statement, i.e. no transient terms).
* `mem_of_fwdDiff`: Newton's forward-difference formula turns nonnegativity of the first `E`
  differences into nonnegativity of the whole sequence.
* `IsPal`, `pal_conv`: palindromic (self-dual, determinant one) `λ`-polynomials multiply.
-/

namespace Paper3A

open Finset

section Vanish

variable {K : Type*} [Field K]

theorem newton_sum_window (q e : ℕ → K) (D n : ℕ) (hDn : D ≤ n) (hsupp : ∀ j, D < j → e j = 0) :
    ∑ i ∈ range (n + 1), q (i + 1) * e (n - i) =
      ∑ m ∈ range (D + 1), q (n - m + 1) * e m := by
  have h1 : ∑ i ∈ range (n + 1), q (i + 1) * e (n - i) =
      ∑ m ∈ range (n + 1), q (n - m + 1) * e m := by
    rw [← Finset.sum_range_reflect (fun m => q (n - m + 1) * e m)]
    apply sum_congr rfl
    intro i hi
    have hin : i < n + 1 := mem_range.mp hi
    have e1 : n + 1 - 1 - i = n - i := by omega
    have e2 : n - (n - i) = i := by omega
    rw [e1, e2]
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro m hm
    simp only [mem_range] at hm ⊢
    omega
  · intro m _ hm
    simp only [mem_range, not_lt] at hm
    rw [hsupp m (by omega), mul_zero]

/-- Periodic vanishing: a sequence supported on `[0, D]` satisfying Newton's recursion for
`n + 1 ≤ D + P`, with `P`-periodic `q`, is `newton q` (hence `newton q j = 0` for `j > D`). -/
theorem newton_vanish [CharZero K] (q : ℕ → K) (D P : ℕ) (hP : 0 < P)
    (hper : ∀ i, 1 ≤ i → q (i + P) = q i) (e : ℕ → K) (h0 : e 0 = 1)
    (hsupp : ∀ j, D < j → e j = 0)
    (hs : ∀ n : ℕ, n + 1 ≤ D + P →
      ((n : K) + 1) * e (n + 1) = ∑ i ∈ range (n + 1), q (i + 1) * e (n - i)) :
    e = newton q := by
  apply newton_unique q e h0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n + 1 ≤ D + P
    · exact hs n hn
    · rw [not_le] at hn
      rw [hsupp (n + 1) (by omega), mul_zero]
      have hw := newton_sum_window q e D n (by omega) hsupp
      rw [hw]
      have hw' := newton_sum_window q e D (n - P) (by omega) hsupp
      have hper' : ∑ m ∈ range (D + 1), q (n - m + 1) * e m =
          ∑ m ∈ range (D + 1), q (n - P - m + 1) * e m := by
        apply sum_congr rfl
        intro m hm
        have hmD : m < D + 1 := mem_range.mp hm
        have := hper (n - P - m + 1) (by omega)
        rw [show n - P - m + 1 + P = n - m + 1 by omega] at this
        rw [this]
      rw [hper', ← hw', ← ih (n - P) (by omega)]
      rw [show n - P + 1 = (n - P) + 1 from rfl, hsupp (n - P + 1) (by omega), mul_zero]

/-- If `λ_j = 0` for `j > D`, `σ` obeys the order-`D` recurrence from `σ_t λ_{-t} = 1`. -/
theorem symSeq_linrec [CharZero K] (p : ℕ → K) (D : ℕ) (hvan : ∀ j, D < j → lamSeq p j = 0) (m : ℕ) :
    symSeq p (m + 1) =
      ∑ i ∈ range (min D (m + 1)), ((-1) ^ i * lamSeq p (i + 1)) * symSeq p (m - i) := by
  have h := sym_mul_lam_neg p (m + 1)
  have hite : (if m + 1 = 0 then (1 : K) else 0) = 0 := by simp
  rw [hite] at h
  rw [← Finset.Nat.sum_antidiagonal_swap] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Prod.swap_prod_mk] at h
  rw [Finset.sum_range_succ'] at h
  simp only [pow_zero, lamSeq_zero, mul_one, Nat.sub_zero] at h
  have hsplit : ∑ i ∈ range (m + 1), symSeq p (m + 1 - (i + 1)) *
      ((-1) ^ (i + 1) * lamSeq p (i + 1)) =
      - ∑ i ∈ range (m + 1), ((-1) ^ i * lamSeq p (i + 1)) * symSeq p (m - i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [show m + 1 - (i + 1) = m - i by omega, pow_succ]
    ring
  rw [hsplit] at h
  have hres : ∑ i ∈ range (m + 1), ((-1) ^ i * lamSeq p (i + 1)) * symSeq p (m - i) =
      ∑ i ∈ range (min D (m + 1)), ((-1) ^ i * lamSeq p (i + 1)) * symSeq p (m - i) := by
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [mem_range] at hi ⊢
      omega
    · intro i hi hni
      simp only [mem_range, not_lt] at hi hni
      have : D < i + 1 := by omega
      rw [hvan (i + 1) this]
      ring
  rw [← hres]
  linear_combination h

end Vanish

section LinRec

variable {R : Type*} [CommRing R]

/-- Order-`D` linear recurrence `s 0 = 1`, `s (m+1) = ∑_{i < min D (m+1)} c i * s (m - i)`. -/
def linRec (c : ℕ → R) (D : ℕ) : ℕ → R
  | 0 => 1
  | m + 1 => ∑ i ∈ range (min D (m + 1)), c i * linRec c D (m - i)
decreasing_by omega

theorem linRec_zero (c : ℕ → R) (D : ℕ) : linRec c D 0 = 1 := by
  rw [linRec]

theorem linRec_succ (c : ℕ → R) (D m : ℕ) :
    linRec c D (m + 1) = ∑ i ∈ range (min D (m + 1)), c i * linRec c D (m - i) := by
  rw [linRec]

theorem linRec_unique (c : ℕ → R) (D : ℕ) (s : ℕ → R) (h0 : s 0 = 1)
    (hs : ∀ m, s (m + 1) = ∑ i ∈ range (min D (m + 1)), c i * s (m - i)) :
    s = linRec c D := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [h0, linRec_zero]
    | succ n =>
      rw [hs n, linRec_succ]
      apply sum_congr rfl
      intro i _
      rw [ih (n - i) (by omega)]

theorem linRec_map {S : Type*} [CommRing S] (φ : R →+* S) (c : ℕ → R) (D : ℕ) (m : ℕ) :
    φ (linRec c D m) = linRec (fun i => φ (c i)) D m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [linRec_zero]
    | succ n =>
      rw [linRec_succ, linRec_succ, map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_mul, ih (n - i) (by omega)]

theorem symSeq_eq_linRec {K : Type*} [Field K] [CharZero K] (p : ℕ → K) (D : ℕ)
    (hvan : ∀ j, D < j → lamSeq p j = 0) :
    symSeq p = linRec (fun i => (-1) ^ i * lamSeq p (i + 1)) D :=
  linRec_unique _ D _ (symSeq_zero p) (symSeq_linrec p D hvan)

/-- Vanishing of the `E`-th forward difference with step `P` propagates from `[0, D)` to all
indices, for a sequence obeying the order-`D` recurrence (`1 ≤ D`). -/
theorem fwdDiff_iter_vanish (c : ℕ → R) (D P E : ℕ) (hD : 1 ≤ D)
    (hcheck : ∀ u, u < D → (fwdDiff P)^[E] (linRec c D) u = 0) :
    ∀ n, (fwdDiff P)^[E] (linRec c D) n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < D
    · exact hcheck n hn
    · rw [not_lt] at hn
      rw [fwdDiff_iter_eq_sum_shift]
      have hrec : ∀ k ∈ range (E + 1), linRec c D (n + k • P) =
          ∑ l ∈ range D, c l * linRec c D (n - 1 - l + k • P) := by
        intro k _
        obtain ⟨m, hm⟩ : ∃ m, n + k • P = m + 1 := ⟨n + k • P - 1, by omega⟩
        rw [hm, linRec_succ, min_eq_left (by simp only [smul_eq_mul] at hm; omega)]
        apply sum_congr rfl
        intro l hl
        have hlD : l < D := mem_range.mp hl
        congr 2
        simp only [smul_eq_mul] at hm ⊢
        omega
      rw [sum_congr rfl (fun k hk => by rw [hrec k hk])]
      simp_rw [smul_sum]
      rw [Finset.sum_comm]
      apply sum_eq_zero
      intro l hl
      have hlD : l < D := mem_range.mp hl
      have hIH := ih (n - 1 - l) (by omega)
      rw [fwdDiff_iter_eq_sum_shift] at hIH
      have : ∑ k ∈ range (E + 1), ((-1 : ℤ) ^ (E - k) * (E.choose k : ℤ)) •
          (c l * linRec c D (n - 1 - l + k • P)) =
          c l * ∑ k ∈ range (E + 1), ((-1 : ℤ) ^ (E - k) * (E.choose k : ℤ)) •
            linRec c D (n - 1 - l + k • P) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [mul_smul_comm]
      rw [this, hIH, mul_zero]

end LinRec

section FwdDiff

/-- Newton forward-difference positivity: if `Δ^E u ≡ 0` and the first `E` differences at `0`
lie in an additive submonoid `S`, then every `u k` lies in `S`. -/
theorem mem_of_fwdDiff {G : Type*} [AddCommGroup G] (S : AddSubmonoid G) (u : ℕ → G) (E : ℕ)
    (hE : ∀ k, (fwdDiff 1)^[E] u k = 0) (hS : ∀ i, i < E → (fwdDiff 1)^[i] u 0 ∈ S) :
    ∀ k, u k ∈ S := by
  intro k
  have h := shift_eq_sum_fwdDiff_iter 1 u k 0
  simp only [smul_eq_mul, mul_one, zero_add] at h
  rw [h]
  apply AddSubmonoid.sum_mem
  intro i _
  by_cases hi : i < E
  · exact AddSubmonoid.nsmul_mem S (hS i hi) _
  · rw [not_lt] at hi
    have hzero : ∀ j, (fwdDiff (1 : ℕ))^[j] (0 : ℕ → G) = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ihj =>
        rw [Function.iterate_succ_apply', ihj]
        funext x
        simp [fwdDiff]
    have hz : (fwdDiff 1)^[i] u 0 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + E := ⟨i - E, by omega⟩
      rw [Function.iterate_add_apply]
      have h0 : (fwdDiff (1 : ℕ))^[E] u = 0 := funext hE
      rw [h0, hzero j]
      rfl
    rw [hz, smul_zero]
    exact S.zero_mem

/-- Residue subsequences: `Δ_1^E (k ↦ s (r + P k)) = Δ_P^E s (r + P k)`. -/
theorem fwdDiff_iter_residue {G : Type*} [AddCommGroup G] (s : ℕ → G) (r P E k : ℕ) :
    (fwdDiff 1)^[E] (fun k => s (r + P * k)) k = (fwdDiff P)^[E] s (r + P * k) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro i _
  congr 2
  simp only [smul_eq_mul, mul_one]
  ring

end FwdDiff

section Pal

variable {K : Type*} [CommRing K]

/-- `e` is palindromic of degree `D`: supported on `[0, D]` with `e (D - j) = e j`. -/
def IsPal (e : ℕ → K) (D : ℕ) : Prop :=
  (∀ j, D < j → e j = 0) ∧ ∀ j, j ≤ D → e (D - j) = e j

/-- Integer-indexed extension by zero. -/
def zext (f : ℕ → K) (z : ℤ) : K := if 0 ≤ z then f z.toNat else 0

theorem zext_natCast (f : ℕ → K) (n : ℕ) : zext f n = f n := by
  simp [zext]

theorem zext_neg (f : ℕ → K) (z : ℤ) (hz : z < 0) : zext f z = 0 := by
  simp [zext, not_le.mpr hz]

theorem pal_zext (f : ℕ → K) (E : ℕ) (hf : IsPal f E) (z : ℤ) : zext f ((E : ℤ) - z) = zext f z := by
  by_cases h0 : 0 ≤ z
  · by_cases h1 : z ≤ E
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
      have hn : n ≤ E := by omega
      rw [show (E : ℤ) - n = ((E - n : ℕ) : ℤ) by omega, zext_natCast, zext_natCast, hf.2 n hn]
    · rw [zext_neg f _ (by omega)]
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
      rw [zext_natCast, hf.1 n (by omega)]
  · rw [zext_neg f z (by omega)]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (E : ℤ) - z = n := ⟨((E : ℤ) - z).toNat, by omega⟩
    rw [hn, zext_natCast, hf.1 n (by omega)]

theorem conv_eq_zext (e f : ℕ → K) (D : ℕ) (he : ∀ j, D < j → e j = 0) (n : ℕ) :
    ∑ x ∈ antidiagonal n, e x.1 * f x.2 =
      ∑ i ∈ range (D + 1), e i * zext f ((n : ℤ) - i) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ k ∈ range n.succ, e k * f (n - k) =
      ∑ k ∈ range (n + D + 1), e k * zext f ((n : ℤ) - k) := by
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk
      simp only [mem_range, Nat.succ_eq_add_one] at hk ⊢
      omega
    · intro k hk
      simp only [mem_sdiff, mem_range, Nat.succ_eq_add_one, not_lt] at hk
      rw [zext_neg f _ (by omega), mul_zero]
    · intro k hk
      have hkn : k < n + 1 := mem_range.mp hk
      rw [show (n : ℤ) - k = ((n - k : ℕ) : ℤ) by omega, zext_natCast]
  have h2 : ∑ i ∈ range (D + 1), e i * zext f ((n : ℤ) - i) =
      ∑ k ∈ range (n + D + 1), e k * zext f ((n : ℤ) - k) := by
    apply Finset.sum_subset
    · intro k hk
      simp only [mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [mem_range, not_lt] at hk
      rw [he k (by omega), zero_mul]
  simp only [Nat.succ_eq_add_one] at h1 ⊢
  rw [h1, h2]

/-- Palindromic polynomials multiply: degree `D` times degree `E` is palindromic of degree
`D + E`. -/
theorem pal_conv (e f : ℕ → K) (D E : ℕ) (he : IsPal e D) (hf : IsPal f E) :
    IsPal (fun n => ∑ x ∈ antidiagonal n, e x.1 * f x.2) (D + E) := by
  constructor
  · intro n hn
    apply sum_eq_zero
    intro x hx
    rw [mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [he.1 x.1 h1, zero_mul]
    · rw [hf.1 x.2 (by omega), mul_zero]
  · intro j hj
    simp only
    rw [conv_eq_zext e f D he.1, conv_eq_zext e f D he.1]
    rw [← Finset.sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have hiD : i < D + 1 := mem_range.mp hi
    rw [show D + 1 - 1 - i = D - i by omega, he.2 i (by omega)]
    congr 1
    rw [← pal_zext f E hf ((j : ℤ) - i)]
    congr 1
    omega

end Pal

end Paper3A
