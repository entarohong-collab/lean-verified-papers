module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Newton sequences, `λ`/`σ` operations on power sums, and their `λ`-ring meaning

For a sequence of power sums `p i` (in the application `p i = X (g ^ i)`, i.e. the Adams
operation `ψ^i X` evaluated at `g`) we define

* `lamSeq p j`  (exterior power `Λ^j`) by Newton's identity
  `(n+1) λ_{n+1} = ∑_{i=0}^{n} (-1)^i p_{i+1} λ_{n-i}`, `λ_0 = 1`;
* `symSeq p j`  (symmetric power `Sym^j`) by
  `(n+1) σ_{n+1} = ∑_{i=0}^{n} p_{i+1} σ_{n-i}`, `σ_0 = 1`.

We prove the facts that make these the `λ`-ring operations of the manuscript:

* `lamSeq_add`, `symSeq_add`: `λ_t(A + B) = λ_t(A) λ_t(B)`, `σ_t(A + B) = σ_t(A) σ_t(B)`;
* `lamSeq_eq_esymm`: for an honest eigenvalue family `f`, `λ_j = e_j(f)`, i.e.
  `λ_t = ∏ (1 + f_x t)`;
* `lamSeq_virtual`: for `p = p_A - p_B` (a virtual character `A - B`),
  `λ_t(A - B) · λ_t(B) = λ_t(A)`, i.e. `λ_t(A - B) = λ_t(A) / λ_t(B)`;
* `sym_mul_lam_neg`: `σ_t(X) · λ_{-t}(X) = 1`, i.e. `σ_t(X) = 1 / λ_{-t}(X)`.

We also prove the auxiliary sequence lemmas used by the finite certificates
(periodic vanishing, linear recurrences, forward differences).
-/

namespace Paper3A

open Finset

section Newton

variable {K : Type*} [Field K]

/-- Newton sequence attached to `q`: `newton q 0 = 1` and
`(n+1) * newton q (n+1) = ∑_{i<n+1} q (i+1) * newton q (n-i)`. -/
noncomputable def newton (q : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => ((n : K) + 1)⁻¹ * ∑ i ∈ range (n + 1), q (i + 1) * newton q (n - i)
decreasing_by omega

theorem newton_zero (q : ℕ → K) : newton q 0 = 1 := by
  rw [newton]

theorem newton_succ [CharZero K] (q : ℕ → K) (n : ℕ) :
    ((n : K) + 1) * newton q (n + 1) = ∑ i ∈ range (n + 1), q (i + 1) * newton q (n - i) := by
  rw [newton]
  have h : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- Uniqueness: any sequence with `e 0 = 1` satisfying the Newton recursion is `newton q`. -/
theorem newton_unique [CharZero K] (q e : ℕ → K) (h0 : e 0 = 1)
    (hs : ∀ n : ℕ, ((n : K) + 1) * e (n + 1) = ∑ i ∈ range (n + 1), q (i + 1) * e (n - i)) :
    e = newton q := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [h0, newton_zero]
    | succ n =>
      have h : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h1 := hs n
      have h2 := newton_succ q n
      have hsum : ∑ i ∈ range (n + 1), q (i + 1) * e (n - i) =
          ∑ i ∈ range (n + 1), q (i + 1) * newton q (n - i) := by
        apply sum_congr rfl
        intro i _
        rw [ih (n - i) (by omega)]
      rw [hsum, ← h2] at h1
      exact mul_left_cancel₀ h h1

/-- Finite uniqueness: the Newton recursion for `n < J` determines `e m` for `m ≤ J`. -/
theorem newton_unique_upto [CharZero K] (q e : ℕ → K) (J : ℕ) (h0 : e 0 = 1)
    (hs : ∀ n : ℕ, n < J → ((n : K) + 1) * e (n + 1) =
      ∑ i ∈ range (n + 1), q (i + 1) * e (n - i)) :
    ∀ m, m ≤ J → e m = newton q m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    cases m with
    | zero => rw [h0, newton_zero]
    | succ n =>
      have h : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h1 := hs n (by omega)
      have h2 := newton_succ q n
      have hsum : ∑ i ∈ range (n + 1), q (i + 1) * e (n - i) =
          ∑ i ∈ range (n + 1), q (i + 1) * newton q (n - i) := by
        apply sum_congr rfl
        intro i _
        rw [ih (n - i) (by omega) (by omega)]
      rw [hsum, ← h2] at h1
      exact mul_left_cancel₀ h h1

/-- Transport along a ring hom: a sequence in a commutative ring `R` satisfying the Newton
recursion (with `n+1` acting as a natural-number scalar) for `n < J` maps to `newton`. -/
theorem newton_map_upto [CharZero K] {R : Type*} [CommRing R] (φ : R →+* K) (q e : ℕ → R) (J : ℕ)
    (h0 : e 0 = 1)
    (hs : ∀ n : ℕ, n < J → ((n : R) + 1) * e (n + 1) =
      ∑ i ∈ range (n + 1), q (i + 1) * e (n - i)) :
    ∀ m, m ≤ J → φ (e m) = newton (fun i => φ (q i)) m := by
  apply newton_unique_upto (fun i => φ (q i)) (fun m => φ (e m)) J (by simp [h0])
  intro n hn
  have := congrArg φ (hs n hn)
  simpa [map_sum, map_mul, map_add, map_natCast] using this

/-! ### Power-series form of the Newton recursion -/

open PowerSeries

/-- The power series `∑_{i ≥ 1} q i t^i`. -/
noncomputable def qSeries (q : ℕ → K) : PowerSeries K := X * PowerSeries.mk (fun i => q (i + 1))

theorem qSeries_add (q r : ℕ → K) : qSeries (q + r) = qSeries q + qSeries r := by
  unfold qSeries
  rw [← mul_add]
  congr 1

theorem qSeries_zero : qSeries (0 : ℕ → K) = 0 := by
  unfold qSeries
  have : PowerSeries.mk (fun i => (0 : ℕ → K) (i + 1)) = 0 := by
    ext n
    simp [coeff_mk]
  rw [this, mul_zero]

/-- The Newton recursion is the power-series identity `t · E' = Q · E`. -/
theorem newton_rec_iff_ps [CharZero K] (q e : ℕ → K) :
    X * derivative (R := K) (PowerSeries.mk e) = qSeries q * PowerSeries.mk e ↔
      ∀ n : ℕ, ((n : K) + 1) * e (n + 1) = ∑ i ∈ range (n + 1), q (i + 1) * e (n - i) := by
  have key : ∀ n, coeff (n + 1) (X * derivative (R := K) (PowerSeries.mk e)) =
      ((n : K) + 1) * e (n + 1) := by
    intro n
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, mul_comm]
  have key2 : ∀ n, coeff (n + 1) (qSeries q * PowerSeries.mk e) =
      ∑ i ∈ range (n + 1), q (i + 1) * e (n - i) := by
    intro n
    unfold qSeries
    rw [mul_assoc, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [coeff_mk]
  constructor
  · intro h n
    rw [← key, ← key2, h]
  · intro h
    ext n
    cases n with
    | zero =>
      unfold qSeries
      rw [coeff_zero_X_mul, mul_assoc, coeff_zero_X_mul]
    | succ n => rw [key, key2, h n]

theorem newton_ps [CharZero K] (q : ℕ → K) :
    X * derivative (R := K) (PowerSeries.mk (newton q)) = qSeries q * PowerSeries.mk (newton q) :=
  (newton_rec_iff_ps q (newton q)).2 (newton_succ q)

theorem newton_of_ps [CharZero K] (q : ℕ → K) (F : PowerSeries K) (h0 : coeff 0 F = 1)
    (h : X * derivative (R := K) F = qSeries q * F) : F = PowerSeries.mk (newton q) := by
  have hF : F = PowerSeries.mk (fun n => coeff n F) := by
    ext n
    simp [coeff_mk]
  rw [hF] at h
  have hrec := (newton_rec_iff_ps q (fun n => coeff n F)).1 h
  have heq := newton_unique q (fun n => coeff n F) h0 hrec
  rw [hF, heq]

/-- `newton (q + r) = newton q * newton r` (Cauchy product). -/
theorem newton_add [CharZero K] (q r : ℕ → K) (n : ℕ) :
    newton (q + r) n = ∑ p ∈ antidiagonal n, newton q p.1 * newton r p.2 := by
  set Eq := PowerSeries.mk (newton q)
  set Er := PowerSeries.mk (newton r)
  have hps : Eq * Er = PowerSeries.mk (newton (q + r)) := by
    apply newton_of_ps
    · simp [Eq, Er, newton_zero]
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, qSeries_add]
      have h1 := newton_ps q
      have h2 := newton_ps r
      calc X * (Eq * derivative (R := K) Er + Er * derivative (R := K) Eq)
          = Eq * (X * derivative (R := K) Er) + Er * (X * derivative (R := K) Eq) := by ring
        _ = Eq * (qSeries r * Er) + Er * (qSeries q * Eq) := by rw [h1, h2]
        _ = (qSeries q + qSeries r) * (Eq * Er) := by ring
  have := congrArg (coeff n) hps
  rw [coeff_mul, coeff_mk] at this
  rw [← this]
  simp [Eq, Er, coeff_mk]

theorem newton_zero_seq [CharZero K] (n : ℕ) : newton (0 : ℕ → K) n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [newton_zero]
  | succ n =>
    have h : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have := newton_succ (0 : ℕ → K) n
    simp only [Pi.zero_apply, zero_mul, sum_const_zero] at this
    simpa [h] using this

/-! ### `λ` and `σ` -/

/-- Exterior powers via Newton: `(n+1) λ_{n+1} = ∑_{i=0}^{n} (-1)^i p_{i+1} λ_{n-i}`. -/
noncomputable def lamSeq (p : ℕ → K) : ℕ → K := newton (fun i => (-1) ^ (i + 1) * p i)

/-- Symmetric powers via Newton: `(n+1) σ_{n+1} = ∑_{i=0}^{n} p_{i+1} σ_{n-i}`. -/
noncomputable def symSeq (p : ℕ → K) : ℕ → K := newton p

theorem lamSeq_zero (p : ℕ → K) : lamSeq p 0 = 1 := newton_zero _

theorem symSeq_zero (p : ℕ → K) : symSeq p 0 = 1 := newton_zero _

theorem lamSeq_succ [CharZero K] (p : ℕ → K) (n : ℕ) :
    ((n : K) + 1) * lamSeq p (n + 1) =
      ∑ i ∈ range (n + 1), (-1) ^ i * p (i + 1) * lamSeq p (n - i) := by
  unfold lamSeq
  rw [newton_succ]
  apply sum_congr rfl
  intro i _
  ring

theorem symSeq_succ [CharZero K] (p : ℕ → K) (n : ℕ) :
    ((n : K) + 1) * symSeq p (n + 1) = ∑ i ∈ range (n + 1), p (i + 1) * symSeq p (n - i) :=
  newton_succ p n

theorem lamSeq_one [CharZero K] (p : ℕ → K) : lamSeq p 1 = p 1 := by
  have := lamSeq_succ p 0
  simpa [lamSeq_zero] using this

theorem symSeq_one [CharZero K] (p : ℕ → K) : symSeq p 1 = p 1 := by
  have := symSeq_succ p 0
  simpa [symSeq_zero] using this

/-- `λ_t(A + B) = λ_t(A) λ_t(B)`. -/
theorem lamSeq_add [CharZero K] (p r : ℕ → K) (n : ℕ) :
    lamSeq (p + r) n = ∑ x ∈ antidiagonal n, lamSeq p x.1 * lamSeq r x.2 := by
  unfold lamSeq
  rw [← newton_add]
  congr 1
  funext i
  simp only [Pi.add_apply]
  ring

/-- `σ_t(A + B) = σ_t(A) σ_t(B)`. -/
theorem symSeq_add [CharZero K] (p r : ℕ → K) (n : ℕ) :
    symSeq (p + r) n = ∑ x ∈ antidiagonal n, symSeq p x.1 * symSeq r x.2 :=
  newton_add p r n

/-- `(-1)^j λ_j(p)` is the Newton sequence of `-p` (i.e. `λ_{-t}`). -/
theorem neg_pow_mul_lamSeq [CharZero K] (p : ℕ → K) : (fun j => (-1) ^ j * lamSeq p j) = newton (-p) := by
  apply newton_unique
  · simp [lamSeq_zero]
  · intro n
    have h := lamSeq_succ p n
    calc ((n : K) + 1) * ((-1) ^ (n + 1) * lamSeq p (n + 1))
        = (-1) ^ (n + 1) * (((n : K) + 1) * lamSeq p (n + 1)) := by ring
      _ = (-1) ^ (n + 1) * ∑ i ∈ range (n + 1), (-1) ^ i * p (i + 1) * lamSeq p (n - i) := by
          rw [h]
      _ = ∑ i ∈ range (n + 1), (-p) (i + 1) * ((-1) ^ (n - i) * lamSeq p (n - i)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i hi
          have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
          obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
          have hm : i + m - i = m := by omega
          rw [hm]
          simp only [Pi.neg_apply]
          have e1 : ((-1 : K)) ^ (i + m + 1) * (-1) ^ i = - (-1) ^ m := by
            rw [← pow_add, show i + m + 1 + i = 2 * i + (m + 1) by omega, pow_add, pow_mul]
            simp [pow_succ]
          linear_combination (p (i + 1) * lamSeq p m) * e1

/-- `σ_t(X) · λ_{-t}(X) = 1`, i.e. the manuscript's `σ_t(X) = 1 / λ_{-t}(X)`. -/
theorem sym_mul_lam_neg [CharZero K] (p : ℕ → K) (n : ℕ) :
    ∑ x ∈ antidiagonal n, symSeq p x.1 * ((-1) ^ x.2 * lamSeq p x.2) =
      if n = 0 then 1 else 0 := by
  have h := newton_add p (-p) n
  rw [show p + -p = 0 by funext i; simp, newton_zero_seq] at h
  rw [h]
  apply sum_congr rfl
  intro x _
  unfold symSeq
  have := congrFun (neg_pow_mul_lamSeq p) x.2
  rw [this]

/-- Reindexing helper for Newton's identity in Mathlib's antidiagonal form. -/
theorem antidiag_filter_reflect {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → M) (n : ℕ) :
    ∑ a ∈ (antidiagonal (n + 1)).filter (fun a => a.1 < n + 1), g a =
      ∑ i ∈ range (n + 1), g (n - i, i + 1) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [lt_irrefl, ↓reduceIte, add_zero]
  rw [← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hin : i < n + 1 := mem_range.mp hi
  have hlt : n + 1 - 1 - i < n + 1 := by omega
  simp only [hlt, ↓reduceIte]
  congr 1
  rw [Prod.mk.injEq]
  constructor <;> omega

/-- Honest eigenvalue families: `λ_j(∑ f_x^i) = e_j(f)`. -/
theorem lamSeq_eq_esymm [CharZero K] {ι : Type*} [Fintype ι] (f : ι → K) (j : ℕ) :
    lamSeq (fun i => ∑ x, f x ^ i) j = (Multiset.map f Finset.univ.val).esymm j := by
  have hfun : (fun j => (Multiset.map f Finset.univ.val).esymm j) =
      lamSeq (fun i => ∑ x, f x ^ i) := by
    apply newton_unique
    · simp [Multiset.esymm]
    · intro n
      have hN := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum ι K (n + 1))
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        MvPolynomial.aeval_esymm_eq_multiset_esymm] at hN
      have hps : ∀ m, MvPolynomial.aeval f (MvPolynomial.psum ι K m) = ∑ x, f x ^ m := by
        intro m
        simp [MvPolynomial.psum]
      simp only [hps] at hN
      push_cast at hN
      rw [hN, antidiag_filter_reflect, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hin : i < n + 1 := mem_range.mp hi
      obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
      have hm : i + m - i = m := by omega
      simp only [hm]
      have e3 : ((-1 : K)) ^ (i + m + 1 + 1) * (-1) ^ m = (-1) ^ (i + 1 + 1) := by
        rw [← pow_add, show i + m + 1 + 1 + m = 2 * m + (i + 1 + 1) by omega, pow_add, pow_mul]
        simp
      linear_combination ((Multiset.map f univ.val).esymm m * ∑ x, f x ^ (i + 1)) * e3
  exact (congrFun hfun j).symm

/-- Virtual characters: `λ_t(A - B) · λ_t(B) = λ_t(A)` (the manuscript's
`λ_t(A - B) = λ_t(A) / λ_t(B)`), for honest eigenvalue families `fA`, `fB`. -/
theorem lamSeq_virtual [CharZero K] {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] (fA : ιA → K) (fB : ιB → K)
    (n : ℕ) :
    ∑ x ∈ antidiagonal n, lamSeq (fun i => ∑ a, fA a ^ i - ∑ b, fB b ^ i) x.1 *
        (Multiset.map fB Finset.univ.val).esymm x.2 =
      (Multiset.map fA Finset.univ.val).esymm n := by
  have h := lamSeq_add (fun i => ∑ a, fA a ^ i - ∑ b, fB b ^ i) (fun i => ∑ b, fB b ^ i) n
  have hsum : ((fun i => ∑ a, fA a ^ i - ∑ b, fB b ^ i) + fun i => ∑ b, fB b ^ i) =
      fun i => ∑ a, fA a ^ i := by
    funext i
    simp
  rw [hsum, lamSeq_eq_esymm] at h
  rw [h]
  apply sum_congr rfl
  intro x _
  rw [lamSeq_eq_esymm]

end Newton

end Paper3A
