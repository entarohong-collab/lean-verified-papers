module

public import StrideFourier2
public import StrideLiouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section


/-!
# Paper 3B, Section 3 — lower bound `B_1 ≥ π²/12 - 0.012` for `p ≥ 2601`

`B_h = π² p^{-3/2} K(p,h)`.  Chain (all finite):

1. `K1_lower` (from formula (2)): `B_1 ≥ |∑_{i ≤ q} χ(i) a_i² c_i|`, `c_i = (1 - (-1)^i cos(πi/p))/2`.
2. `sum_A_sq_c_ge`: replacing `a_i²` by `1/i²` and `c_i` by `[i odd]` costs at most
   `(π³/12 + π⁶/1152 + π²/8)/p < 0.0018`.
3. `conv_ineq`: `∑_{n ≤ N, n odd} χ(n)/n² ≥ ∑_{n ≤ N, n odd} λ(n)/n²` (finite Dirichlet
   convolution `χ = λ * g` with `g = χ * μ² ≥ 0`; this replaces the Euler-product step).
4. `Lam_lower`: `∑_{n ≤ N, n odd} λ(n)/n² ≥ 0.8175` for `N ≥ 200`.
-/

namespace LegendreStride

open Finset ArithmeticFunction

variable {p : ℕ} [hp : Fact p.Prime]

theorem chi_trichotomy (x : ZMod p) : chi p x = 0 ∨ chi p x = 1 ∨ chi p x = -1 := by
  by_cases hx : x = 0
  · left; rw [hx, chi_zero]
  · right; unfold chi; exact quadraticChar_dichotomy hx

theorem abs_chi_le (x : ZMod p) : |(chi p x : ℝ)| ≤ 1 := by
  rcases chi_trichotomy x with h | h | h <;> rw [h] <;> norm_num

theorem chi_pow (x : ZMod p) (i : ℕ) : chi p (x ^ i) = chi p x ^ i := by
  unfold chi; exact map_pow _ x i

/-! ### The arithmetic function `χ_odd(n)/n²` -/

/-- `Fw n = χ(n)/n²` for odd `n`, `0` otherwise. -/
noncomputable def Fw (p : ℕ) [Fact p.Prime] : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then (chi p (n : ZMod p) : ℝ) / (n : ℝ) ^ 2 else 0, by simp⟩

theorem Fw_apply (n : ℕ) :
    Fw p n = if Odd n then (chi p (n : ZMod p) : ℝ) / (n : ℝ) ^ 2 else 0 := rfl

theorem Fw_one : Fw p 1 = 1 := by simp [Fw_apply, chi_one]

theorem Fw_mul (m n : ℕ) : Fw p (m * n) = Fw p m * Fw p n := by
  simp only [Fw_apply, Nat.odd_mul, Nat.cast_mul, chi_mul, Int.cast_mul]
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · rw [ite_eq_left ⟨hm, hn⟩, ite_eq_left hm, ite_eq_left hn]; ring
    · rw [ite_eq_right (fun h => hn h.2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm h.1), ite_eq_right hm, zero_mul]

theorem isMultiplicative_Fw : (Fw p).IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.mpr ⟨Fw_one, fun _ _ _ => Fw_mul _ _⟩

theorem Fw_prime_pow {l : ℕ} (_hl : l.Prime) (i : ℕ) :
    Fw p (l ^ i) = if Odd l ∨ i = 0 then (chi p (l : ZMod p) : ℝ) ^ i / ((l : ℝ) ^ i) ^ 2 else 0 := by
  rw [Fw_apply]
  by_cases h : Odd l ∨ i = 0
  · rw [ite_eq_left (odd_pow_iff.mpr h), ite_eq_left h]
    simp only [Nat.cast_pow, chi_pow, Int.cast_pow]
  · rw [ite_eq_right (mt odd_pow_iff.mp h), ite_eq_right h]

theorem gW_prime_pow_nonneg {l : ℕ} (hl : l.Prime) (k : ℕ) : 0 ≤ (Fw p * Mw) (l ^ k) := by
  rw [mul_apply_prime_pow _ _ hl]
  rcases k with _ | m
  · simp [Fw_one, Mw_one]
  · rw [sum_range_succ, sum_range_succ]
    have hz : ∑ i ∈ range m, Fw p (l ^ i) * Mw (l ^ (m + 1 - i)) = 0 := by
      refine sum_eq_zero (fun i hi => ?_)
      have him : i < m := mem_range.mp hi
      rw [Mw_prime_pow hl, ite_eq_right (by omega : ¬ (m + 1 - i ≤ 1))]
      simp
    rw [hz, zero_add, show m + 1 - m = 1 by omega, Nat.sub_self, Fw_prime_pow hl, Fw_prime_pow hl,
      Mw_prime_pow hl, Mw_prime_pow hl]
    by_cases ho : Odd l
    · simp only [ho, true_or, ite_true, le_refl, pow_one, pow_zero, zero_le, one_pow]
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.pos
      set c : ℝ := (chi p (l : ZMod p) : ℝ)
      have key : c ^ m / ((l : ℝ) ^ m) ^ 2 * (1 / (l : ℝ) ^ 2) + c ^ (m + 1) / ((l : ℝ) ^ (m + 1)) ^ 2 * (1 / 1)
          = (c ^ m * (1 + c)) * (1 / ((l : ℝ) ^ (m + 1)) ^ 2) := by
        field_simp; ring
      rw [key]
      refine mul_nonneg ?_ (by positivity)
      rcases chi_trichotomy (l : ZMod p) with h | h | h
      · rcases m with _ | m
        · simp [c, h]
        · simp [c, h]
      · simp only [c, h]; norm_num
      · simp only [c, h]; norm_num
    · simp [ho]

theorem gW_nonneg (n : ℕ) : 0 ≤ (Fw p * Mw) n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · rw [(isMultiplicative_Fw.mul isMultiplicative_Mw).multiplicative_factorization _ hpos.ne']
    unfold Finsupp.prod
    refine prod_nonneg (fun l hl => gW_prime_pow_nonneg ?_ _)
    exact Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hl)

theorem gW_one : (Fw p * Mw) 1 = 1 := (isMultiplicative_Fw.mul isMultiplicative_Mw).map_one

theorem Fw_eq : Fw p = (Fw p * Mw) * Lw := by
  calc Fw p = Fw p * 1 := (mul_one _).symm
    _ = Fw p * (Lw * Mw) := by rw [Lw_mul_Mw]
    _ = (Fw p * Mw) * Lw := by ring

/-- **Finite Euler-product replacement**: `∑_{n ≤ N} λ_odd(n)/n² ≤ ∑_{n ≤ N} χ_odd(n)/n²`. -/
theorem conv_ineq (N : ℕ) : ∑ n ∈ Ioc 0 N, Lw n ≤ ∑ n ∈ Ioc 0 N, Fw p n := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  · have e : ∑ n ∈ Ioc 0 N, Fw p n = ∑ n ∈ Ioc 0 N, ((Fw p * Mw) * Lw) n := by rw [← Fw_eq]
    rw [e, sum_Ioc_mul_eq_sum_sum]
    have h1 : (1 : ℕ) ∈ Ioc 0 N := by simp; omega
    calc ∑ n ∈ Ioc 0 N, Lw n = (Fw p * Mw) 1 * ∑ m ∈ Ioc 0 (N / 1), Lw m := by
          rw [Nat.div_one, gW_one, one_mul]
      _ ≤ ∑ n ∈ Ioc 0 N, (Fw p * Mw) n * ∑ m ∈ Ioc 0 (N / n), Lw m :=
          single_le_sum (f := fun n => (Fw p * Mw) n * ∑ m ∈ Ioc 0 (N / n), Lw m)
            (fun n _ => mul_nonneg (gW_nonneg n) (Lam_nonneg _)) h1

/-! ### Trigonometric estimates -/

/-- For `0 < x ≤ π/2`: `0 ≤ 1/sin x - 1/x ≤ π x/12`. -/
theorem inv_sin_sub_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 2) :
    0 ≤ 1 / Real.sin x - 1 / x ∧ 1 / Real.sin x - 1 / x ≤ Real.pi * x / 12 := by
  have hs1 : Real.sin x ≤ x := Real.sin_le hx0.le
  have hs2 : x - x ^ 3 / 6 ≤ Real.sin x := Real.sin_ge_sub_cube hx0.le
  have hs3 : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx0.le hx1
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hs3
  have h3 : 2 * x ≤ Real.pi * Real.sin x := by
    have e : 2 / Real.pi * x = 2 * x / Real.pi := by ring
    rw [e, div_le_iff₀ hpi] at hs3; linarith
  constructor
  · rw [sub_nonneg]; exact one_div_le_one_div_of_le hsin hs1
  · rw [div_sub_div _ _ hsin.ne' hx0.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg x)]

theorem two_mul_le_of_le_qq {i : ℕ} (hiq : i ≤ qq p) : 2 * i ≤ p := by
  have := one_lt_p (p := p); unfold qq at hiq; omega

/-- `1/i ≤ a_i ≤ 1/i + π³ i/(12 p²)` for `1 ≤ i`, `2i ≤ p`. -/
theorem A_bounds {i : ℕ} (hi : 1 ≤ i) (hip : 2 * i ≤ p) :
    1 / (i : ℝ) ≤ A p i ∧ A p i - 1 / i ≤ Real.pi ^ 3 * i / (12 * (p : ℝ) ^ 2) := by
  have hp0 := p_pos_real (p := p)
  have hpi := Real.pi_pos
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hip' : 2 * (i : ℝ) ≤ p := by exact_mod_cast hip
  set x := Real.pi * i / p with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ Real.pi / 2 := by
    rw [hxdef, div_le_div_iff₀ hp0 (by norm_num)]; nlinarith
  obtain ⟨h1, h2⟩ := inv_sin_sub_inv hx0 hx1
  have e1 : A p i = Real.pi / p * (1 / Real.sin x) := by unfold A; ring
  have e2 : 1 / (i : ℝ) = Real.pi / p * (1 / x) := by rw [hxdef]; field_simp
  have hk : 0 ≤ Real.pi / p := by positivity
  constructor
  · rw [e1, e2]; nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr (sub_nonneg.mp h1)) hk]
  · have e3 : A p i - 1 / i = Real.pi / p * (1 / Real.sin x - 1 / x) := by rw [e1, e2]; ring
    rw [e3]
    calc Real.pi / p * (1 / Real.sin x - 1 / x) ≤ Real.pi / p * (Real.pi * x / 12) :=
          mul_le_mul_of_nonneg_left h2 hk
      _ = Real.pi ^ 3 * i / (12 * (p : ℝ) ^ 2) := by rw [hxdef]; field_simp

omit hp in
/-- `c_i ∈ [0,1]` and `|c_i - [i odd]| ≤ (π i/p)²/4`. -/
theorem c_bounds (i : ℕ) :
    0 ≤ (1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2 ∧
    (1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2 ≤ 1 ∧
    |(1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2 - (if Odd i then 1 else 0)| ≤
      (Real.pi * i / p) ^ 2 / 4 := by
  have hc1 := Real.cos_le_one (Real.pi * i / p)
  have hc2 := Real.neg_one_le_cos (Real.pi * i / p)
  have hc3 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * i / p)
  rcases Nat.even_or_odd i with he | ho
  · rw [he.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr he)]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [sub_zero, abs_of_nonneg (by linarith)]; linarith
  · rw [ho.neg_one_pow, ite_eq_left ho]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_le]; constructor <;> linarith

/-- Per-term error. -/
theorem term_bound {i : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ qq p) :
    |(chi p i : ℝ) * A p i ^ 2 * ((1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2) -
      (if Odd i then (chi p i : ℝ) / (i : ℝ) ^ 2 else 0)| ≤
    (Real.pi ^ 3 / 6 + Real.pi ^ 6 / 576 + Real.pi ^ 2 / 4) / (p : ℝ) ^ 2 := by
  have hp0 := p_pos_real (p := p)
  have hpi := Real.pi_pos
  have hip := two_mul_le_of_le_qq hiq
  have hip' : 2 * (i : ℝ) ≤ p := by exact_mod_cast hip
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
  obtain ⟨hA1, hA2⟩ := A_bounds hi1 hip
  obtain ⟨hc0, hc1, hc2⟩ := c_bounds (p := p) i
  set χ : ℝ := (chi p i : ℝ)
  set c : ℝ := (1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2
  set o : ℝ := if Odd i then 1 else 0
  have ho : (if Odd i then χ / (i : ℝ) ^ 2 else 0) = χ * o / (i : ℝ) ^ 2 := by
    simp only [o]; split_ifs <;> ring
  rw [ho]
  have hχ : |χ| ≤ 1 := abs_chi_le _
  clear_value χ c o
  set d := A p i - 1 / i with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hdle : d ≤ Real.pi ^ 3 / (24 * p) := by
    refine hA2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ Real.pi ^ 3 := by positivity
    nlinarith [mul_nonneg (mul_nonneg this hp0.le) (by linarith : (0 : ℝ) ≤ p - 2 * i)]
  have hAeq : A p i = 1 / i + d := by rw [hd]; ring
  have hsq : A p i ^ 2 - 1 / (i : ℝ) ^ 2 = d ^ 2 + 2 * (d / i) := by rw [hAeq]; field_simp; ring
  have hdi : d / i ≤ Real.pi ^ 3 / (12 * (p : ℝ) ^ 2) := by
    rw [div_le_iff₀ hi0]; calc d ≤ _ := hA2
      _ = Real.pi ^ 3 / (12 * (p : ℝ) ^ 2) * i := by ring
  have hdi0 : 0 ≤ d / i := div_nonneg hd0 hi0.le
  have hd2 : d ^ 2 ≤ Real.pi ^ 6 / (576 * (p : ℝ) ^ 2) := by
    have : d ^ 2 ≤ (Real.pi ^ 3 / (24 * p)) ^ 2 := pow_le_pow_left₀ hd0 hdle 2
    calc d ^ 2 ≤ _ := this
      _ = Real.pi ^ 6 / (576 * (p : ℝ) ^ 2) := by field_simp; ring
  have hco : |c - o| / (i : ℝ) ^ 2 ≤ Real.pi ^ 2 / (4 * (p : ℝ) ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    calc |c - o| ≤ (Real.pi * i / p) ^ 2 / 4 := hc2
      _ = Real.pi ^ 2 / (4 * (p : ℝ) ^ 2) * (i : ℝ) ^ 2 := by field_simp
  have hexp : χ * A p i ^ 2 * c - χ * o / (i : ℝ) ^ 2 =
      χ * ((A p i ^ 2 - 1 / (i : ℝ) ^ 2) * c + (c - o) / (i : ℝ) ^ 2) := by ring
  rw [hexp, abs_mul]
  have hin : |(A p i ^ 2 - 1 / (i : ℝ) ^ 2) * c + (c - o) / (i : ℝ) ^ 2| ≤
      (Real.pi ^ 3 / 6 + Real.pi ^ 6 / 576 + Real.pi ^ 2 / 4) / (p : ℝ) ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |(A p i ^ 2 - 1 / (i : ℝ) ^ 2) * c| ≤ d ^ 2 + 2 * (d / i) := by
      rw [hsq, abs_of_nonneg (mul_nonneg (by positivity) hc0)]
      exact mul_le_of_le_one_right (by positivity) hc1
    have h2 : |(c - o) / (i : ℝ) ^ 2| ≤ Real.pi ^ 2 / (4 * (p : ℝ) ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) ^ 2)]; exact hco
    have e : (Real.pi ^ 3 / 6 + Real.pi ^ 6 / 576 + Real.pi ^ 2 / 4) / (p : ℝ) ^ 2 =
        Real.pi ^ 6 / (576 * (p : ℝ) ^ 2) + 2 * (Real.pi ^ 3 / (12 * (p : ℝ) ^ 2)) +
          Real.pi ^ 2 / (4 * (p : ℝ) ^ 2) := by field_simp; ring
    rw [e]; linarith
  calc |χ| * |(A p i ^ 2 - 1 / (i : ℝ) ^ 2) * c + (c - o) / (i : ℝ) ^ 2|
      ≤ 1 * ((Real.pi ^ 3 / 6 + Real.pi ^ 6 / 576 + Real.pi ^ 2 / 4) / (p : ℝ) ^ 2) :=
        mul_le_mul hχ hin (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Steps (a_i → 1/i, c_i → [i odd]) together. -/
theorem sum_A_sq_c_ge (h4 : p % 4 = 1) :
    ∑ i ∈ Icc 1 (qq p), (if Odd i then (chi p i : ℝ) / (i : ℝ) ^ 2 else 0) -
        (Real.pi ^ 3 / 12 + Real.pi ^ 6 / 1152 + Real.pi ^ 2 / 8) / p ≤
      ∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) * A p i ^ 2 *
        ((1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2) := by
  have hp0 := p_pos_real (p := p)
  set e : ℝ := (Real.pi ^ 3 / 6 + Real.pi ^ 6 / 576 + Real.pi ^ 2 / 4) / (p : ℝ) ^ 2
  have hsum : ∑ i ∈ Icc 1 (qq p), ((if Odd i then (chi p i : ℝ) / (i : ℝ) ^ 2 else 0) - e) ≤
      ∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) * A p i ^ 2 *
        ((1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2) := by
    refine sum_le_sum (fun i hi => ?_)
    have hb := term_bound (p := p) (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    have := (abs_le.mp hb).1
    linarith
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  have hq : ((qq p + 1 - 1 : ℕ) : ℝ) ≤ p / 2 := by
    have : 2 * qq p ≤ p := by unfold qq; omega
    have h' : (2 * (qq p : ℝ)) ≤ p := by exact_mod_cast this
    simp only [Nat.add_sub_cancel]; linarith
  have he0 : 0 ≤ e := by positivity
  have hqe : ((qq p + 1 - 1 : ℕ) : ℝ) * e ≤
      (Real.pi ^ 3 / 12 + Real.pi ^ 6 / 1152 + Real.pi ^ 2 / 8) / p := by
    calc ((qq p + 1 - 1 : ℕ) : ℝ) * e ≤ p / 2 * e := mul_le_mul_of_nonneg_right hq he0
      _ = _ := by simp only [e]; field_simp; ring
  linarith

omit hp in
/-- The error constant is below `0.0018` for `p ≥ 2601`. -/
theorem err_small (hp : 2601 ≤ p) :
    (Real.pi ^ 3 / 12 + Real.pi ^ 6 / 1152 + Real.pi ^ 2 / 8) / p ≤ 0.0018 := by
  have hp0 : (2601 : ℝ) ≤ p := by exact_mod_cast hp
  have hpi := Real.pi_pos
  have h1 := Real.pi_lt_d4
  have h2 : Real.pi ^ 2 < 9.87 := by nlinarith
  have h3 : Real.pi ^ 3 < 31.01 := by nlinarith
  have h6 : Real.pi ^ 6 < 962 := by
    have : Real.pi ^ 6 = (Real.pi ^ 3) ^ 2 := by ring
    rw [this]; nlinarith [pow_pos hpi 3]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Section 3 lower bound.** For prime `p ≡ 1 (mod 4)`, `p ≥ 2601`:
`B_1 = π² K(p,1)/p^{3/2} ≥ π²/12 - 0.012`. -/
theorem B1_lower (h4 : p % 4 = 1) (hp : 2601 ≤ p) :
    Real.pi ^ 2 / 12 - 0.012 ≤ Real.pi ^ 2 * (K p 1 : ℝ) / (p * Real.sqrt p) := by
  have hp0 := p_pos_real (p := p)
  have hpi := Real.pi_pos
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hK := K1_lower (p := p) h4 (by omega)
  have hS := sum_A_sq_c_ge (p := p) h4
  have hq200 : 200 ≤ qq p := by unfold qq; omega
  have hconv := conv_ineq (p := p) (qq p)
  have hLam := Lam_lower hq200
  have hIcc : ∑ i ∈ Icc 1 (qq p), (if Odd i then (chi p i : ℝ) / (i : ℝ) ^ 2 else 0) =
      ∑ n ∈ Ioc 0 (qq p), Fw p n := by
    have : Icc 1 (qq p) = Ioc 0 (qq p) := by ext x; simp; omega
    rw [this]; rfl
  have herr := err_small (p := p) hp
  set SS := ∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) * A p i ^ 2 *
        ((1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2)
  have hSS : 0.8157 ≤ SS := by linarith
  have habs : |SS| = SS := abs_of_pos (by linarith)
  rw [habs] at hK
  have hB : SS ≤ Real.pi ^ 2 * (K p 1 : ℝ) / (p * Real.sqrt p) := by
    rw [le_div_iff₀ (by positivity)]
    have : p * Real.sqrt p / Real.pi ^ 2 * SS ≤ K p 1 := hK
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith
  have h1 := Real.pi_lt_d4
  have h2 : Real.pi ^ 2 < 9.8697 := by nlinarith
  linarith

end LegendreStride
