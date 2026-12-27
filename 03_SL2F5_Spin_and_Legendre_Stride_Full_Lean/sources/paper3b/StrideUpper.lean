module

public import StrideLower
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-!
# Paper 3B, Section 4 — upper bound for `h ≢ 0, ±1` and Theorem 1 for `p ≥ 2601`

From bound (1): `B_h ≤ ∑_{i ≤ q} a_i a_{j(i)} |sin(π j(i) δ/p)|` with `j(i) = |h i|_p`.

* `E3_bound` : replacing `a_i a_{j(i)}` by `1/(i j(i))` costs at most `0.0093`.
* `collinear` : the `M = 36` determinant argument (`p > 2·36² = 2592`).
* `interior_cases` : interior points are multiples `r(a,b)`; `ab = 1` forces `h = ±1`,
  `ab = 2` forces `h ∈ {±2, ±2⁻¹}`, otherwise the interior sum is `≤ (∑_{r ≤ 36} r⁻²)/3`.
* `tail_bound` : rearrangement (Abel summation) bound `≤ H_36/36` for each tail.
* `special_sum` : the `h ≡ ±2, ±2⁻¹` case via `|sin x| + |sin 2x|/4 ≤ 9/8`.
* `Bh_upper` : `B_h ≤ 0.7838`;  `theorem1_large` : `K(p,h) < K(p,1)`.
-/

namespace LegendreStride

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Harmonic sums -/

/-- `H_n = ∑_{r=1}^n 1/r`. -/
noncomputable def harm (n : ℕ) : ℝ := ∑ r ∈ Icc 1 n, 1 / (r : ℝ)

theorem harm_nonneg (n : ℕ) : 0 ≤ harm n := sum_nonneg (fun _ _ => by positivity)

theorem harm_mono {m n : ℕ} (h : m ≤ n) : harm m ≤ harm n :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (fun _ _ _ => by positivity)

theorem harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℝ) + 1) := by
  unfold harm; rw [sum_Icc_succ_top (by omega)]; push_cast; ring

theorem harm_le_log : ∀ n, 1 ≤ n → harm n ≤ 1 + Real.log n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [harm]
  | succ n hn ih =>
    rw [harm_succ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / (n + 1) by positivity)
    rw [Real.log_div hn0.ne' (by positivity)] at hl
    have e : (n : ℝ) / (n + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp; ring
    push_cast
    linarith

theorem log_1300_lt : Real.log 1300 < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
    have := Real.add_one_le_exp (1 / 8 : ℝ); linarith
  have h2 : Real.exp 8 = Real.exp (1 / 8) ^ 64 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (1300 : ℝ) < (9 / 8) ^ 64 := by norm_num
    _ ≤ Real.exp (1 / 8) ^ 64 := pow_le_pow_left₀ (by norm_num) h1 64

theorem log_le_lin {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 1300 + 7 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 1300 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith [log_1300_lt]

theorem harm_le_lin {n : ℕ} (hn : 1 ≤ n) : harm n ≤ (n : ℝ) / 1300 + 8 := by
  have h1 := harm_le_log n hn
  have h2 := log_le_lin (show (0 : ℝ) < n by exact_mod_cast hn)
  linarith

/-- Reciprocals of distinct positive integers: `∑_{a ∈ A} 1/a ≤ H_{|A|}`. -/
theorem sum_inv_le_harm (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a) :
    ∑ a ∈ A, 1 / (a : ℝ) ≤ harm A.card := by
  induction A using Finset.induction_on_max with
  | empty => simp [harm]
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert has, card_insert_of_notMem has, harm_succ]
    have ih' := ih (fun b hb => hA b (mem_insert_of_mem hb))
    have ha1 := hA a (mem_insert_self a s)
    have hcard : s.card + 1 ≤ a := by
      have hsub : s ⊆ Icc 1 (a - 1) := by
        intro b hb
        have h1 := hlt b hb
        have h2 := hA b (mem_insert_of_mem hb)
        simp only [mem_Icc]; omega
      have := card_le_card hsub
      simp only [Nat.card_Icc] at this
      omega
    have : 1 / (a : ℝ) ≤ 1 / ((s.card : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hcard
    linarith

/-- Abel summation: `x` antitone and nonnegative, prefix sums of `y` below those of `z`. -/
theorem abel_le (x y z : ℕ → ℝ) (hx : Antitone x) (hx0 : ∀ r, 0 ≤ x r) (n : ℕ)
    (hpre : ∀ k ≤ n, ∑ r ∈ Icc 1 k, y r ≤ ∑ r ∈ Icc 1 k, z r) :
    ∑ r ∈ Icc 1 n, x r * y r ≤ ∑ r ∈ Icc 1 n, x r * z r := by
  have key : ∀ m, m ≤ n →
      x m * ∑ r ∈ Icc 1 m, (z r - y r) ≤ ∑ r ∈ Icc 1 m, x r * (z r - y r) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), mul_add]
      have hD : 0 ≤ ∑ r ∈ Icc 1 m, (z r - y r) := by
        rw [sum_sub_distrib]; linarith [hpre m (by omega)]
      have hxx : x (m + 1) ≤ x m := hx (Nat.le_succ m)
      have := ih (by omega)
      nlinarith [mul_le_mul_of_nonneg_right hxx hD]
  have h1 := key n le_rfl
  have hD : 0 ≤ ∑ r ∈ Icc 1 n, (z r - y r) := by
    rw [sum_sub_distrib]; linarith [hpre n le_rfl]
  have h2 : 0 ≤ x n * ∑ r ∈ Icc 1 n, (z r - y r) := mul_nonneg (hx0 n) hD
  have h3 : ∑ r ∈ Icc 1 n, x r * (z r - y r) =
      ∑ r ∈ Icc 1 n, x r * z r - ∑ r ∈ Icc 1 n, x r * y r := by
    rw [← sum_sub_distrib]; exact sum_congr rfl (fun r _ => by ring)
  linarith

theorem sum_shift_harm (M n : ℕ) :
    ∑ r ∈ Icc 1 n, 1 / ((M : ℝ) + r) = harm (M + n) - harm M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, show M + (n + 1) = (M + n) + 1 by ring, harm_succ]
    push_cast; ring

/-- `∑_{r=1}^n 1/((M+r) r) ≤ H_M/M`. -/
theorem sum_inv_shift_le {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    ∑ r ∈ Icc 1 n, 1 / (((M : ℝ) + r) * r) ≤ harm M / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ∀ r ∈ Icc 1 n, 1 / (((M : ℝ) + r) * r) =
      (1 / (M : ℝ)) * (1 / (r : ℝ) - 1 / ((M : ℝ) + r)) := by
    intro r hr
    have : (1 : ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp hr).1
    field_simp; ring
  rw [sum_congr rfl e, ← mul_sum, sum_sub_distrib, sum_shift_harm]
  have hmono : harm n ≤ harm (M + n) := harm_mono (by omega)
  have hh : ∑ r ∈ Icc 1 n, 1 / (r : ℝ) = harm n := rfl
  rw [hh]
  have hX : harm n - (harm (M + n) - harm M) ≤ harm M := by linarith
  have h1M : 0 ≤ 1 / (M : ℝ) := by positivity
  calc _ = (1 / (M : ℝ)) * (harm n - (harm (M + n) - harm M)) := by ring
    _ ≤ (1 / (M : ℝ)) * harm M := mul_le_mul_of_nonneg_left hX h1M
    _ = harm M / M := by ring

/-- **Tail bound** (rearrangement): for `σ` injective and positive on `(M, q]`,
`∑_{M < i ≤ q} 1/(i σ(i)) ≤ H_M/M`. -/
theorem tail_bound {M q : ℕ} (hM : 1 ≤ M) (σ : ℕ → ℕ) (hinj : Set.InjOn σ (Icc (M + 1) q))
    (hpos : ∀ i ∈ Icc (M + 1) q, 1 ≤ σ i) :
    ∑ i ∈ Icc (M + 1) q, 1 / ((i : ℝ) * σ i) ≤ harm M / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases Nat.lt_or_ge q M with hqM | hqM
  · rw [Icc_eq_empty (by omega), sum_empty]
    exact div_nonneg (harm_nonneg M) hM0.le
  set n := q - M with hn
  have hre : Icc (M + 1) q = (Icc 1 n).map (addLeftEmbedding M) := by
    rw [map_add_left_Icc, show M + n = q by omega]
  rw [hre, sum_map]
  simp only [addLeftEmbedding_apply]
  have hrw : ∀ r ∈ Icc 1 n, 1 / (((M + r : ℕ) : ℝ) * σ (M + r)) =
      (1 / ((M : ℝ) + r)) * (1 / (σ (M + r) : ℝ)) := by
    intro r _; push_cast; field_simp
  rw [sum_congr rfl hrw]
  have hab := abel_le (fun r => 1 / ((M : ℝ) + r)) (fun r => 1 / (σ (M + r) : ℝ))
    (fun r => 1 / (r : ℝ))
    (by
      intro a b hab
      apply one_div_le_one_div_of_le (by positivity)
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith)
    (fun r => by positivity) n
    (by
      intro k hk
      have hinj' : Set.InjOn (fun r => σ (M + r)) ↑(Icc 1 k) := by
        intro a ha b hb hab
        have ha' := mem_Icc.mp ha
        have hb' := mem_Icc.mp hb
        have := hinj (by simp only [coe_Icc, Set.mem_Icc]; omega)
          (by simp only [coe_Icc, Set.mem_Icc]; omega) hab
        omega
      rw [← sum_image (f := fun (a : ℕ) => 1 / (a : ℝ)) hinj']
      refine (sum_inv_le_harm _ ?_).trans ?_
      · intro a ha
        obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
        have hr' := mem_Icc.mp hr
        exact hpos _ (by simp only [mem_Icc]; omega)
      · have h1 := card_image_le (s := Icc 1 k) (f := fun r => σ (M + r))
        simp only [Nat.card_Icc] at h1
        exact harm_mono (by omega))
  refine hab.trans ?_
  have := sum_inv_shift_le hM n
  refine le_trans (le_of_eq ?_) this
  refine sum_congr rfl (fun r _ => ?_)
  field_simp

/-! ### Explicit constants -/

theorem sum_inv_sq_36 : ∑ r ∈ Icc (1 : ℕ) 36, 1 / (r : ℝ) ^ 2 ≤ 1.6176 := by
  rw [show Icc 1 36 = Ico 1 37 from rfl, Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem harm_36 : harm 36 ≤ 4.1746 := by
  unfold harm
  rw [show Icc 1 36 = Ico 1 37 from rfl, Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem Icc_one_eq_Ioc (n : ℕ) : Icc 1 n = Ioc 0 n := by ext; simp; omega

theorem inv_sq_sum_le (N : ℕ) : ∑ b ∈ Icc 1 N, 1 / (b : ℝ) ^ 2 ≤ 1.6176 + 1 / 36 := by
  rcases Nat.lt_or_ge N 36 with hN | hN
  · have := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (a := 1) hN.le)
      (fun (i : ℕ) _ _ => (by positivity : (0 : ℝ) ≤ 1 / (i : ℝ) ^ 2))
    linarith [sum_inv_sq_36]
  · rw [Icc_one_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le 36) hN, ← Icc_one_eq_Ioc]
    have h1 := inv_sq_tail (A := 36) (by norm_num) N hN
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    push_cast at h1
    linarith [sum_inv_sq_36]

/-- `|sin x| + |sin 2x|/4 ≤ 9/8`. -/
theorem nine_eighths (x : ℝ) : |Real.sin x| + |Real.sin (2 * x)| / 4 ≤ 9 / 8 := by
  rw [Real.sin_two_mul, abs_mul, abs_mul, abs_two]
  have hst : |Real.sin x| ^ 2 + |Real.cos x| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]; exact Real.sin_sq_add_cos_sq x
  set s := |Real.sin x|
  set t := |Real.cos x|
  have hs0 : 0 ≤ s := abs_nonneg _
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 := by nlinarith
  have hc : 0 < s + (1 - t ^ 2 / 2) := by nlinarith
  have hs : s ≤ 1 - t ^ 2 / 2 := by nlinarith [sq_nonneg (t ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ 1 + t / 2), sq_nonneg (t - 1 / 2),
    pow_nonneg ht0 3]

/-- Head sum: `∑_{b ≤ N} |sin(bx)|/b² ≤ 9/8 + (1.6176 + 1/36 - 5/4)`. -/
theorem head_bound (x : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ b ∈ Icc 1 N, |Real.sin (b * x)| / (b : ℝ) ^ 2 ≤ 9 / 8 + (1.6176 + 1 / 36 - 5 / 4) := by
  have hsplit : ∀ F : ℕ → ℝ, ∑ b ∈ Icc 1 N, F b = F 1 + F 2 + ∑ b ∈ Ioc 2 N, F b := by
    intro F
    rw [Icc_one_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le 2) hN]
    simp [Finset.sum_Ioc_succ_top]
  rw [hsplit]
  have h12 := nine_eighths x
  have hrest : ∑ b ∈ Ioc 2 N, |Real.sin (b * x)| / (b : ℝ) ^ 2 ≤ ∑ b ∈ Ioc 2 N, 1 / (b : ℝ) ^ 2 :=
    sum_le_sum (fun b _ => div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
  have hall := inv_sq_sum_le N
  rw [hsplit (fun b => 1 / (b : ℝ) ^ 2)] at hall
  norm_num at hall h12 hrest ⊢
  linarith

/-! ### The residue map `j(i) = |h i|_p` -/

omit hp in
theorem two_qq_add_one (h4 : p % 4 = 1) : 2 * qq p + 1 = p := by unfold qq; omega

theorem cast_ne_zero_of_lt {i : ℕ} (h1 : 1 ≤ i) (h2 : i < p) : (i : ZMod p) ≠ 0 := by
  intro h
  rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt h2] at h
  omega

theorem eq_of_cast_pm (h4 : p % 4 = 1) {a b : ℕ} (ha : a ∈ Icc 1 (qq p)) (hb : b ∈ Icc 1 (qq p))
    (h : (a : ZMod p) = b ∨ (a : ZMod p) = -b) : a = b := by
  have hq := two_qq_add_one (p := p) h4
  have ha' := mem_Icc.mp ha
  have hb' := mem_Icc.mp hb
  rcases h with e | e
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  · exfalso
    have e2 : ((a + b : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by push_cast; rw [e]; ring
    rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at e2
    omega

theorem jj_mem (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) {i : ℕ} (hi : i ∈ Icc 1 (qq p)) :
    jj p h i ∈ Icc 1 (qq p) := by
  have hq := two_qq_add_one (p := p) h4
  have hi' := mem_Icc.mp hi
  have hne : h * (i : ZMod p) ≠ 0 := mul_ne_zero hh (cast_ne_zero_of_lt hi'.1 (by omega))
  have hv : (h * (i : ZMod p)).val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero _).mp h0)
  have hvl := ZMod.val_lt (h * (i : ZMod p))
  unfold jj qq at *
  simp only [mem_Icc]
  split_ifs <;> omega

theorem jj_eq_of_cast (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) {i b : ℕ} (hi : i ∈ Icc 1 (qq p))
    (hb : b ∈ Icc 1 (qq p)) (hc : (b : ZMod p) = h * i ∨ (b : ZMod p) = -(h * i)) : jj p h i = b := by
  apply eq_of_cast_pm h4 (jj_mem h4 hh hi) hb
  rcases jj_cast h i with e | e <;> rcases hc with f | f
  · left; rw [e, f]
  · right; rw [e, f, neg_neg]
  · right; rw [e, f]
  · left; rw [e, f]

theorem jj_inv (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) {i : ℕ} (hi : i ∈ Icc 1 (qq p)) :
    jj p h⁻¹ (jj p h i) = i := by
  apply jj_eq_of_cast h4 (inv_ne_zero hh) (jj_mem h4 hh hi) hi
  rcases jj_cast h i with e | e
  · left; rw [e, inv_mul_cancel_left₀ hh]
  · right; rw [e, mul_neg, inv_mul_cancel_left₀ hh, neg_neg]

theorem jj_injOn (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) :
    Set.InjOn (jj p h) ↑(Icc 1 (qq p)) := by
  intro a ha b hb hab
  rw [← jj_inv h4 hh (mem_coe.mp ha), ← jj_inv h4 hh (mem_coe.mp hb), hab]

/-- `J2 b = |2b|_p`. -/
def J2 (p : ℕ) (b : ℕ) : ℕ := if 2 * b ≤ (p - 1) / 2 then 2 * b else p - 2 * b

omit hp in
theorem J2_mem (h4 : p % 4 = 1) {b : ℕ} (hb : b ∈ Icc 1 (qq p)) : J2 p b ∈ Icc 1 (qq p) := by
  have hq := two_qq_add_one (p := p) h4
  have hb' := mem_Icc.mp hb
  unfold J2 qq at *
  simp only [mem_Icc]
  split_ifs <;> omega

theorem jj_two (h4 : p % 4 = 1) {h : ZMod p} (h2 : h = 2 ∨ h = -2) {i : ℕ} (hi : i ∈ Icc 1 (qq p)) :
    jj p h i = J2 p i := by
  have hh : h ≠ 0 := by
    have hp2 : (2 : ZMod p) ≠ 0 := by
      have := cast_ne_zero_of_lt (p := p) (i := 2) (by norm_num)
        (by have := two_qq_add_one (p := p) h4; have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2; omega)
      simpa using this
    rcases h2 with e | e <;> rw [e]
    · exact hp2
    · exact neg_ne_zero.mpr hp2
  apply jj_eq_of_cast h4 hh hi (J2_mem h4 hi)
  have hq := two_qq_add_one (p := p) h4
  have hi' := mem_Icc.mp hi
  unfold J2
  split_ifs with hc
  · push_cast
    rcases h2 with e | e <;> rw [e]
    · left; ring
    · right; ring
  · rw [Nat.cast_sub (by unfold qq at *; omega), ZMod.natCast_self]
    push_cast
    rcases h2 with e | e <;> rw [e]
    · right; ring
    · left; ring

/-! ### The `M = 36` determinant argument -/

theorem collinear (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0) {i i' : ℕ}
    (hi : i ∈ Icc 1 36) (hi' : i' ∈ Icc 1 36) (hj : jj p h i ≤ 36) (hj' : jj p h i' ≤ 36) :
    jj p h i * i' = jj p h i' * i := by
  have hq := two_qq_add_one (p := p) h4
  have hiq : i ∈ Icc 1 (qq p) := by simp only [mem_Icc] at hi ⊢; omega
  have hiq' : i' ∈ Icc 1 (qq p) := by simp only [mem_Icc] at hi' ⊢; omega
  have hj1 := (mem_Icc.mp (jj_mem h4 hh hiq)).1
  have hj1' := (mem_Icc.mp (jj_mem h4 hh hiq')).1
  have hi1 := mem_Icc.mp hi
  have hi1' := mem_Icc.mp hi'
  have hb1 : jj p h i * i' ≤ 36 * 36 := Nat.mul_le_mul hj hi1'.2
  have hb2 : jj p h i' * i ≤ 36 * 36 := Nat.mul_le_mul hj' hi1.2
  have key : ((jj p h i * i' : ℕ) : ZMod p) = ((jj p h i' * i : ℕ) : ZMod p) ∨
      ((jj p h i * i' : ℕ) : ZMod p) = -((jj p h i' * i : ℕ) : ZMod p) := by
    push_cast
    rcases jj_cast h i with e | e <;> rcases jj_cast h i' with f | f <;> rw [e, f]
    · left; ring
    · right; ring
    · right; ring
    · left; ring
  rcases key with e | e
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  · exfalso
    have e2 : ((jj p h i * i' + jj p h i' * i : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
      push_cast; push_cast at e; rw [e]; ring
    rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at e2
    have : 1 ≤ jj p h i * i' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega

/-- Interior points `(i, j(i)) ∈ [1,36]²`: either `h ∈ {±1, ±2, ±2⁻¹}` or the interior sum is small. -/
theorem interior_cases (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0) :
    h = 1 ∨ h = -1 ∨ h = 2 ∨ h = -2 ∨ 2 * h = 1 ∨ 2 * h = -1 ∨
      ∑ i ∈ (Icc 1 36).filter (fun i => jj p h i ≤ 36), 1 / ((i : ℝ) * jj p h i) ≤ 1.6176 / 3 := by
  set I := (Icc 1 36).filter (fun i => jj p h i ≤ 36) with hIdef
  have hq := two_qq_add_one (p := p) h4
  rcases I.eq_empty_or_nonempty with hI | hI
  · right; right; right; right; right; right
    rw [hI, sum_empty]; norm_num
  obtain ⟨i₀, hi₀⟩ := hI
  have hi₀' := mem_filter.mp hi₀
  have hi₀q : i₀ ∈ Icc 1 (qq p) := by have := mem_Icc.mp hi₀'.1; simp only [mem_Icc]; omega
  set j₀ := jj p h i₀ with hj₀
  have hj₀1 : 1 ≤ j₀ := (mem_Icc.mp (jj_mem h4 hh hi₀q)).1
  have hi₀1 : 1 ≤ i₀ := (mem_Icc.mp hi₀'.1).1
  set g := Nat.gcd i₀ j₀ with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set a := i₀ / g with ha
  set b := j₀ / g with hb
  have hia : i₀ = a * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left i₀ j₀)).symm
  have hjb : j₀ = b * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right i₀ j₀)).symm
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg0
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at hia; omega
    · exact h0
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, zero_mul] at hjb; omega
    · exact h0
  -- every interior point is `r (a, b)`
  have hstruct : ∀ i ∈ I, a ∣ i ∧ jj p h i = b * (i / a) := by
    intro i hi
    have hi' := mem_filter.mp hi
    have hcol := collinear h4 hp hh hi'.1 hi₀'.1 hi'.2 hi₀'.2
    rw [← hj₀, hia, hjb] at hcol
    have h1 : jj p h i * a = b * i := by
      apply Nat.eq_of_mul_eq_mul_right hg0
      calc jj p h i * a * g = jj p h i * (a * g) := by ring
        _ = b * g * i := hcol
        _ = b * i * g := by ring
    have hdvd : a ∣ i := hcop.dvd_of_dvd_mul_left ⟨jj p h i, by rw [← h1]; ring⟩
    refine ⟨hdvd, ?_⟩
    obtain ⟨r, hr⟩ := hdvd
    have ha0 : 0 < a := by omega
    have hdiv : i / a = r := by rw [hr, Nat.mul_div_cancel_left r ha0]
    rw [hdiv]
    apply Nat.eq_of_mul_eq_mul_right ha0
    rw [h1, hr]; ring
  -- casts at the base point
  have hcast : (b : ZMod p) = h * a ∨ (b : ZMod p) = -(h * a) := by
    have hgz : (g : ZMod p) ≠ 0 := cast_ne_zero_of_lt (by omega)
      (by have : g ≤ i₀ := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
          have := mem_Icc.mp hi₀'.1; omega)
    rcases jj_cast h i₀ with e | e
    · left
      rw [← hj₀, hjb, hia] at e
      push_cast at e
      exact mul_right_cancel₀ hgz (by rw [e]; ring)
    · right
      rw [← hj₀, hjb, hia] at e
      push_cast at e
      exact mul_right_cancel₀ hgz (by rw [e]; ring)
  rcases Nat.lt_or_ge (a * b) 3 with hab | hab
  · -- `ab ≤ 2`
    have ha2 : a ≤ 2 := by nlinarith
    have hb2 : b ≤ 2 := by nlinarith
    interval_cases a <;> interval_cases b <;> simp at hab
    · -- (1,1)
      rcases hcast with e | e
      · left; push_cast at e; rw [mul_one] at e; exact e.symm
      · right; left; push_cast at e; rw [mul_one] at e; rw [← neg_neg h, ← e]
    · -- (1,2)
      rcases hcast with e | e
      · right; right; left; push_cast at e; rw [mul_one] at e; exact e.symm
      · right; right; right; left; push_cast at e; rw [mul_one] at e; rw [← neg_neg h, ← e]
    · -- (2,1)
      rcases hcast with e | e
      · right; right; right; right; left; push_cast at e; rw [e]; ring
      · right; right; right; right; right; left; push_cast at e
        rw [show (2 : ZMod p) * h = -(-(h * 2)) by ring, ← e]
  · -- `ab ≥ 3`
    right; right; right; right; right; right
    have hab' : (3 : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast hab
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
    have hterm : ∀ i ∈ I, 1 / ((i : ℝ) * jj p h i) = 1 / ((a : ℝ) * b) * (1 / (((i / a : ℕ) : ℝ)) ^ 2) := by
      intro i hi
      obtain ⟨hdvd, hj⟩ := hstruct i hi
      obtain ⟨r, hr⟩ := hdvd
      have ha0' : 0 < a := by omega
      rw [hj, hr, Nat.mul_div_cancel_left r ha0']
      push_cast
      field_simp
    rw [sum_congr rfl hterm, ← mul_sum]
    have hinj : Set.InjOn (fun i => i / a) ↑I := by
      intro x hx y hy hxy
      obtain ⟨rx, hrx⟩ := (hstruct x (mem_coe.mp hx)).1
      obtain ⟨ry, hry⟩ := (hstruct y (mem_coe.mp hy)).1
      have ha0' : 0 < a := by omega
      simp only at hxy
      rw [hrx, hry, Nat.mul_div_cancel_left _ ha0', Nat.mul_div_cancel_left _ ha0'] at hxy
      rw [hrx, hry, hxy]
    rw [← sum_image (f := fun r => 1 / ((r : ℕ) : ℝ) ^ 2) hinj]
    have hsub : I.image (fun i => i / a) ⊆ Icc 1 36 := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      have hi' := mem_Icc.mp (mem_filter.mp hi).1
      obtain ⟨r, hr⟩ := (hstruct i hi).1
      have ha0' : 0 < a := by omega
      simp only [mem_Icc]
      rw [hr, Nat.mul_div_cancel_left _ ha0']
      constructor
      · rcases Nat.eq_zero_or_pos r with h0 | h0
        · rw [h0, mul_zero] at hr; omega
        · exact h0
      · nlinarith
    have hS := sum_le_sum_of_subset_of_nonneg hsub
      (fun (i : ℕ) _ _ => (by positivity : (0 : ℝ) ≤ 1 / ((i : ℕ) : ℝ) ^ 2))
    have h36 := sum_inv_sq_36
    have hS0 : 0 ≤ ∑ r ∈ I.image (fun i => i / a), 1 / ((r : ℕ) : ℝ) ^ 2 :=
      sum_nonneg (fun _ _ => by positivity)
    calc 1 / ((a : ℝ) * b) * ∑ r ∈ I.image (fun i => i / a), 1 / ((r : ℕ) : ℝ) ^ 2
        ≤ 1 / 3 * 1.6176 := by
          apply mul_le_mul (one_div_le_one_div_of_le (by norm_num) hab') (by linarith) hS0
            (by norm_num)
      _ = 1.6176 / 3 := by ring

/-! ### The special strides `h ≡ ±2, ±2⁻¹` -/

omit hp in
theorem special_sum (h4 : p % 4 = 1) (hp : 2601 ≤ p) (x : ℝ) (w : ℕ → ℝ)
    (hw1 : ∀ b, w b ≤ 1) (hwx : ∀ b, 2 * b ≤ qq p → w b = |Real.sin (b * x)|) :
    ∑ b ∈ Icc 1 (qq p), w b / ((b : ℝ) * J2 p b) ≤ 0.7745 := by
  have hq := two_qq_add_one (p := p) h4
  set k := qq p / 2 with hk
  have hqk : qq p = 2 * k := by unfold qq at *; omega
  have hk650 : 650 ≤ k := by omega
  rw [Icc_one_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le k) (by omega : k ≤ qq p)]
  -- head
  have hhead : ∑ b ∈ Ioc 0 k, w b / ((b : ℝ) * J2 p b) =
      (1 / 2) * ∑ b ∈ Icc 1 k, |Real.sin (b * x)| / (b : ℝ) ^ 2 := by
    rw [Icc_one_eq_Ioc, mul_sum]
    refine sum_congr rfl (fun b hb => ?_)
    have hb' := mem_Ioc.mp hb
    have hJ : J2 p b = 2 * b := by unfold J2; rw [ite_eq_left (by unfold qq at hqk; omega)]
    rw [hJ, hwx b (by omega)]
    push_cast
    have : (0 : ℝ) < b := by exact_mod_cast hb'.1
    field_simp
  have hH := head_bound x (N := k) (by omega)
  -- tail
  have htail : ∑ b ∈ Ioc k (qq p), w b / ((b : ℝ) * J2 p b) ≤
      (1 / (k : ℝ)) * ∑ b ∈ Ioc k (qq p), 1 / ((p - 2 * b : ℕ) : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum (fun b hb => ?_)
    have hb' := mem_Ioc.mp hb
    have hJ : J2 p b = p - 2 * b := by unfold J2; rw [ite_eq_right (by unfold qq at hqk; omega)]
    rw [hJ]
    have hJ1 : (1 : ℝ) ≤ ((p - 2 * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 2 * b)
    have hbk : (k : ℝ) ≤ b := by exact_mod_cast hb'.1.le
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    calc w b / ((b : ℝ) * ((p - 2 * b : ℕ) : ℝ)) ≤ 1 / ((b : ℝ) * ((p - 2 * b : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (hw1 b) (by positivity)
      _ ≤ 1 / ((k : ℝ) * ((p - 2 * b : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hbk (by positivity))
      _ = 1 / (k : ℝ) * (1 / ((p - 2 * b : ℕ) : ℝ)) := by field_simp
  have hdist : ∑ b ∈ Ioc k (qq p), 1 / ((p - 2 * b : ℕ) : ℝ) ≤ harm (qq p) := by
    have hinj : Set.InjOn (fun b => p - 2 * b) ↑(Ioc k (qq p)) := by
      intro a ha c hc hac
      have ha' := mem_Ioc.mp (mem_coe.mp ha)
      have hc' := mem_Ioc.mp (mem_coe.mp hc)
      simp only at hac
      omega
    rw [← sum_image (f := fun (a : ℕ) => 1 / (a : ℝ)) hinj]
    refine (sum_inv_le_harm _ ?_).trans (harm_mono ?_)
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      have := mem_Ioc.mp hb; omega
    · have := card_image_le (s := Ioc k (qq p)) (f := fun b => p - 2 * b)
      simp only [Nat.card_Ioc] at this; omega
  have hharm := harm_le_lin (n := qq p) (by omega)
  have hqk' : ((qq p : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hqk
  have hk0 : (650 : ℝ) ≤ k := by exact_mod_cast hk650
  have htail2 : (1 / (k : ℝ)) * ∑ b ∈ Ioc k (qq p), 1 / ((p - 2 * b : ℕ) : ℝ) ≤ 0.013847 := by
    calc (1 / (k : ℝ)) * ∑ b ∈ Ioc k (qq p), 1 / ((p - 2 * b : ℕ) : ℝ)
        ≤ (1 / (k : ℝ)) * ((qq p : ℝ) / 1300 + 8) :=
          mul_le_mul_of_nonneg_left (hdist.trans hharm) (by positivity)
      _ = 2 / 1300 + 8 / k := by rw [hqk']; field_simp
      _ ≤ 2 / 1300 + 8 / 650 := by
          have : 8 / (k : ℝ) ≤ 8 / 650 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk0
          linarith
      _ ≤ 0.013847 := by norm_num
  rw [hhead]
  norm_num at hH ⊢
  linarith

/-! ### Error from `a_i a_j → 1/(ij)` -/

theorem E3_bound (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0) (w : ℕ → ℝ)
    (hw1 : ∀ i, w i ≤ 1) :
    ∑ i ∈ Icc 1 (qq p), A p i * A p (jj p h i) * w i ≤
      ∑ i ∈ Icc 1 (qq p), w i / ((i : ℝ) * jj p h i) + 0.0093 := by
  have hq := two_qq_add_one (p := p) h4
  have hp0 := p_pos_real (p := p)
  have hpi := Real.pi_pos
  set κ := Real.pi ^ 3 / 24 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- `a_i - 1/i ≤ κ/p` on `[1, q]`
  have hdl : ∀ i ∈ Icc 1 (qq p), 1 / (i : ℝ) ≤ A p i ∧ A p i - 1 / i ≤ κ / p := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have h2i : 2 * i ≤ p := by omega
    obtain ⟨h1, h2⟩ := A_bounds hi'.1 h2i
    refine ⟨h1, h2.trans ?_⟩
    rw [hκ, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * i : ℝ) ≤ p := by exact_mod_cast h2i
    have h3 : 0 ≤ Real.pi ^ 3 := by positivity
    nlinarith [mul_nonneg (mul_nonneg h3 hp0.le) (by linarith : (0 : ℝ) ≤ p - 2 * i)]
  have hterm : ∀ i ∈ Icc 1 (qq p), A p i * A p (jj p h i) * w i - w i / ((i : ℝ) * jj p h i) ≤
      κ / p * (1 / (i : ℝ) + 1 / (jj p h i : ℝ)) + (κ / p) ^ 2 := by
    intro i hi
    have hj := jj_mem h4 hh hi
    obtain ⟨hA1, hA2⟩ := hdl i hi
    obtain ⟨hB1, hB2⟩ := hdl _ hj
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
    have hj0 : (0 : ℝ) < jj p h i := by exact_mod_cast (mem_Icc.mp hj).1
    set x := A p i - 1 / i with hx
    set y := A p (jj p h i) - 1 / (jj p h i : ℝ) with hy
    have hx0 : 0 ≤ x := by rw [hx]; linarith
    have hy0 : 0 ≤ y := by rw [hy]; linarith
    have hprod : A p i * A p (jj p h i) - 1 / ((i : ℝ) * jj p h i) =
        x * (1 / (jj p h i : ℝ)) + y * (1 / (i : ℝ)) + x * y := by
      rw [hx, hy]; field_simp; ring
    have hpos : 0 ≤ A p i * A p (jj p h i) - 1 / ((i : ℝ) * jj p h i) := by
      rw [hprod]; positivity
    have hw : A p i * A p (jj p h i) * w i - w i / ((i : ℝ) * jj p h i) ≤
        A p i * A p (jj p h i) - 1 / ((i : ℝ) * jj p h i) := by
      have e : A p i * A p (jj p h i) * w i - w i / ((i : ℝ) * jj p h i) =
          w i * (A p i * A p (jj p h i) - 1 / ((i : ℝ) * jj p h i)) := by ring
      rw [e]; exact mul_le_of_le_one_left hpos (hw1 i)
    refine hw.trans ?_
    rw [hprod]
    have h1 : x * (1 / (jj p h i : ℝ)) ≤ κ / p * (1 / (jj p h i : ℝ)) :=
      mul_le_mul_of_nonneg_right hA2 (by positivity)
    have h2 : y * (1 / (i : ℝ)) ≤ κ / p * (1 / (i : ℝ)) :=
      mul_le_mul_of_nonneg_right hB2 (by positivity)
    have h3 : x * y ≤ (κ / p) ^ 2 := by
      rw [sq]; exact mul_le_mul hA2 hB2 hy0 (by positivity)
    nlinarith
  have hsum := sum_le_sum hterm
  have hsplit : ∑ i ∈ Icc 1 (qq p), (κ / p * (1 / (i : ℝ) + 1 / (jj p h i : ℝ)) + (κ / p) ^ 2) =
      κ / p * (harm (qq p) + ∑ i ∈ Icc 1 (qq p), 1 / (jj p h i : ℝ)) + ((qq p : ℕ) : ℝ) * (κ / p) ^ 2 := by
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul,
      Nat.add_sub_cancel]
    rfl
  rw [hsplit, sum_sub_distrib] at hsum
  -- `∑ 1/j(i) ≤ H_q`
  have hj : ∑ i ∈ Icc 1 (qq p), 1 / (jj p h i : ℝ) ≤ harm (qq p) := by
    rw [← sum_image (f := fun (a : ℕ) => 1 / (a : ℝ)) (jj_injOn h4 hh)]
    refine (sum_inv_le_harm _ ?_).trans (harm_mono ?_)
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact (mem_Icc.mp (jj_mem h4 hh hi)).1
    · have := card_image_le (s := Icc 1 (qq p)) (f := jj p h)
      simp only [Nat.card_Icc] at this; omega
  have hH := harm_le_lin (n := qq p) (by omega)
  have hqp : 2 * ((qq p : ℕ) : ℝ) + 1 = p := by exact_mod_cast hq
  have hp2601 : (2601 : ℝ) ≤ p := by exact_mod_cast hp
  have hκ1 : κ ≤ 1.2920 := by
    have h1 := Real.pi_lt_d4
    have : Real.pi ^ 3 < 31.008 := by nlinarith [sq_nonneg Real.pi]
    rw [hκ]; linarith
  set Q : ℝ := ((qq p : ℕ) : ℝ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set u := κ / p with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1.2920 / 2601 := by
    rw [hu, div_le_div_iff₀ hp0 (by norm_num)]; nlinarith
  have huQ : u * Q ≤ κ / 2 := by
    rw [hu, div_mul_eq_mul_div, div_le_div_iff₀ hp0 (by norm_num)]; nlinarith
  have hS : harm (qq p) + ∑ i ∈ Icc 1 (qq p), 1 / (jj p h i : ℝ) ≤ 2 * (Q / 1300 + 8) := by linarith
  have herr : u * (harm (qq p) + ∑ i ∈ Icc 1 (qq p), 1 / (jj p h i : ℝ)) + Q * u ^ 2 ≤ 0.0093 := by
    calc u * (harm (qq p) + ∑ i ∈ Icc 1 (qq p), 1 / (jj p h i : ℝ)) + Q * u ^ 2
        ≤ u * (2 * (Q / 1300 + 8)) + (u * Q) * u := by
          nlinarith [mul_le_mul_of_nonneg_left hS hu0]
      _ = (2 / 1300) * (u * Q) + 16 * u + (u * Q) * u := by ring
      _ ≤ (2 / 1300) * (κ / 2) + 16 * (1.2920 / 2601) + (κ / 2) * (1.2920 / 2601) := by
          nlinarith [mul_le_mul huQ hu1 hu0 (by positivity)]
      _ ≤ 0.0093 := by nlinarith
  linarith

/-! ### The main sum bound and Theorem 1 for `p ≥ 2601` -/

theorem partition_le {s : Finset ℕ} (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (f : ℕ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hcov : ∀ i ∈ s, P i ∨ Q i ∨ R i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s.filter P, f i + ∑ i ∈ s.filter Q, f i + ∑ i ∈ s.filter R, f i := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum (fun i hi => ?_)
  have h0 := hf i hi
  rcases hcov i hi with h | h | h <;> split_ifs <;> linarith

theorem special_inv (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0)
    (hinv2 : h⁻¹ = 2 ∨ h⁻¹ = -2) (δ : ℝ) :
    ∑ i ∈ Icc 1 (qq p), |Real.sin (Real.pi * (jj p h i) * δ / p)| / ((i : ℝ) * jj p h i) ≤ 0.7745 := by
  have hre : ∑ i ∈ Icc 1 (qq p), |Real.sin (Real.pi * (jj p h i) * δ / p)| / ((i : ℝ) * jj p h i) =
      ∑ b ∈ Icc 1 (qq p), |Real.sin (Real.pi * b * δ / p)| / ((b : ℝ) * J2 p b) := by
    apply sum_nbij' (jj p h) (jj p h⁻¹)
    · intro a ha; exact jj_mem h4 hh ha
    · intro a ha; exact jj_mem h4 (inv_ne_zero hh) ha
    · intro a ha; exact jj_inv h4 hh ha
    · intro a ha; have := jj_inv h4 (inv_ne_zero hh) ha; rwa [inv_inv] at this
    · intro a ha
      rw [← jj_two h4 hinv2 (jj_mem h4 hh ha), jj_inv h4 hh ha, mul_comm (a : ℝ)]
  rw [hre]
  exact special_sum h4 hp (Real.pi * δ / p) (fun b => |Real.sin (Real.pi * b * δ / p)|)
    (fun b => Real.abs_sin_le_one _)
    (fun b _ => by rw [show Real.pi * (b : ℝ) * δ / p = b * (Real.pi * δ / p) by ring])

theorem generic_bound (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0)
    (hint : ∑ i ∈ (Icc 1 36).filter (fun i => jj p h i ≤ 36), 1 / ((i : ℝ) * jj p h i) ≤ 1.6176 / 3)
    (δ : ℝ) :
    ∑ i ∈ Icc 1 (qq p), |Real.sin (Real.pi * (jj p h i) * δ / p)| / ((i : ℝ) * jj p h i) ≤ 0.7745 := by
  have hq := two_qq_add_one (p := p) h4
  set F : ℕ → ℝ := fun i => |Real.sin (Real.pi * (jj p h i) * δ / p)| / ((i : ℝ) * jj p h i) with hF
  have hf0 : ∀ i ∈ Icc 1 (qq p), 0 ≤ F i := fun i _ => by simp only [hF]; positivity
  have hle : ∀ i, F i ≤ 1 / ((i : ℝ) * jj p h i) := by
    intro i; simp only [hF]
    rcases Nat.eq_zero_or_pos (i * jj p h i) with h0 | h0
    · have : ((i : ℝ) * jj p h i) = 0 := by exact_mod_cast h0
      rw [this, div_zero, div_zero]
    · have : (0 : ℝ) < (i : ℝ) * jj p h i := by exact_mod_cast h0
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) this.le
  have hpart := partition_le (s := Icc 1 (qq p)) (fun i => i ≤ 36 ∧ jj p h i ≤ 36)
    (fun i => 37 ≤ i) (fun i => 37 ≤ jj p h i) F hf0 (by intro i _; omega)
  -- interior
  have hI : ∑ i ∈ (Icc 1 (qq p)).filter (fun i => i ≤ 36 ∧ jj p h i ≤ 36), F i ≤ 1.6176 / 3 := by
    have e : (Icc 1 (qq p)).filter (fun i => i ≤ 36 ∧ jj p h i ≤ 36) =
        (Icc 1 36).filter (fun i => jj p h i ≤ 36) := by
      ext i; simp only [mem_filter, mem_Icc]; omega
    rw [e]
    exact (sum_le_sum (fun i _ => hle i)).trans hint
  -- first tail
  have hT1 : ∑ i ∈ (Icc 1 (qq p)).filter (fun i => 37 ≤ i), F i ≤ harm 36 / 36 := by
    have e : (Icc 1 (qq p)).filter (fun i => 37 ≤ i) = Icc (36 + 1) (qq p) := by
      ext i; simp only [mem_filter, mem_Icc]; omega
    rw [e]
    refine (sum_le_sum (fun i _ => hle i)).trans ?_
    have := tail_bound (M := 36) (q := qq p) (by norm_num) (jj p h)
      ((jj_injOn h4 hh).mono (by intro i hi; simp only [coe_Icc, Set.mem_Icc] at hi ⊢; omega))
      (fun i hi => (mem_Icc.mp (jj_mem h4 hh (by simp only [mem_Icc] at hi ⊢; omega))).1)
    push_cast at this
    exact this
  -- second tail (reindex by `b = j(i)`)
  have hT2 : ∑ i ∈ (Icc 1 (qq p)).filter (fun i => 37 ≤ jj p h i), F i ≤ harm 36 / 36 := by
    refine (sum_le_sum (fun i _ => hle i)).trans ?_
    have hre : ∑ i ∈ (Icc 1 (qq p)).filter (fun i => 37 ≤ jj p h i), 1 / ((i : ℝ) * jj p h i) =
        ∑ b ∈ Icc (36 + 1) (qq p), 1 / ((b : ℝ) * jj p h⁻¹ b) := by
      apply sum_nbij' (jj p h) (jj p h⁻¹)
      · intro a ha
        have ha' := mem_filter.mp ha
        have := mem_Icc.mp (jj_mem h4 hh ha'.1)
        simp only [mem_Icc]; omega
      · intro b hb
        have hb' : b ∈ Icc 1 (qq p) := by simp only [mem_Icc] at hb ⊢; omega
        have hinv := jj_inv h4 (inv_ne_zero hh) hb'
        rw [inv_inv] at hinv
        refine mem_filter.mpr ⟨jj_mem h4 (inv_ne_zero hh) hb', ?_⟩
        rw [hinv]; simp only [mem_Icc] at hb; omega
      · intro a ha; exact jj_inv h4 hh (mem_filter.mp ha).1
      · intro b hb
        have hb' : b ∈ Icc 1 (qq p) := by simp only [mem_Icc] at hb ⊢; omega
        have := jj_inv h4 (inv_ne_zero hh) hb'; rwa [inv_inv] at this
      · intro a ha
        rw [jj_inv h4 hh (mem_filter.mp ha).1, mul_comm (a : ℝ)]
    rw [hre]
    have hinj : Set.InjOn (jj p h⁻¹) ↑(Icc (36 + 1) (qq p)) :=
      (jj_injOn h4 (inv_ne_zero hh)).mono (by intro i hi; simp only [coe_Icc, Set.mem_Icc] at hi ⊢; omega)
    have := tail_bound (M := 36) (q := qq p) (by norm_num) (jj p h⁻¹) hinj
      (fun i hi => (mem_Icc.mp (jj_mem h4 (inv_ne_zero hh) (by simp only [mem_Icc] at hi ⊢; omega))).1)
    push_cast at this
    exact this
  have h36 := harm_36
  have : harm 36 / 36 ≤ 4.1746 / 36 := div_le_div_of_nonneg_right h36 (by norm_num)
  have hsum : ∑ i ∈ Icc 1 (qq p), F i ≤ 0.7745 := by
    have : (1.6176 : ℝ) / 3 + 4.1746 / 36 + 4.1746 / 36 ≤ 0.7745 := by norm_num
    linarith
  exact hsum

theorem main_sum_bound (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0) (h1 : h ≠ 1)
    (hm1 : h ≠ -1) (δ : ℝ) :
    ∑ i ∈ Icc 1 (qq p), |Real.sin (Real.pi * (jj p h i) * δ / p)| / ((i : ℝ) * jj p h i) ≤ 0.7745 := by
  have hq := two_qq_add_one (p := p) h4
  have hw1 : ∀ b : ℕ, |Real.sin (Real.pi * b * δ / p)| ≤ 1 := fun _ => Real.abs_sin_le_one _
  rcases interior_cases h4 hp hh with e | e | e | e | e | e | hint
  · exact absurd e h1
  · exact absurd e hm1
  · -- h = 2
    rw [sum_congr rfl (fun i hi => by rw [jj_two h4 (Or.inl e) hi])]
    exact special_sum h4 hp (2 * Real.pi * δ / p) (fun b => |Real.sin (Real.pi * (J2 p b) * δ / p)|)
      (fun b => hw1 _)
      (fun b hb => by
        have hJ : J2 p b = 2 * b := by unfold J2; rw [ite_eq_left (by unfold qq at hb; omega)]
        simp only [hJ]; push_cast; congr 2; ring)
  · -- h = -2
    rw [sum_congr rfl (fun i hi => by rw [jj_two h4 (Or.inr e) hi])]
    exact special_sum h4 hp (2 * Real.pi * δ / p) (fun b => |Real.sin (Real.pi * (J2 p b) * δ / p)|)
      (fun b => hw1 _)
      (fun b hb => by
        have hJ : J2 p b = 2 * b := by unfold J2; rw [ite_eq_left (by unfold qq at hb; omega)]
        simp only [hJ]; push_cast; congr 2; ring)
  · exact special_inv h4 hp hh (Or.inl (inv_eq_of_mul_eq_one_left e)) δ
  · exact special_inv h4 hp hh (Or.inr (inv_eq_of_mul_eq_one_left (by rw [neg_mul, e, neg_neg]))) δ
  · exact generic_bound h4 hp hh hint δ

theorem Bh_upper (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0) (h1 : h ≠ 1)
    (hm1 : h ≠ -1) : Real.pi ^ 2 * (K p h : ℝ) / (p * Real.sqrt p) ≤ 0.7838 := by
  have hp0 := p_pos_real (p := p)
  have hpi := Real.pi_pos
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  obtain ⟨u, hu, hTu⟩ := exists_mem_eq_sup' (range_p_nonempty (p := p)) (T p h)
  obtain ⟨v, hv, hTv⟩ := exists_mem_eq_inf' (range_p_nonempty (p := p)) (T p h)
  have hK : K p h = T p h u - T p h v := by unfold K; rw [hTu, hTv]
  have hb := bound1 h4 hh (mem_range.mp hu) (mem_range.mp hv)
  have hE := E3_bound h4 hp hh (fun i => |Real.sin (Real.pi * (jj p h i) * ((u : ℝ) - v) / p)|)
    (fun i => Real.abs_sin_le_one _)
  have hM := main_sum_bound h4 hp hh h1 hm1 ((u : ℝ) - v)
  have hsum : ∑ i ∈ Icc 1 (qq p), A p i * A p (jj p h i) *
      |Real.sin (Real.pi * (jj p h i) * ((u : ℝ) - v) / p)| ≤ 0.7838 := by linarith
  have hKle : (K p h : ℝ) ≤ p * Real.sqrt p / Real.pi ^ 2 * 0.7838 := by
    have h1' : (K p h : ℝ) ≤ |((T p h u - T p h v : ℤ) : ℝ)| := by rw [hK]; exact le_abs_self _
    exact h1'.trans (hb.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
  rw [div_le_iff₀ (by positivity)]
  calc Real.pi ^ 2 * (K p h : ℝ) ≤ Real.pi ^ 2 * (p * Real.sqrt p / Real.pi ^ 2 * 0.7838) :=
        mul_le_mul_of_nonneg_left hKle (by positivity)
    _ = 0.7838 * (p * Real.sqrt p) := by field_simp

/-- **Theorem 1, analytic range.** For a prime `p ≡ 1 (mod 4)` with `p ≥ 2601` and
`h ∉ {0, 1, -1}`: `K(p,h) < K(p,1)`. -/
theorem theorem1_large (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0) (h1 : h ≠ 1)
    (hm1 : h ≠ -1) : K p h < K p 1 := by
  have hB1 := B1_lower h4 hp
  have hBh := Bh_upper h4 hp hh h1 hm1
  have hpi := Real.pi_gt_d4
  have hπ2 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hp0 := p_pos_real (p := p)
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hlt : Real.pi ^ 2 * (K p h : ℝ) / (p * Real.sqrt p) <
      Real.pi ^ 2 * (K p 1 : ℝ) / (p * Real.sqrt p) := by linarith
  rw [div_lt_div_iff_of_pos_right (by positivity)] at hlt
  have := lt_of_mul_lt_mul_left hlt (by positivity : (0 : ℝ) ≤ Real.pi ^ 2)
  exact_mod_cast this

/-- **Theorem 1, analytic range, iff form.** For `p ≥ 2601` and `h ≠ 0`:
`K(p,h) ≤ K(p,1)`, with equality iff `h = ±1`. -/
theorem theorem1_large_iff (h4 : p % 4 = 1) (hp : 2601 ≤ p) {h : ZMod p} (hh : h ≠ 0) :
    K p h ≤ K p 1 ∧ (K p h = K p 1 ↔ h = 1 ∨ h = -1) := by
  by_cases h1 : h = 1
  · subst h1; simp
  by_cases hm1 : h = -1
  · subst hm1
    rw [K_neg h4 one_ne_zero]; simp
  have := theorem1_large h4 hp hh h1 hm1
  refine ⟨this.le, ⟨fun e => absurd e this.ne, fun e => ?_⟩⟩
  rcases e with e | e <;> contradiction

end LegendreStride
