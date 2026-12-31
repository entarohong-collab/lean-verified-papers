module

public import FiniteCriteriaV2
public import Mathlib

@[expose] public section


/-!
# Paper 1A: Additional Section 2 and Section 6 claims

Formalization of the remaining explicit bounds and bridges.
Definitions `Stair.gap` (= gamma), `Stair.Inside` (= X(h)), `Stair.Band`, `Stair.Scale`,
`Stair.Paint` (= TipPaint), `Stair.WholePaint`, and `Stair.Pell.*` are imported from `FiniteCriteriaV2.lean`.


1. `F_L` equivalence `gamma(h,L,q) <= 0 <-> h >= F_L(q)` and the `F_L` forms of Theorem 6.2(i)-(iii).
   "In particular" (χ_whole = χ_tip + 1).
2. Explicit values of Example 6.3 (`F` values, `chi`, and `h = 1/2`).
3. General-sequence Proposition 2.3 (closed form, compactness, star-shapedness, window exclusion) and Section 6 `X(h)`.
4. Remark 2.2 threshold `4 - sqrt(15)` and the size-3 counterexample for `t_i = 2^{-i}`.
5. Proposition 2.1(iii) values and `t_i <= 2^{-i}`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Topology

namespace Stair

/-! ## 1. Translation between `F_L` and gamma -/

/-- `F_L(q) = (L + (1-L) q)^2 / (L + (1-L) q^2)` (.tex 378–380). -/
noncomputable def F (L q : ℝ) : ℝ := (L + (1 - L) * q) ^ 2 / (L + (1 - L) * q ^ 2)

theorem F_den_pos {L q : ℝ} (hl : 0 < L) (hu : L ≤ 1) : 0 < L + (1 - L) * q ^ 2 := by
  have : 0 ≤ (1 - L) * q ^ 2 := mul_nonneg (by linarith) (sq_nonneg q)
  linarith

/-- Whenever the denominator is positive, `gamma(h,a,q) <= 0 <-> F_a(q) <= h`. -/
theorem gap_nonpos_iff_of_den {h a q : ℝ} (hd : 0 < a + (1 - a) * q ^ 2) :
    gap h a q ≤ 0 ↔ F a q ≤ h := by
  unfold gap F
  rw [div_le_iff₀ hd]
  constructor <;> intro H <;> linarith

/-- For `1/2 <= L < 1`, `gamma(h,L,q) <= 0 <-> h >= F_L(q)` for all real `h, q`. -/
theorem gap_nonpos_iff {h L q : ℝ} (hl : 1 / 2 ≤ L) (hu : L < 1) :
    gap h L q ≤ 0 ↔ F L q ≤ h :=
  gap_nonpos_iff_of_den (F_den_pos (by linarith) hu.le)

theorem gap_pos_iff {h L q : ℝ} (hl : 1 / 2 ≤ L) (hu : L < 1) :
    0 < gap h L q ↔ h < F L q :=
  not_le.symm.trans ((gap_nonpos_iff hl hu).not.trans not_le)

/-- Ratio form: for `x > 0`, `F_a(y/x) = (a x + (1-a) y)^2 / (a x^2 + (1-a) y^2)`. -/
theorem F_ratio {a x y : ℝ} (hx : 0 < x) :
    F a (y / x) = (a * x + (1 - a) * y) ^ 2 / (a * x ^ 2 + (1 - a) * y ^ 2) := by
  have hx' : x ≠ 0 := hx.ne'
  have e1 : a + (1 - a) * (y / x) = (a * x + (1 - a) * y) / x := by
    field_simp
  have e2 : a + (1 - a) * (y / x) ^ 2 = (a * x ^ 2 + (1 - a) * y ^ 2) / x ^ 2 := by
    field_simp
  unfold F
  rw [e1, e2, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hx')]

section Generic

variable {t : ℕ → ℝ} {h L : ℝ}

/-! ## `F_L` form of Theorem 6.2(i) -/

/-- Pair criterion of Theorem 6.2(i) in `F_L` form. -/
theorem band_iff_F (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L) (hu : L < 1)
    {i j : ℕ} (lt : i < j) : Band t h L i j ↔ F L (t j / t i) ≤ h :=
  (band_iff s hp hh hl hu lt).trans (gap_nonpos_iff hl hu)

/-- Theorem 6.2(i): equivalence with the single point `L v_i + (1-L) v_j` lying in `X(h)`. -/
theorem band_iff_point (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L) (hu : L < 1)
    {i j : ℕ} (lt : i < j) : Band t h L i j ↔
      Inside t h (L * t i + (1 - L) * t j) (L * (h * (t i) ^ 2) + (1 - L) * (h * (t j) ^ 2)) :=
  ⟨fun hb => hb L (by linarith) le_rfl, single_weight_implies_band s hp hh hl hu lt⟩

/-- Theorem 6.2(i): `TipPaint(t,h,L,k) <-> forall n, h >= F_L(t_{n+k}/t_n)`. -/
theorem windows_F (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L) (hu : L < 1)
    {k : ℕ} (hk : 0 < k) : Paint t h L k ↔ ∀ n, F L (t (n + k) / t n) ≤ h :=
  (windows s hp hh hl hu hk).trans (forall_congr' fun _ => gap_nonpos_iff hl hu)

/-- Theorem 6.2(i) under submultiplicativity: `TipPaint(t,h,L,k) <-> h >= F_L(t_k)`. -/
theorem cutoff_F (s : Scale t) (sub : ∀ i j, t (i + j) ≤ t i * t j) (hp : 0 < h) (hh : h ≤ 1)
    (hl : 1 / 2 ≤ L) (hu : L < 1) {k : ℕ} (hk : 0 < k) : Paint t h L k ↔ F L (t k) ≤ h :=
  (cutoff s sub hp hh hl hu hk).trans (gap_nonpos_iff hl hu)

/-- Full statement of Theorem 6.2(i) in `F_L` form. -/
theorem theorem_6_2_i (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L) (hu : L < 1) :
    (∀ i j : ℕ, i < j →
      (Band t h L i j ↔ F L (t j / t i) ≤ h) ∧
      (Band t h L i j ↔
        Inside t h (L * t i + (1 - L) * t j) (L * (h * (t i) ^ 2) + (1 - L) * (h * (t j) ^ 2)))) ∧
    (∀ k : ℕ, 0 < k → (Paint t h L k ↔ ∀ n, F L (t (n + k) / t n) ≤ h)) ∧
    ((∀ i j, t (i + j) ≤ t i * t j) → ∀ k : ℕ, 0 < k → (Paint t h L k ↔ F L (t k) ≤ h)) ∧
    ((∃ k, 0 < k ∧ Paint t h L k) ↔ L < h) :=
  ⟨fun _ _ lt => ⟨band_iff_F s hp hh hl hu lt, band_iff_point s hp hh hl hu lt⟩,
   fun _ hk => windows_F s hp hh hl hu hk,
   fun sub _ hk => cutoff_F s sub hp hh hl hu hk,
   finite_iff s hp hh hl hu⟩

/-! ## Theorem 6.2(iii): `chi_whole = chi_tip + 1` -/

theorem paint_zero : ¬ Paint t h L 0 := fun ⟨f, _⟩ => (f 0).elim0

theorem whole_zero : ¬ WholePaint t h L 0 := fun ⟨f, _⟩ => (f (0, 0)).elim0

/-- Minimum number of colors for a tip coloring (0 if none exists). -/
noncomputable def chiTip (t : ℕ → ℝ) (h L : ℝ) : ℕ := sInf {k | Paint t h L k}

/-- Minimum number of colors for a whole-set coloring (0 if none exists). -/
noncomputable def chiWhole (t : ℕ → ℝ) (h L : ℝ) : ℕ := sInf {c | WholePaint t h L c}

theorem tip_least_pos {k0 : ℕ} (hk0 : IsLeast {k | Paint t h L k} k0) : 0 < k0 := by
  rcases Nat.eq_zero_or_pos k0 with e | e
  · subst e
    exact absurd hk0.1 paint_zero
  · exact e

/-- If the minimum tip color count is `k0`, then the minimum whole-set color count is `k0 + 1` (`0 < h < 1`). -/
theorem whole_least_of_tip_least (s : Scale t) (hp : 0 < h) (hlt : h < 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) {k0 : ℕ} (hk0 : IsLeast {k | Paint t h L k} k0) :
    IsLeast {c | WholePaint t h L c} (k0 + 1) := by
  refine ⟨(whole_succ_iff s hp hlt hl hu (tip_least_pos hk0)).mpr hk0.1, ?_⟩
  intro c hc
  rcases c with _ | c
  · exact absurd hc whole_zero
  rcases c with _ | k
  · exact absurd ((whole_one_iff s hp hlt.le hl hu).mp hc) hlt.ne
  · have hk : Paint t h L (k + 1) := (whole_succ_iff s hp hlt hl hu (Nat.succ_pos k)).mp hc
    have := hk0.2 hk
    omega

/-- Theorem 6.2(iii): for `L < h < 1`, both minima exist and `chi_whole = chi_tip + 1`. -/
theorem chi_shift (s : Scale t) (hp : 0 < h) (hlt : h < 1) (hl : 1 / 2 ≤ L) (hu : L < 1)
    (hLh : L < h) :
    ∃ k0, 0 < k0 ∧ IsLeast {k | Paint t h L k} k0 ∧ IsLeast {c | WholePaint t h L c} (k0 + 1) := by
  obtain ⟨k, -, hk⟩ := (finite_iff s hp hlt.le hl hu).mpr hLh
  have hne : ({k | Paint t h L k} : Set ℕ).Nonempty := ⟨k, hk⟩
  have hleast : IsLeast {k | Paint t h L k} (sInf {k | Paint t h L k}) :=
    ⟨Nat.sInf_mem hne, fun _ hj => Nat.sInf_le hj⟩
  exact ⟨_, tip_least_pos hleast, hleast, whole_least_of_tip_least s hp hlt hl hu hleast⟩

theorem chi_whole_eq (s : Scale t) (hp : 0 < h) (hlt : h < 1) (hl : 1 / 2 ≤ L) (hu : L < 1)
    (hLh : L < h) : chiWhole t h L = chiTip t h L + 1 := by
  obtain ⟨k0, -, h1, h2⟩ := chi_shift s hp hlt hl hu hLh
  unfold chiWhole chiTip
  rw [h1.csInf_eq, h2.csInf_eq]

/-- Abstract item (3) in `F_L` form. -/
theorem abstract_3 (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L) (hu : L < 1) :
    (∀ k : ℕ, 0 < k → (Paint t h L k ↔ ∀ i, F L (t (i + k) / t i) ≤ h)) ∧
    ((∀ i j, t (i + j) ≤ t i * t j) → ∀ k : ℕ, 0 < k → (Paint t h L k ↔ F L (t k) ≤ h)) ∧
    ((∃ k, 0 < k ∧ Paint t h L k) ↔ L < h) ∧
    (L < h → h < 1 → chiWhole t h L = chiTip t h L + 1) :=
  ⟨fun _ hk => windows_F s hp hh hl hu hk,
   fun sub _ hk => cutoff_F s sub hp hh hl hu hk,
   finite_iff s hp hh hl hu,
   fun hLh hlt => chi_whole_eq s hp hlt hl hu hLh⟩

/-! ## Consequences of the contraction hypothesis: strict decrease, `t_i <= 2^{-i} -> 0`, `t_i <= 1` -/

theorem Scale.le_half_pow (s : Scale t) (i : ℕ) : t i ≤ (1 / 2 : ℝ) ^ i := by
  induction i with
  | zero => simp [s.start]
  | succ i ih =>
    rw [pow_succ]
    linarith [s.half i]

theorem Scale.tendsto_zero (s : Scale t) : Tendsto t atTop (𝓝 0) :=
  squeeze_zero (fun i => (s.pos i).le) s.le_half_pow
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem line_373 (s : Scale t) :
    StrictAnti t ∧ (∀ i, t i ≤ (1 / 2 : ℝ) ^ i) ∧ Tendsto t atTop (𝓝 0) ∧ ∀ i, t i ≤ 1 :=
  ⟨s.anti, s.le_half_pow, s.tendsto_zero, s.le_one⟩

/-- Midpoint form for `L = 1/2`: the midpoint of any two same-color points lies in the set. -/
theorem whole_half_mid {c : ℕ} {f : ℝ × ℝ → Fin c}
    (hf : ∀ p q : ℝ × ℝ, Inside t h p.1 p.2 → Inside t h q.1 q.2 → f p = f q →
      ∀ a : ℝ, 1 - 1 / 2 ≤ a → a ≤ 1 / 2 →
        Inside t h (a * p.1 + (1 - a) * q.1) (a * p.2 + (1 - a) * q.2))
    (p q : ℝ × ℝ) (hp : Inside t h p.1 p.2) (hq : Inside t h q.1 q.2) (he : f p = f q) :
    Inside t h ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) := by
  have H := hf p q hp hq he (1 / 2) (by norm_num) le_rfl
  have e1 : (1 / 2 : ℝ) * p.1 + (1 - 1 / 2) * q.1 = (p.1 + q.1) / 2 := by ring
  have e2 : (1 / 2 : ℝ) * p.2 + (1 - 1 / 2) * q.2 = (p.2 + q.2) / 2 := by ring
  rw [e1, e2] at H
  exact H

end Generic

/-! ## 2. Negative Pell scale: Proposition 2.1(iii), Theorem 6.2(ii), Example 6.3 -/

namespace Pell

/-- Values `B_0 = 9`, `B_1 = 209`, and `B_2 = 6969` from Proposition 2.1(iii). -/
theorem b_values : b 0 = 9 ∧ b 1 = 209 ∧ b 2 = 6969 := by
  norm_num [b, seq]

/-- Initial values of `A_j = 5 q_j + 4`: 9, 39, 209, 1199, 6969. -/
theorem A_values :
    5 * (seq 0).2 + 4 = 9 ∧ 5 * (seq 1).2 + 4 = 39 ∧ 5 * (seq 2).2 + 4 = 209 ∧
      5 * (seq 3).2 + 4 = 1199 ∧ 5 * (seq 4).2 + 4 = 6969 := by
  norm_num [seq]

/-- Proposition 2.1(iii) and `B_0 B_2 - B_1^2 = 19040`. -/
theorem prop_2_1_iii :
    b 0 = 9 ∧ b 1 = 209 ∧ (∀ i, b (i + 2) = 34 * b (i + 1) - b i - 128) ∧
      b 0 * b 2 - b 1 ^ 2 = 19040 := by
  obtain ⟨h0, h1, h2⟩ := b_values
  refine ⟨h0, h1, recB, ?_⟩
  rw [h0, h1, h2]
  norm_num

/-- `F_L(t_k) = (L B_k + 9(1-L))^2 / (L B_k^2 + 81(1-L))`. -/
theorem F_t (L : ℝ) (k : ℕ) :
    F L (t k) = (L * b k + (1 - L) * 9) ^ 2 / (L * (b k) ^ 2 + (1 - L) * 81) := by
  unfold t
  rw [F_ratio (bp k)]
  norm_num

/-- Theorem 6.2(ii) in `F_L` form on the negative Pell scale. -/
theorem exact_test_F {h L : ℝ} {k : ℕ} (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L) (hu : L < 1)
    (hk : 0 < k) : Paint t h L k ↔ F L (t k) ≤ h :=
  cutoff_F scale sub hp hh hl hu hk

/-- Exact fractions for Example 6.3. -/
theorem F_examples :
    F (1 / 2) (t 1) = 11881 / 21881 ∧ (209 + 9 : ℝ) ^ 2 / (2 * (209 ^ 2 + 81)) = 11881 / 21881 ∧
    F (1 / 2) (t 2) = 1352569 / 2698169 ∧
      (6969 + 9 : ℝ) ^ 2 / (2 * (6969 ^ 2 + 81)) = 1352569 / 2698169 := by
  refine ⟨?_, by norm_num, ?_, by norm_num⟩
  · rw [F_t, b_values.2.1]
    norm_num
  · rw [F_t, b_values.2.2]
    norm_num

/-- Decimal approximations `0.54298` and `0.50129` (error `< 5e-6`). -/
theorem F_examples_approx :
    |F (1 / 2) (t 1) - 54298 / 100000| < 5 / 1000000 ∧
      |F (1 / 2) (t 2) - 50129 / 100000| < 5 / 1000000 := by
  rw [F_examples.1, F_examples.2.2.1, abs_lt, abs_lt]
  norm_num

/-- Example 6.3: `5/8 > F_{1/2}(t_1)` and `53/100 in (F_{1/2}(t_2), F_{1/2}(t_1))`. -/
theorem F_examples_order :
    F (1 / 2) (t 1) < 5 / 8 ∧ F (1 / 2) (t 2) < 53 / 100 ∧ 53 / 100 < F (1 / 2) (t 1) := by
  rw [F_examples.1, F_examples.2.2.1]
  norm_num

theorem paint_examples :
    Paint t (5 / 8) (1 / 2) 1 ∧ ¬ Paint t (53 / 100) (1 / 2) 1 ∧ Paint t (53 / 100) (1 / 2) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exact_test_F (h := 5 / 8) (L := 1 / 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    exact F_examples_order.1.le
  · rw [exact_test_F (h := 53 / 100) (L := 1 / 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    exact not_le.mpr F_examples_order.2.2
  · rw [exact_test_F (h := 53 / 100) (L := 1 / 2) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    exact F_examples_order.2.1.le

/-- Example 6.3 chromatic counts: `chi_tip = 1, chi_whole = 2` at `h = 5/8`; `chi_tip = 2`,
`chi_whole = 3` at `h = 53/100` (minimality stated via `IsLeast`). -/
theorem chi_examples :
    (IsLeast {k | Paint t (5 / 8) (1 / 2) k} 1 ∧ IsLeast {c | WholePaint t (5 / 8) (1 / 2) c} 2) ∧
    (IsLeast {k | Paint t (53 / 100) (1 / 2) k} 2 ∧
      IsLeast {c | WholePaint t (53 / 100) (1 / 2) c} 3) := by
  obtain ⟨p1, n1, p2⟩ := paint_examples
  have l1 : IsLeast {k | Paint t (5 / 8) (1 / 2) k} 1 := by
    refine ⟨p1, fun k hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with e | e
    · subst e
      exact absurd hk paint_zero
    · exact e
  have l2 : IsLeast {k | Paint t (53 / 100) (1 / 2) k} 2 := by
    refine ⟨p2, fun k hk => ?_⟩
    rcases k with _ | _ | k
    · exact absurd hk paint_zero
    · exact absurd hk n1
    · omega
  exact ⟨⟨l1, whole_least_of_tip_least scale (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) l1⟩,
    ⟨l2, whole_least_of_tip_least scale (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) l2⟩⟩

theorem chi_examples_sInf :
    chiTip t (5 / 8) (1 / 2) = 1 ∧ chiWhole t (5 / 8) (1 / 2) = 2 ∧
      chiTip t (53 / 100) (1 / 2) = 2 ∧ chiWhole t (53 / 100) (1 / 2) = 3 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := chi_examples
  exact ⟨a.csInf_eq, b.csInf_eq, c.csInf_eq, d.csInf_eq⟩

/-- Example 6.3: at `h = 1/2` (= L), neither the tips nor the whole set admits a finite coloring. -/
theorem half_no_finite :
    (∀ k, ¬ Paint t (1 / 2) (1 / 2) k) ∧ (∀ c, ¬ WholePaint t (1 / 2) (1 / 2) c) := by
  constructor
  · intro k hk
    rcases Nat.eq_zero_or_pos k with e | e
    · subst e
      exact paint_zero hk
    · have := (finite_iff (h := 1 / 2) (L := 1 / 2) scale (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).mp ⟨k, e, hk⟩
      exact lt_irrefl _ this
  · intro c hc
    rcases Nat.eq_zero_or_pos c with e | e
    · subst e
      exact whole_zero hc
    · have := (whole_finite_iff (h := 1 / 2) (L := 1 / 2) scale (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).mp ⟨c, e, hc⟩
      exact lt_irrefl _ this

end Pell

end Stair

/-! ## 3. General-sequence Proposition 2.3 -/

namespace StairGen

abbrev Plane := ℝ × ℝ

/-- `B = [0,1]^2`. -/
def B : Set Plane := Set.Icc (0, 0) (1, 1)
/-- `P = {x^2 ≤ y}`. -/
def P : Set Plane := {p | p.1 ^ 2 ≤ p.2}
/-- `E_i = {x ≤ t_i, y ≥ h_i}`. -/
def E (t hs : ℕ → ℝ) (i : ℕ) : Set Plane := {p | p.1 ≤ t i ∧ hs i ≤ p.2}
/-- (2.3): `X(h) = B ∩ (P ∪ ⋃ E_i)`. -/
def X (t hs : ℕ → ℝ) : Set Plane := B ∩ (P ∪ ⋃ i, E t hs i)

theorem mem_B {p : Plane} : p ∈ B ↔ (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 := Iff.rfl

/-- Hypotheses of Proposition 2.3: `t` positive, strictly decreasing, `t_0 = 1`, `t_i -> 0`; `h` strictly decreasing, `0 < h_i <= t_i^2`. -/
structure Data (t hs : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < t i
  anti : StrictAnti t
  start : t 0 = 1
  lim : Tendsto t atTop (𝓝 0)
  hanti : StrictAnti hs
  hpos : ∀ i, 0 < hs i
  hle : ∀ i, hs i ≤ t i ^ 2

variable {t hs : ℕ → ℝ}

/-- Proposition 2.3(i): closed intersection representation. -/
theorem closed_rep (D : Data t hs) :
    X t hs = B ∩ (P ∪ ⋂ i : ℕ, ({p : Plane | p.1 ≤ t (i + 1)} ∪ {p : Plane | hs i ≤ p.2})) := by
  ext p
  constructor
  · rintro ⟨b, hP | hE⟩
    · exact ⟨b, Or.inl hP⟩
    · obtain ⟨j, u, v⟩ := Set.mem_iUnion.mp hE
      refine ⟨b, Or.inr (Set.mem_iInter.mpr fun n => ?_)⟩
      rcases le_or_gt j n with k | k
      · exact Or.inr ((D.hanti.antitone k).trans v)
      · exact Or.inl (u.trans (D.anti.antitone (Nat.succ_le_of_lt k)))
  · rintro ⟨b, hP | hI⟩
    · exact ⟨b, Or.inl hP⟩
    obtain ⟨⟨u, v⟩, -, -⟩ := mem_B.mp b
    rcases u.eq_or_lt with a | a
    · exact ⟨b, Or.inl (show p.1 ^ 2 ≤ p.2 by rw [← a]; simpa using v)⟩
    have e : ∃ i, t (i + 1) < p.1 := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (D.lim.eventually (gt_mem_nhds a))
      exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
    classical
    let i := Nat.find e
    have lo : t (i + 1) < p.1 := Nat.find_spec e
    have hi : p.1 ≤ t i := by
      by_cases z : i = 0
      · rw [z, D.start]
        exact (mem_B.mp b).2.1
      · have w : ¬ t (i - 1 + 1) < p.1 := Nat.find_min e (show i - 1 < i by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at w
        exact le_of_not_gt w
    have r := Set.mem_iInter.mp hI i
    exact ⟨b, Or.inr (Set.mem_iUnion.mpr ⟨i, hi, r.resolve_left (not_le_of_gt lo)⟩)⟩

/-- Proposition 2.3(i): compactness of `X(h)`. -/
theorem compact (D : Data t hs) : IsCompact (X t hs) := by
  rw [closed_rep D]
  have k : IsCompact B := isCompact_Icc
  apply k.of_isClosed_subset _ Set.inter_subset_left
  apply IsClosed.inter isClosed_Icc
  exact (isClosed_le (continuous_fst.pow 2) continuous_snd).union
    (isClosed_iInter fun _ => (isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_snd))

/-- Proposition 2.3(ii), first sentence (upward-left closure). -/
theorem up_left {p q : Plane} (hp : p ∈ X t hs) (b : q ∈ B) (u : q.1 ≤ p.1) (v : p.2 ≤ q.2) :
    q ∈ X t hs := by
  refine ⟨b, ?_⟩
  rcases hp.2 with hP | hE
  · exact Or.inl ((pow_le_pow_left₀ (mem_B.mp b).1.1 u 2).trans (le_trans hP v))
  · obtain ⟨i, x, y⟩ := Set.mem_iUnion.mp hE
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, u.trans x, y.trans v⟩)

theorem box_convex : Convex ℝ B := by
  intro p hp q hq a b ha hb e
  obtain ⟨⟨u, v⟩, w, x⟩ := mem_B.mp hp
  obtain ⟨⟨i, j⟩, k, l⟩ := mem_B.mp hq
  apply mem_B.mpr
  change (0 ≤ a * p.1 + b * q.1 ∧ 0 ≤ a * p.2 + b * q.2) ∧ a * p.1 + b * q.1 ≤ 1 ∧
    a * p.2 + b * q.2 ≤ 1
  refine ⟨⟨by positivity, by positivity⟩, ?_, ?_⟩ <;> nlinarith

/-- Proposition 2.3(ii), second sentence: star-shaped about `(0,1)`. -/
theorem star : StarConvex ℝ (0, 1) (X t hs) := by
  intro p hp a b ha hb e
  have c : ((0, 1) : Plane) ∈ B := mem_B.mpr (by norm_num)
  refine up_left hp (box_convex c hp.1 ha hb e) ?_ ?_
  · change a * 0 + b * p.1 ≤ p.1
    nlinarith [(mem_B.mp hp.1).1.1]
  · change p.2 ≤ a * 1 + b * p.2
    nlinarith [(mem_B.mp hp.1).2.2]

/-- Proposition 2.3(iii): window exclusion. -/
theorem window (D : Data t hs) {x y : ℝ} {i : ℕ} (hx : t (i + 1) < x) (hy : y < hs i)
    (hxy : y < x ^ 2) : ((x, y) : Plane) ∉ X t hs := by
  rintro ⟨-, hP | hE⟩
  · exact absurd hP (not_le.mpr hxy)
  · obtain ⟨j, u, v⟩ := Set.mem_iUnion.mp hE
    rcases le_or_gt j i with e | e
    · exact absurd ((D.hanti.antitone e).trans v) (not_le.mpr hy)
    · exact absurd (lt_of_le_of_lt (u.trans (D.anti.antitone (Nat.succ_le_of_lt e))) hx)
        (lt_irrefl x)

/-- Proposition 2.3(iii): consequence under `10 t_j <= t_i` for `i < j`. -/
theorem window_tenth (D : Data t hs) (sep : ∀ i j, i < j → 10 * t j ≤ t i) {x y : ℝ} {i : ℕ}
    (hx : t i / 10 < x) (hy : y < hs i) (hxy : y < x ^ 2) : ((x, y) : Plane) ∉ X t hs :=
  window D (by linarith [sep i (i + 1) (Nat.lt_succ_self i)]) hy hxy

/-- Combined statement of Proposition 2.3 (general sequence form). -/
theorem prop_2_3 (D : Data t hs) :
    (X t hs = B ∩ (P ∪ ⋂ i : ℕ, ({p : Plane | p.1 ≤ t (i + 1)} ∪ {p : Plane | hs i ≤ p.2})) ∧
      IsCompact (X t hs)) ∧
    ((∀ p q : Plane, p ∈ X t hs → q ∈ B → q.1 ≤ p.1 → p.2 ≤ q.2 → q ∈ X t hs) ∧
      StarConvex ℝ (0, 1) (X t hs)) ∧
    (∀ (x y : ℝ) (i : ℕ), t (i + 1) < x → y < hs i → y < x ^ 2 → ((x, y) : Plane) ∉ X t hs) ∧
    ((∀ i j, i < j → 10 * t j ≤ t i) →
      ∀ (x y : ℝ) (i : ℕ), t i / 10 < x → y < hs i → y < x ^ 2 → ((x, y) : Plane) ∉ X t hs) :=
  ⟨⟨closed_rep D, compact D⟩, ⟨fun _ _ hp b u v => up_left hp b u v, star⟩,
   fun _ _ _ hx hy hxy => window D hx hy hxy,
   fun sep _ _ _ hx hy hxy => window_tenth D sep hx hy hxy⟩

/-- Section 6 `Stair.Inside t h` coincides with general `X` at `h_i = h t_i^2`. -/
theorem inside_iff {t : ℕ → ℝ} {h x y : ℝ} :
    Stair.Inside t h x y ↔ ((x, y) : Plane) ∈ X t (fun i => h * t i ^ 2) := by
  constructor
  · rintro ⟨⟨a, b, c, d⟩, e⟩
    refine ⟨mem_B.mpr ⟨⟨a, c⟩, b, d⟩, ?_⟩
    rcases e with e | ⟨i, hi⟩
    · exact Or.inl e
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  · rintro ⟨hb, e⟩
    obtain ⟨⟨a, c⟩, b, d⟩ := mem_B.mp hb
    refine ⟨⟨a, b, c, d⟩, ?_⟩
    rcases e with e | e
    · exact Or.inl e
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp e
      exact Or.inr ⟨i, hi⟩

theorem inside_set_eq (t : ℕ → ℝ) (h : ℝ) :
    {p : Plane | Stair.Inside t h p.1 p.2} = X t (fun i => h * t i ^ 2) := by
  ext p
  exact inside_iff

/-- Weak contraction and `0 < h <= 1` imply the hypotheses of Proposition 2.3. -/
theorem data_of_scale {t : ℕ → ℝ} {h : ℝ} (s : Stair.Scale t) (hp : 0 < h) (hh : h ≤ 1) :
    Data t (fun i => h * t i ^ 2) where
  pos := s.pos
  anti := s.anti
  start := s.start
  lim := s.tendsto_zero
  hanti := by
    intro i j hij
    have h1 : t j < t i := s.anti hij
    have h2 : t j ^ 2 < t i ^ 2 := by nlinarith [s.pos j]
    exact mul_lt_mul_of_pos_left h2 hp
  hpos := fun i => mul_pos hp (pow_pos (s.pos i) 2)
  hle := fun i => mul_le_of_le_one_left (sq_nonneg (t i)) hh

end StairGen

/-! ## 4. Section 6 `X(h)`: compactness, star-shapedness, window exclusion -/

namespace Stair

section XH

variable {t : ℕ → ℝ} {h : ℝ}

/-- `X(h)` is compact under `Scale t` and `0 < h <= 1`. -/
theorem compact_X (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) :
    IsCompact {p : ℝ × ℝ | Inside t h p.1 p.2} := by
  rw [StairGen.inside_set_eq]
  exact StairGen.compact (StairGen.data_of_scale s hp hh)

/-- `X(h)` is star-shaped about `(0,1)`. -/
theorem star_X : StarConvex ℝ (0, 1) {p : ℝ × ℝ | Inside t h p.1 p.2} := by
  rw [StairGen.inside_set_eq]
  exact StairGen.star

/-- Closed representation of `X(h)`. -/
theorem closed_rep_X (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) :
    {p : ℝ × ℝ | Inside t h p.1 p.2} = StairGen.B ∩ (StairGen.P ∪
      ⋂ i : ℕ, ({p : ℝ × ℝ | p.1 ≤ t (i + 1)} ∪ {p : ℝ × ℝ | h * t i ^ 2 ≤ p.2})) := by
  rw [StairGen.inside_set_eq]
  exact StairGen.closed_rep (StairGen.data_of_scale s hp hh)

/-- Window exclusion for `X(h)`. -/
theorem window_X (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) {x y : ℝ} {i : ℕ}
    (hx : t (i + 1) < x) (hy : y < h * t i ^ 2) (hxy : y < x ^ 2) : ¬ Inside t h x y :=
  fun H => StairGen.window (StairGen.data_of_scale s hp hh) hx hy hxy (StairGen.inside_iff.mp H)

/-- Compactness and star-shapedness of `X(h)` combined. -/
theorem compact_star_X (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) :
    IsCompact {p : ℝ × ℝ | Inside t h p.1 p.2} ∧
      StarConvex ℝ (0, 1) {p : ℝ × ℝ | Inside t h p.1 p.2} :=
  ⟨compact_X s hp hh, star_X⟩

end XH

end Stair

/-! ## 5. Remark 2.2 -/

namespace P1A

/-! ### (b) `s^2 + u^2 >= 8su` and `4 - sqrt(15)` -/

theorem rem22_identity (s u : ℝ) : s ^ 2 + u ^ 2 - 8 * s * u = (s - 4 * u) ^ 2 - 15 * u ^ 2 := by
  ring

theorem rem22_factor (s u : ℝ) :
    s ^ 2 + u ^ 2 - 8 * s * u = (u - (4 - Real.sqrt 15) * s) * (u - (4 + Real.sqrt 15) * s) := by
  have hc : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have e : (u - (4 - Real.sqrt 15) * s) * (u - (4 + Real.sqrt 15) * s) =
      u ^ 2 - 8 * s * u + (16 - Real.sqrt 15 ^ 2) * s ^ 2 := by ring
  rw [e, hc]
  ring

theorem sqrt15_bounds : (38729 / 10000 : ℝ) < Real.sqrt 15 ∧ Real.sqrt 15 < 3873 / 1000 := by
  have hc : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 15 := Real.sqrt_nonneg 15
  constructor <;> nlinarith

/-- Bounds `0.127 < 4 - sqrt(15) < 0.1271`, strictly above `1/10` used in Theorem 3.1. -/
theorem four_sub_sqrt15_bounds :
    (127 / 1000 : ℝ) < 4 - Real.sqrt 15 ∧ 4 - Real.sqrt 15 < 1271 / 10000 ∧
      (1 / 10 : ℝ) < 4 - Real.sqrt 15 := by
  obtain ⟨a, b⟩ := sqrt15_bounds
  refine ⟨by linarith, by linarith, by linarith⟩

/-- If `0 < u/s <= 4 - sqrt(15)`, then `s^2 + u^2 >= 8su`. -/
theorem rem22_sufficient {s u : ℝ} (hs : 0 < s) (hr : u / s ≤ 4 - Real.sqrt 15) :
    8 * s * u ≤ s ^ 2 + u ^ 2 := by
  have hc0 : 0 ≤ Real.sqrt 15 := Real.sqrt_nonneg 15
  have h1 : u ≤ (4 - Real.sqrt 15) * s := (div_le_iff₀ hs).mp hr
  have h2 : u - (4 + Real.sqrt 15) * s ≤ 0 := by linarith [mul_nonneg hc0 hs.le]
  have h3 := rem22_factor s u
  have h4 := mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr h2)
  linarith

/-- Sharpness (under `0 < u <= s`): `s^2 + u^2 >= 8su <-> u/s <= 4 - sqrt(15)`. -/
theorem rem22_iff_of_le {s u : ℝ} (hs : 0 < s) (hus : u ≤ s) :
    8 * s * u ≤ s ^ 2 + u ^ 2 ↔ u / s ≤ 4 - Real.sqrt 15 := by
  refine ⟨fun H => ?_, rem22_sufficient hs⟩
  have hc0 : 0 ≤ Real.sqrt 15 := Real.sqrt_nonneg 15
  have h3 := rem22_factor s u
  have h2 : u - (4 + Real.sqrt 15) * s < 0 := by linarith [mul_nonneg hc0 hs.le]
  rw [div_le_iff₀ hs]
  by_contra hc
  have h4 : 0 < u - (4 - Real.sqrt 15) * s := by linarith [not_le.mp hc]
  have h5 := mul_neg_of_pos_of_neg h4 h2
  linarith

/-- Sharpness: the inequality fails for `4 - sqrt(15) < u/s < 4 + sqrt(15)`. -/
theorem rem22_sharp {s u : ℝ} (hs : 0 < s) (h1 : 4 - Real.sqrt 15 < u / s)
    (h2 : u / s < 4 + Real.sqrt 15) : s ^ 2 + u ^ 2 < 8 * s * u := by
  have a1 : (4 - Real.sqrt 15) * s < u := (lt_div_iff₀ hs).mp h1
  have a2 : u < (4 + Real.sqrt 15) * s := (div_lt_iff₀ hs).mp h2
  have h3 := rem22_factor s u
  have h5 := mul_neg_of_pos_of_neg (sub_pos.mpr a1) (sub_neg.mpr a2)
  linarith

/-- Counterexample showing `u <= s` is needed (`s = 1`, `u = 8`). -/
theorem rem22_iff_needs_le :
    ¬ ∀ s u : ℝ, 0 < s → 0 < u → (8 * s * u ≤ s ^ 2 + u ^ 2 ↔ u / s ≤ 4 - Real.sqrt 15) := by
  intro H
  have := (H 1 8 (by norm_num) (by norm_num)).mp (by norm_num)
  linarith [Real.sqrt_nonneg 15]

/-! ### (c) Size-3 forbidden-midpoint family for `t_i = 2^{-i}`, `h_i = (5/8) t_i^2` -/

namespace Half

/-- `t_i = 2^{-i}`. -/
noncomputable def t (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

theorem scale : Stair.Scale t where
  start := by simp [t]
  pos i := by unfold t; positivity
  half i := by
    unfold t
    rw [pow_succ]
    linarith

theorem tips_eq :
    (t 0, 5 / 8 * t 0 ^ 2) = ((1 : ℝ), (5 / 8 : ℝ)) ∧
      (t 1, 5 / 8 * t 1 ^ 2) = ((1 / 2 : ℝ), (5 / 32 : ℝ)) ∧
      (t 2, 5 / 8 * t 2 ^ 2) = ((1 / 4 : ℝ), (5 / 128 : ℝ)) := by
  norm_num [t]

theorem v0_in : Stair.Inside t (5 / 8) 1 (5 / 8) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    Or.inr ⟨0, by norm_num [t], by norm_num [t]⟩⟩

theorem v1_in : Stair.Inside t (5 / 8) (1 / 2) (5 / 32) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    Or.inr ⟨1, by norm_num [t], by norm_num [t]⟩⟩

theorem v2_in : Stair.Inside t (5 / 8) (1 / 4) (5 / 128) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    Or.inr ⟨2, by norm_num [t], by norm_num [t]⟩⟩

/-- The three pairwise midpoints. -/
theorem mids :
    ((1 : ℝ) + 1 / 2) / 2 = 3 / 4 ∧ ((5 / 8 : ℝ) + 5 / 32) / 2 = 25 / 64 ∧
    ((1 : ℝ) + 1 / 4) / 2 = 5 / 8 ∧ ((5 / 8 : ℝ) + 5 / 128) / 2 = 85 / 256 ∧
    ((1 / 2 : ℝ) + 1 / 4) / 2 = 3 / 8 ∧ ((5 / 32 : ℝ) + 5 / 128) / 2 = 25 / 256 := by
  norm_num

/-- `(3/4, 25/64)` lies in the `i = 0` forbidden window (`x > t_1`, `y < h_0`, `y < x^2`). -/
theorem m01_out : ¬ Stair.Inside t (5 / 8) (3 / 4) (25 / 64) :=
  Stair.window_X scale (by norm_num) (by norm_num) (i := 0) (by norm_num [t]) (by norm_num [t])
    (by norm_num)

/-- `(5/8, 85/256)` lies in the `i = 0` forbidden window. -/
theorem m02_out : ¬ Stair.Inside t (5 / 8) (5 / 8) (85 / 256) :=
  Stair.window_X scale (by norm_num) (by norm_num) (i := 0) (by norm_num [t]) (by norm_num [t])
    (by norm_num)

/-- `(3/8, 25/256)` lies in the `i = 1` forbidden window. -/
theorem m12_out : ¬ Stair.Inside t (5 / 8) (3 / 8) (25 / 256) :=
  Stair.window_X scale (by norm_num) (by norm_num) (i := 1) (by norm_num [t]) (by norm_num [t])
    (by norm_num)

theorem out_of {x0 y0 : ℝ} (o : ¬ Stair.Inside t (5 / 8) x0 y0) :
    ∀ x y : ℝ, x = x0 → y = y0 → ¬ Stair.Inside t (5 / 8) x y := by
  rintro x y rfl rfl
  exact o

/-- No midpoint-safe two-coloring exists: `WholePaint t (5/8) (1/2) 2` is false. -/
theorem not_two_colorable : ¬ Stair.WholePaint t (5 / 8) (1 / 2) 2 := by
  rintro ⟨f, hf⟩
  have h3 : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
  rcases h3 (f (1, 5 / 8)) (f (1 / 2, 5 / 32)) (f (1 / 4, 5 / 128)) with e | e | e
  · exact out_of m01_out _ _ (by norm_num) (by norm_num)
      (Stair.whole_half_mid hf (1, 5 / 8) (1 / 2, 5 / 32) v0_in v1_in e)
  · exact out_of m02_out _ _ (by norm_num) (by norm_num)
      (Stair.whole_half_mid hf (1, 5 / 8) (1 / 4, 5 / 128) v0_in v2_in e)
  · exact out_of m12_out _ _ (by norm_num) (by norm_num)
      (Stair.whole_half_mid hf (1 / 2, 5 / 32) (1 / 4, 5 / 128) v1_in v2_in e)

/-- Combined statement of Remark 2.2(c). -/
theorem remark_2_2_c :
    Stair.Scale t ∧
    (Stair.Inside t (5 / 8) 1 (5 / 8) ∧ Stair.Inside t (5 / 8) (1 / 2) (5 / 32) ∧
      Stair.Inside t (5 / 8) (1 / 4) (5 / 128)) ∧
    (¬ Stair.Inside t (5 / 8) (3 / 4) (25 / 64) ∧ ¬ Stair.Inside t (5 / 8) (5 / 8) (85 / 256) ∧
      ¬ Stair.Inside t (5 / 8) (3 / 8) (25 / 256)) ∧
    ¬ Stair.WholePaint t (5 / 8) (1 / 2) 2 :=
  ⟨scale, ⟨v0_in, v1_in, v2_in⟩, ⟨m01_out, m02_out, m12_out⟩, not_two_colorable⟩

end Half

end P1A

#print axioms Stair.gap_nonpos_iff
#print axioms Stair.gap_pos_iff
#print axioms Stair.F_ratio
#print axioms Stair.band_iff_F
#print axioms Stair.band_iff_point
#print axioms Stair.windows_F
#print axioms Stair.cutoff_F
#print axioms Stair.theorem_6_2_i
#print axioms Stair.whole_least_of_tip_least
#print axioms Stair.chi_shift
#print axioms Stair.chi_whole_eq
#print axioms Stair.abstract_3
#print axioms Stair.Scale.le_half_pow
#print axioms Stair.Scale.tendsto_zero
#print axioms Stair.line_373
#print axioms Stair.whole_half_mid
#print axioms Stair.Pell.b_values
#print axioms Stair.Pell.A_values
#print axioms Stair.Pell.prop_2_1_iii
#print axioms Stair.Pell.F_t
#print axioms Stair.Pell.exact_test_F
#print axioms Stair.Pell.F_examples
#print axioms Stair.Pell.F_examples_approx
#print axioms Stair.Pell.F_examples_order
#print axioms Stair.Pell.paint_examples
#print axioms Stair.Pell.chi_examples
#print axioms Stair.Pell.chi_examples_sInf
#print axioms Stair.Pell.half_no_finite
#print axioms StairGen.closed_rep
#print axioms StairGen.compact
#print axioms StairGen.up_left
#print axioms StairGen.star
#print axioms StairGen.window
#print axioms StairGen.window_tenth
#print axioms StairGen.prop_2_3
#print axioms StairGen.inside_iff
#print axioms StairGen.data_of_scale
#print axioms Stair.compact_X
#print axioms Stair.star_X
#print axioms Stair.closed_rep_X
#print axioms Stair.window_X
#print axioms Stair.compact_star_X
#print axioms P1A.rem22_factor
#print axioms P1A.four_sub_sqrt15_bounds
#print axioms P1A.rem22_sufficient
#print axioms P1A.rem22_iff_of_le
#print axioms P1A.rem22_sharp
#print axioms P1A.rem22_iff_needs_le
#print axioms P1A.Half.tips_eq
#print axioms P1A.Half.not_two_colorable
#print axioms P1A.Half.remark_2_2_c
