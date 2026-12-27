/-
Q21Band2.lean -- manuscript v2 (English draft, 19 Dec 2026), section 4, on the whole box
`D = {0, ..., 4k-1}^2` and for every `k >= 1`:

* `PD`, `mD`        : `P_D(s) = {w ∈ D : f_s(w) < m_D(s) + 1}`, `f_s(w) = phi(w) - s.w` (`gfun`);
* `lemma6`          : a valid inequality violated by `y_w` has `a_3 < 0` and `w ∈ P_D(s)`;
* `lemma7`          : localisation, `|u - v| < 3.6` (and squared distance `<= 12`) on `P_D(s)`;
* `lemma8`          : `|P_D(s)| <= 3`;
* `prop9`           : every relaxation of `X_k` has at least `16k^2/3` inequalities.

The localisation is proved by a midpoint argument instead of the projection argument of the
manuscript (see `localizeD`).  Lemma 8 reuses the certificates of `Q21Data` together with the
window check `winAll_eq_true` of `Q21Win`.
-/
module

public import Mathlib
public import Q21Data
public import Q21Win
public import Q21Core
public import Q21Main
public import Q21Ext

@[expose] public section


namespace Q21

/-! ### the band `P_D(s)` -/

lemma Dset_nonempty {k : ℕ} (hk : 1 ≤ k) : (Dset k).Nonempty :=
  ⟨(0, 0), mem_Dset'.2 ⟨le_rfl, by omega, le_rfl, by omega⟩⟩

lemma Dset_card (k : ℕ) : (Dset k).card = 16 * k ^ 2 := by
  unfold Dset
  rw [Finset.card_product, Int.card_Icc]
  have : (4 * (k : ℤ) - 1 + 1 - 0).toNat = 4 * k := by omega
  rw [this]; ring

open Classical in
/-- `P_D(s)`, with the minimum `m_D(s)` unfolded (see `mem_PD_iff_min`) -/
noncomputable def PD (k : ℕ) (s1 s2 : ℝ) : Finset (ℤ × ℤ) :=
  (Dset k).filter (fun w => ∀ w' ∈ Dset k, gfun s1 s2 w.1 w.2 < gfun s1 s2 w'.1 w'.2 + 1)

/-- `m_D(s) = min_{w ∈ D} f_s(w)` -/
noncomputable def mD (k : ℕ) (hk : 1 ≤ k) (s1 s2 : ℝ) : ℝ :=
  (Dset k).inf' (Dset_nonempty hk) (fun w => gfun s1 s2 w.1 w.2)

lemma mem_PD {k : ℕ} {s1 s2 : ℝ} {w : ℤ × ℤ} :
    w ∈ PD k s1 s2 ↔ w ∈ Dset k ∧ ∀ w' ∈ Dset k, gfun s1 s2 w.1 w.2 < gfun s1 s2 w'.1 w'.2 + 1 := by
  unfold PD; rw [Finset.mem_filter]

/-- the definition of the manuscript: `P_D(s) = {w ∈ D : f_s(w) < m_D(s) + 1}` -/
theorem mem_PD_iff_min {k : ℕ} (hk : 1 ≤ k) {s1 s2 : ℝ} {w : ℤ × ℤ} :
    w ∈ PD k s1 s2 ↔ w ∈ Dset k ∧ gfun s1 s2 w.1 w.2 < mD k hk s1 s2 + 1 := by
  rw [mem_PD]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    obtain ⟨w', hw', he⟩ := Finset.exists_mem_eq_inf' (Dset_nonempty hk) (fun w => gfun s1 s2 w.1 w.2)
    unfold mD; rw [he]; exact h w' hw'
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun w' hw' => ?_⟩
    have : mD k hk s1 s2 ≤ gfun s1 s2 w'.1 w'.2 := Finset.inf'_le _ hw'
    linarith

/-! ### Lemma 6 -/

/-- **Lemma 6.** If `a . ξ <= β` is valid for `X_k` and violated by `y_w = (w, phi(w) - 1)`
(`w ∈ D`), then `a_3 < 0` and `w ∈ P_D(s)` for `s = -(a_1, a_2)/a_3`. -/
theorem lemma6 (k : ℕ) (a : Fin 3 → ℝ) (β : ℝ) (hval : ∀ x ∈ Xk k, ∑ j, a j * (x j : ℝ) ≤ β)
    {w : ℤ × ℤ} (hw : w ∈ Dset k) (hviol : β < ∑ j, a j * ((ylow w) j : ℝ)) :
    a 2 < 0 ∧ w ∈ PD k (-(a 0) / a 2) (-(a 1) / a 2) := by
  have hX : ∀ x : ℤ × ℤ, x ∈ Dset k →
      a 0 * (x.1 : ℝ) + a 1 * (x.2 : ℝ) + a 2 * (phi x.1 x.2 : ℝ) ≤ β := by
    intro x hx
    have hmem : (![x.1, x.2, phi x.1 x.2] : Fin 3 → ℤ) ∈ Xk k := by
      rw [mem_Xk]
      have := phi_le_Ntop hx
      refine ⟨hx, le_rfl, ?_⟩
      show phi x.1 x.2 ≤ Ntop k
      omega
    have := hval _ hmem
    simpa [Fin.sum_univ_three] using this
  have hY : β < a 0 * (w.1 : ℝ) + a 1 * (w.2 : ℝ) + a 2 * ((phi w.1 w.2 : ℝ) - 1) := by
    simpa [Fin.sum_univ_three, ylow] using hviol
  have hγ : a 2 < 0 := by
    have := hX w hw
    linarith
  refine ⟨hγ, mem_PD.2 ⟨hw, fun w' hw' => ?_⟩⟩
  have e1 : -(a 0) / a 2 = a 0 / (-(a 2)) := by rw [neg_div, div_neg]
  have e2 : -(a 1) / a 2 = a 1 / (-(a 2)) := by rw [neg_div, div_neg]
  rw [e1, e2]
  unfold gfun
  have := band_of_ineq (a 0) (a 1) (a 2) β hγ _ _ _ _ _ _ hY (hX w' hw')
  linarith

/-! ### Lemma 7 (localisation on all of `D`) -/

/-- rounding the midpoint of two points of `[0, L]` against a given direction -/
lemma exists_round_mid (L a : ℤ) (G : ℝ) (ha0 : 0 ≤ a) (haL : a ≤ 2 * L) :
    ∃ w : ℤ, 0 ≤ w ∧ w ≤ L ∧ -1 ≤ 2 * w - a ∧ 2 * w - a ≤ 1 ∧ ((2 * w - a : ℤ) : ℝ) * G ≤ 0 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · refine ⟨a / 2, by omega, by omega, by omega, by omega, ?_⟩
    have : 2 * (a / 2) - a = 0 := by omega
    rw [this]; simp
  · rcases le_or_gt 0 G with hG | hG
    · refine ⟨(a - 1) / 2, by omega, by omega, by omega, by omega, ?_⟩
      have : 2 * ((a - 1) / 2) - a = -1 := by omega
      rw [this]; push_cast; linarith
    · refine ⟨(a + 1) / 2, by omega, by omega, by omega, by omega, ?_⟩
      have : 2 * ((a + 1) / 2) - a = 1 := by omega
      rw [this]; push_cast; linarith

/-- the real-number core of the localisation: with `X_i = u_i - c`, `T = 2w' - (u_1 + u_2)` and
`B = q(w' - c)`, the parallelogram law gives `11 |u_1 - u_2|^2 <= q(u_1 - u_2) < 142` -/
lemma loc_core (X1 Y1 X2 Y2 T1 T2 B : ℝ)
    (hT1 : T1 ^ 2 ≤ 1) (hT2 : T2 ^ 2 ≤ 1)
    (hG1 : T1 * (20 * ((X1 + X2) / 2) - 9 * ((Y1 + Y2) / 2)) ≤ 0)
    (hG2 : T2 * (-9 * ((X1 + X2) / 2) + 20 * ((Y1 + Y2) / 2)) ≤ 0)
    (h1 : 20 * X1 ^ 2 - 18 * X1 * Y1 + 20 * Y1 ^ 2 < B + 21)
    (h2 : 20 * X2 ^ 2 - 18 * X2 * Y2 + 20 * Y2 ^ 2 < B + 21)
    (hB : B = 20 * ((X1 + X2) / 2 + T1 / 2) ^ 2 - 18 * ((X1 + X2) / 2 + T1 / 2) * ((Y1 + Y2) / 2 + T2 / 2)
      + 20 * ((Y1 + Y2) / 2 + T2 / 2) ^ 2) :
    11 * ((X1 - X2) ^ 2 + (Y1 - Y2) ^ 2) < 142 := by
  have hpar : 20 * (X1 - X2) ^ 2 - 18 * (X1 - X2) * (Y1 - Y2) + 20 * (Y1 - Y2) ^ 2 =
      2 * (20 * X1 ^ 2 - 18 * X1 * Y1 + 20 * Y1 ^ 2) + 2 * (20 * X2 ^ 2 - 18 * X2 * Y2 + 20 * Y2 ^ 2)
      - 4 * (20 * ((X1 + X2) / 2) ^ 2 - 18 * ((X1 + X2) / 2) * ((Y1 + Y2) / 2)
        + 20 * ((Y1 + Y2) / 2) ^ 2) := by ring
  have hBe : B = (20 * ((X1 + X2) / 2) ^ 2 - 18 * ((X1 + X2) / 2) * ((Y1 + Y2) / 2)
        + 20 * ((Y1 + Y2) / 2) ^ 2)
      + T1 * (20 * ((X1 + X2) / 2) - 9 * ((Y1 + Y2) / 2))
      + T2 * (-9 * ((X1 + X2) / 2) + 20 * ((Y1 + Y2) / 2))
      + (20 * T1 ^ 2 - 18 * T1 * T2 + 20 * T2 ^ 2) / 4 := by rw [hB]; ring
  have hT : 20 * T1 ^ 2 - 18 * T1 * T2 + 20 * T2 ^ 2 ≤ 58 := by nlinarith [sq_nonneg (T1 + T2)]
  have h11 := q_ge_eleven (X1 - X2) (Y1 - Y2)
  linarith

/-- **localisation on `D`.** Two points `u, v ∈ D` of a band satisfy `11 |u - v|^2 < 142`.
(Midpoint argument: round `(u + v)/2` to a point `w' ∈ D` on the side of decreasing
`q(· - c)`, `c = M^{-1} s / 2`; then `q(w' - c) <= q((u+v)/2 - c) + 14.5`, and the parallelogram
law gives `q(u - v) < 4 (14.5 + 21) = 142`.) -/
theorem localizeD (k : ℕ) (s1 s2 : ℝ) {u v : ℤ × ℤ} (huD : u ∈ Dset k) (hvD : v ∈ Dset k)
    (hbu : ∀ w' ∈ Dset k, gfun s1 s2 u.1 u.2 - 1 < gfun s1 s2 w'.1 w'.2)
    (hbv : ∀ w' ∈ Dset k, gfun s1 s2 v.1 v.2 - 1 < gfun s1 s2 w'.1 w'.2) :
    11 * (((u.1 : ℝ) - v.1) ^ 2 + ((u.2 : ℝ) - v.2) ^ 2) < 142 := by
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = (20 * s1 + 9 * s2) / 638 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = (9 * s1 + 20 * s2) / 638 := ⟨_, rfl⟩
  obtain ⟨qc, hqc⟩ : ∃ q : ℝ, q = 20 * c1 ^ 2 - 18 * c1 * c2 + 20 * c2 ^ 2 := ⟨_, rfl⟩
  have hg : ∀ x y : ℤ, gfun s1 s2 x y = 20 * ((x : ℝ) - c1) ^ 2 - 18 * ((x : ℝ) - c1) * ((y : ℝ) - c2)
      + 20 * ((y : ℝ) - c2) ^ 2 + (psi (x % 4) (y % 4) : ℝ) - qc := by
    intro x y; rw [gfun_center, hqc, hc1, hc2]
  obtain ⟨hu1, hu2, hu3, hu4⟩ := mem_Dset.1 huD
  obtain ⟨hv1, hv2, hv3, hv4⟩ := mem_Dset.1 hvD
  obtain ⟨w1, hw1a, hw1b, hw1c, hw1d, hw1G⟩ := exists_round_mid (4 * (k : ℤ) - 1) (u.1 + v.1)
    (20 * ((((u.1 : ℝ) - c1) + ((v.1 : ℝ) - c1)) / 2) - 9 * ((((u.2 : ℝ) - c2) + ((v.2 : ℝ) - c2)) / 2))
    (by omega) (by omega)
  obtain ⟨w2, hw2a, hw2b, hw2c, hw2d, hw2G⟩ := exists_round_mid (4 * (k : ℤ) - 1) (u.2 + v.2)
    (-9 * ((((u.1 : ℝ) - c1) + ((v.1 : ℝ) - c1)) / 2) + 20 * ((((u.2 : ℝ) - c2) + ((v.2 : ℝ) - c2)) / 2))
    (by omega) (by omega)
  have hwD : (w1, w2) ∈ Dset k := mem_Dset'.2 ⟨hw1a, hw1b, hw2a, hw2b⟩
  have b1 := hbu _ hwD
  have b2 := hbv _ hwD
  simp only at b1 b2
  rw [hg, hg] at b1 b2
  have p0 := psi_real_nonneg (u.1 % 4) (u.2 % 4)
  have p1 := psi_real_nonneg (v.1 % 4) (v.2 % 4)
  have p2 := psi_real_le (w1 % 4) (w2 % 4)
  have hT1 : (((2 * w1 - (u.1 + v.1) : ℤ) : ℝ)) ^ 2 ≤ 1 := by
    have h : (2 * w1 - (u.1 + v.1)) ^ 2 ≤ 1 := by nlinarith
    exact_mod_cast h
  have hT2 : (((2 * w2 - (u.2 + v.2) : ℤ) : ℝ)) ^ 2 ≤ 1 := by
    have h : (2 * w2 - (u.2 + v.2)) ^ 2 ≤ 1 := by nlinarith
    exact_mod_cast h
  have key := loc_core ((u.1 : ℝ) - c1) ((u.2 : ℝ) - c2) ((v.1 : ℝ) - c1) ((v.2 : ℝ) - c2)
    (((2 * w1 - (u.1 + v.1) : ℤ) : ℝ)) (((2 * w2 - (u.2 + v.2) : ℤ) : ℝ))
    (20 * ((w1 : ℝ) - c1) ^ 2 - 18 * ((w1 : ℝ) - c1) * ((w2 : ℝ) - c2) + 20 * ((w2 : ℝ) - c2) ^ 2)
    hT1 hT2 hw1G hw2G (by linarith) (by linarith) (by push_cast; ring)
  simpa only [sub_sub_sub_cancel_right] using key

/-- **Lemma 7 (localisation).** For every `s`, any two points of `P_D(s)` are at Euclidean
distance `< 3.6`; hence their squared distance is at most `12`. -/
theorem lemma7 (k : ℕ) (s1 s2 : ℝ) {u v : ℤ × ℤ} (hu : u ∈ PD k s1 s2) (hv : v ∈ PD k s1 s2) :
    Real.sqrt (((u.1 : ℝ) - v.1) ^ 2 + ((u.2 : ℝ) - v.2) ^ 2) < 3.6 ∧
    (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 ≤ 12 := by
  obtain ⟨huD, hbu⟩ := mem_PD.1 hu
  obtain ⟨hvD, hbv⟩ := mem_PD.1 hv
  have h := localizeD k s1 s2 huD hvD (fun w' hw' => by linarith [hbu w' hw'])
    (fun w' hw' => by linarith [hbv w' hw'])
  constructor
  · rw [Real.sqrt_lt' (by norm_num)]
    have h36 : (3.6 : ℝ) ^ 2 = 12.96 := by norm_num
    rw [h36]
    linarith
  · have hR : (((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 : ℤ) : ℝ) < 13 := by push_cast; linarith
    have : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 < 13 := by exact_mod_cast hR
    omega

/-! ### Lemma 8 -/

lemma winAll_at {rx ry : ℕ} (hrx : rx < 4) (hry : ry < 4) :
    ∀ c ∈ certsAt rx ry, Cert.winOK (rx : ℤ) (ry : ℤ) c = true := by
  have h := winAll_eq_true
  unfold winAll at h
  rw [List.all_eq_true] at h
  have h1 := h rx (List.mem_range.2 hrx)
  rw [List.all_eq_true] at h1
  have h2 := h1 ry (List.mem_range.2 hry)
  rw [List.all_eq_true] at h2
  exact h2

/-- the band lemma on all of `D` (any set of band points has at most 3 elements) -/
theorem band_card_leD (k : ℕ) (s1 s2 : ℝ) (S : Finset (ℤ × ℤ)) (hSD : S ⊆ Dset k)
    (hband : ∀ w ∈ S, ∀ w' ∈ Dset k, gfun s1 s2 w.1 w.2 - 1 < gfun s1 s2 w'.1 w'.2) :
    S.card ≤ 3 := by
  by_contra hcard
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w0, hw0⟩ := hne
  have hD : (Dset k).Nonempty := ⟨w0, hSD hw0⟩
  set G := (Dset k).inf' hD (fun w => gfun s1 s2 w.1 w.2) with hG
  have hSG : ∀ w ∈ S, gfun s1 s2 w.1 w.2 - 1 < G :=
    fun w hw => (Finset.lt_inf'_iff hD).2 (fun w' hw' => hband w hw w' hw')
  have hGD : ∀ w' ∈ Dset k, G ≤ gfun s1 s2 w'.1 w'.2 := fun w' hw' => Finset.inf'_le _ hw'
  have hloc : ∀ u ∈ S, ∀ v ∈ S, (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 ≤ 12 := by
    intro u hu v hv
    have h := localizeD k s1 s2 (hSD hu) (hSD hv) (hband u hu) (hband v hv)
    have hR : (((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 : ℤ) : ℝ) < 13 := by push_cast; linarith
    have : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 < 13 := by exact_mod_cast hR
    omega
  -- any certificate whose support lies in S gives a contradiction (its t-points lie in D)
  have key : ∀ (a : ℤ × ℤ) (c : Cert), c ∈ certsAt (a.1 % 4).toNat (a.2 % 4).toNat →
      (∀ e ∈ c.m, (a.1 + e.2.1, a.2 + e.2.2) ∈ S) → False := by
    intro a c hc hsupp
    obtain ⟨hall, -, -⟩ := checkAll_at (res_lt a.1) (res_lt a.2)
    rw [List.all_eq_true] at hall
    have hv := hall c hc
    rw [res_cast, res_cast] at hv
    have hw := winAll_at (res_lt a.1) (res_lt a.2) c hc
    rw [res_cast, res_cast] at hw
    unfold Cert.winOK at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hw
    apply cert_contra s1 s2 G a.1 a.2 c hv
    · intro e he
      exact hSG (a.1 + e.2.1, a.2 + e.2.2) (hsupp e he)
    · intro e' he'
      obtain ⟨⟨⟨⟨e1, he1, h1⟩, ⟨e2, he2, h2⟩⟩, ⟨e3, he3, h3⟩⟩, ⟨e4, he4, h4⟩⟩ := hw e' he'
      have m1 := mem_Dset'.1 (hSD (hsupp e1 he1))
      have m2 := mem_Dset'.1 (hSD (hsupp e2 he2))
      have m3 := mem_Dset'.1 (hSD (hsupp e3 he3))
      have m4 := mem_Dset'.1 (hSD (hsupp e4 he4))
      have r1 := Int.emod_add_mul_ediv a.1 4
      have r2 := Int.emod_add_mul_ediv a.2 4
      exact hGD (a.1 + e'.2.1, a.2 + e'.2.2) (mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩)
  -- distinct band points are joined by an edge of T
  have hcomp : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (v.1 - u.1, v.2 - u.2) ∈ compatAt (u.1 % 4).toNat (u.2 % 4).toNat := by
    intro u hu v hv huv
    have hd := hloc v hv u hu
    have hpos : 0 < (v.1 - u.1) * (v.1 - u.1) + (v.2 - u.2) * (v.2 - u.2) := by
      by_contra hn
      apply huv
      have h1 : v.1 - u.1 = 0 := by nlinarith [mul_self_nonneg (v.1 - u.1), mul_self_nonneg (v.2 - u.2)]
      have h2 : v.2 - u.2 = 0 := by nlinarith [mul_self_nonneg (v.1 - u.1), mul_self_nonneg (v.2 - u.2)]
      exact Prod.ext (by omega) (by omega)
    have hx3 : -3 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 3 := by
      constructor <;> nlinarith [sq_nonneg (v.2 - u.2)]
    have hy3 : -3 ≤ v.2 - u.2 ∧ v.2 - u.2 ≤ 3 := by
      constructor <;> nlinarith [sq_nonneg (v.1 - u.1)]
    obtain ⟨-, hpair, -⟩ := checkAll_at (res_lt u.1) (res_lt u.2)
    unfold pairOK at hpair
    rw [List.all_eq_true] at hpair
    have h1 := hpair (v.1 - u.1 + 3).toNat (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 (v.2 - u.2 + 3).toNat (List.mem_range.2 (by omega))
    have e1 : (((v.1 - u.1 + 3).toNat : ℕ) : ℤ) - 3 = v.1 - u.1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e2 : (((v.2 - u.2 + 3).toNat : ℕ) : ℤ) - 3 = v.2 - u.2 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [e1, e2] at h2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at h2
    rcases h2 with (h2 | h2) | h2
    · exfalso
      rcases h2 with h | h
      · exact h (by nlinarith)
      · exact h (by nlinarith)
    · exact h2
    · exfalso
      obtain ⟨c, hc, hsupp⟩ := h2
      apply key u c hc
      intro e he
      have := hsupp e he
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simpa using hu
      · rw [h1, h2]
        have : (u.1 + (v.1 - u.1), u.2 + (v.2 - u.2)) = v := Prod.ext (by ring) (by ring)
        rw [this]; exact hv
  -- four band points: a K4 of T, refuted by a certificate
  have hcard' : 2 < (S.erase w0).card := by
    rw [Finset.card_erase_of_mem hw0]; omega
  obtain ⟨b1, hb1, b2, hb2, b3, hb3, h12, h13, h23⟩ := Finset.two_lt_card.1 hcard'
  have hb1S := Finset.mem_of_mem_erase hb1
  have hb2S := Finset.mem_of_mem_erase hb2
  have hb3S := Finset.mem_of_mem_erase hb3
  have hn1 := Finset.ne_of_mem_erase hb1
  have hn2 := Finset.ne_of_mem_erase hb2
  have hn3 := Finset.ne_of_mem_erase hb3
  obtain ⟨-, -, hquad⟩ := checkAll_at (res_lt w0.1) (res_lt w0.2)
  unfold quadOK at hquad
  rw [List.all_eq_true] at hquad
  have q1 := hquad _ (hcomp w0 hw0 b1 hb1S hn1.symm)
  rw [List.all_eq_true] at q1
  have q2 := q1 _ (hcomp w0 hw0 b2 hb2S hn2.symm)
  rw [List.all_eq_true] at q2
  have q3 := q2 _ (hcomp w0 hw0 b3 hb3S hn3.symm)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at q3
  have hres : ∀ b : ℤ × ℤ, ((((w0.1 % 4).toNat : ℕ) : ℤ) + (b.1 - w0.1)) % 4 = b.1 % 4 ∧
      ((((w0.2 % 4).toNat : ℕ) : ℤ) + (b.2 - w0.2)) % 4 = b.2 % 4 := by
    intro b; rw [res_cast, res_cast]; constructor <;> omega
  have cmp : ∀ b b' : ℤ × ℤ, b ∈ S → b' ∈ S → b ≠ b' →
      compat ((((w0.1 % 4).toNat : ℕ) : ℤ) + (b.1 - w0.1)) ((((w0.2 % 4).toNat : ℕ) : ℤ) + (b.2 - w0.2))
        ((b'.1 - w0.1) - (b.1 - w0.1), (b'.2 - w0.2) - (b.2 - w0.2)) = true := by
    intro b b' hb hb' hbb
    unfold compat
    rw [(hres b).1, (hres b).2, decide_eq_true_eq]
    have e : ((b'.1 - w0.1) - (b.1 - w0.1), (b'.2 - w0.2) - (b.2 - w0.2)) = (b'.1 - b.1, b'.2 - b.2) :=
      Prod.ext (by ring) (by ring)
    rw [e]; exact hcomp b hb b' hb' hbb
  have hne12 : (b1.1 - w0.1, b1.2 - w0.2) ≠ (b2.1 - w0.1, b2.2 - w0.2) := by
    intro h; apply h12; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hne13 : (b1.1 - w0.1, b1.2 - w0.2) ≠ (b3.1 - w0.1, b3.2 - w0.2) := by
    intro h; apply h13; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hne23 : (b2.1 - w0.1, b2.2 - w0.2) ≠ (b3.1 - w0.1, b3.2 - w0.2) := by
    intro h; apply h23; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  rcases q3 with h | h
  · rcases h with ((((h | h) | h) | h) | h) | h
    · exact h hne12
    · exact h hne13
    · exact h hne23
    · rw [cmp b1 b2 hb1S hb2S h12] at h; exact Bool.noConfusion h
    · rw [cmp b1 b3 hb1S hb3S h13] at h; exact Bool.noConfusion h
    · rw [cmp b2 b3 hb2S hb3S h23] at h; exact Bool.noConfusion h
  · obtain ⟨c, hc, hsupp⟩ := h
    apply key w0 c hc
    intro e he
    have := hsupp e he
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simpa using hw0
    · rw [h1, h2]
      have : (w0.1 + (b1.1 - w0.1), w0.2 + (b1.2 - w0.2)) = b1 := Prod.ext (by ring) (by ring)
      rw [this]; exact hb1S
    · rw [h1, h2]
      have : (w0.1 + (b2.1 - w0.1), w0.2 + (b2.2 - w0.2)) = b2 := Prod.ext (by ring) (by ring)
      rw [this]; exact hb2S
    · rw [h1, h2]
      have : (w0.1 + (b3.1 - w0.1), w0.2 + (b3.2 - w0.2)) = b3 := Prod.ext (by ring) (by ring)
      rw [this]; exact hb3S

/-- **Lemma 8.** For every `s`, `|P_D(s)| <= 3`. -/
theorem lemma8 (k : ℕ) (s1 s2 : ℝ) : (PD k s1 s2).card ≤ 3 :=
  band_card_leD k s1 s2 (PD k s1 s2) (Finset.filter_subset _ _)
    (fun w hw w' hw' => by linarith [(mem_PD.1 hw).2 w' hw'])

/-! ### Proposition 9 -/

lemma fiber_card_leD (k : ℕ) {n : ℕ} (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ)
    (h : IsRelaxation (Xk k) a b) (i : Fin n) :
    ((Dset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ))).card ≤ 3 := by
  have hval : ∀ x ∈ Xk k, ∑ j, a i j * (x j : ℝ) ≤ b i := fun x hx => (h x).1 hx i
  calc ((Dset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ))).card
      ≤ (PD k (-(a i 0) / a i 2) (-(a i 1) / a i 2)).card := by
        apply Finset.card_le_card
        intro w hw
        exact (lemma6 k (a i) (b i) hval (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2).2
    _ ≤ 3 := lemma8 k _ _

/-- **Proposition 9.** Every relaxation of `X_k` has at least `16k^2/3` inequalities. -/
theorem prop9 (k : ℕ) {n : ℕ} (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ)
    (h : IsRelaxation (Xk k) a b) : 16 * k ^ 2 ≤ 3 * n := by
  classical
  have hsub : Dset k ⊆ Finset.univ.biUnion
      (fun i => (Dset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ))) := by
    intro w hw
    have hnot : ylow w ∉ Xk k := by
      rw [mem_Xk]
      rintro ⟨-, h2, -⟩
      simp [ylow] at h2
    rw [h] at hnot
    obtain ⟨i, hi⟩ := not_forall.1 hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨i, hw, not_le.1 hi⟩
  rw [← Dset_card k]
  calc (Dset k).card ≤ (Finset.univ.biUnion
        (fun i => (Dset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i, ((Dset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, 3 := Finset.sum_le_sum (fun i _ => fiber_card_leD k a b h i)
    _ = 3 * n := by simp [mul_comm]

/-- **Proposition 9, as a number.** `16k^2 <= 3 rc(X_k)`, i.e. `rc(X_k) >= ⌈16k^2/3⌉`. -/
theorem prop9_rcN (k : ℕ) : 16 * k ^ 2 ≤ 3 * rcN (Xk k) := by
  obtain ⟨n, a, b, h⟩ := Xk_has_relaxation k
  have hne : ({n | ∃ (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ), IsRelaxation (Xk k) a b} : Set ℕ).Nonempty :=
    ⟨n, a, b, h⟩
  obtain ⟨a', b', h'⟩ := Nat.sInf_mem hne
  exact prop9 k a' b' h'

theorem prop9_ceil (k : ℕ) : ⌈(16 * (k : ℝ) ^ 2) / 3⌉ ≤ (rcN (Xk k) : ℤ) := by
  rw [Int.ceil_le]
  have h := prop9_rcN k
  have h' : 16 * (k : ℝ) ^ 2 ≤ 3 * (rcN (Xk k) : ℝ) := by exact_mod_cast h
  push_cast
  rw [div_le_iff₀ (by norm_num)]
  linarith

end Q21

#print axioms Q21.mem_PD_iff_min
#print axioms Q21.lemma6
#print axioms Q21.lemma7
#print axioms Q21.lemma8
#print axioms Q21.prop9
#print axioms Q21.prop9_rcN
#print axioms Q21.prop9_ceil
