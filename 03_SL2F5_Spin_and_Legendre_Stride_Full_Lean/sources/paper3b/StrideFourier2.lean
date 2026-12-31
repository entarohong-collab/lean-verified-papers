module

public import StrideFourier

@[expose] public section


/-!
# Paper 3B, Section 2 — the normalized identities (1) and (2)

`a_i = (π/p) csc(π i/p)`, `j(i) = |h i|_p` (least absolute residue), `q = (p-1)/2`.

* `bound1` : `|T_h(u) - T_h(v)| ≤ (p^{3/2}/π²) ∑_{i=1}^{q} a_i a_{j(i)} |sin(π j(i) (u-v)/p)|`, i.e. (1).
* `formula2` : `p (T_1(p-1) - T_1(q-1)) = -(τ/2) ∑_{i=1}^{q} χ(i)(1 - (-1)^i cos(πi/p))/sin²(πi/p)`
  with `τ = ±√p`, i.e. (2) (the sign of `τ` is left open).
* `K1_lower` : `K(p,1) ≥ (p^{3/2}/π²) |∑_{i=1}^{q} χ(i) a_i² (1 - (-1)^i cos(πi/p))/2|`.
-/

namespace LegendreStride

open Finset Complex

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝐞" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

/-- `q = (p-1)/2`. -/
abbrev qq (p : ℕ) : ℕ := (p - 1) / 2

/-- `s(x) = sin(π x/p)` for `x ∈ {0,…,p-1}`. -/
noncomputable def sv (x : ZMod p) : ℝ := Real.sin (Real.pi * x.val / p)

/-- `a_i = (π/p) / sin(π i/p)`. -/
noncomputable def A (p : ℕ) (i : ℕ) : ℝ := (Real.pi / p) / Real.sin (Real.pi * i / p)

/-- `j(i) = |h i|_p ∈ {0,…,q}`. -/
def jj (p : ℕ) [Fact p.Prime] (h : ZMod p) (i : ℕ) : ℕ :=
  if (h * (i : ZMod p)).val ≤ (p - 1) / 2 then (h * (i : ZMod p)).val else p - (h * (i : ZMod p)).val

theorem p_pos_real : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem sv_nonneg (x : ZMod p) : 0 ≤ sv x := by
  unfold sv
  have hp0 := p_pos_real (p := p)
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  rw [mul_div_assoc]
  have : (x.val : ℝ) / p ≤ 1 := by rw [div_le_one hp0]; exact_mod_cast (ZMod.val_lt x).le
  nlinarith [Real.pi_pos]

theorem sin_pi_sub_div {n : ℕ} (hn : n ≤ p) :
    Real.sin (Real.pi * ((p - n : ℕ) : ℝ) / p) = Real.sin (Real.pi * n / p) := by
  have hp0 := p_pos_real (p := p)
  rw [Nat.cast_sub hn]
  have : Real.pi * ((p : ℝ) - n) / p = Real.pi - Real.pi * n / p := by field_simp
  rw [this, Real.sin_pi_sub]

theorem sv_neg (x : ZMod p) : sv (-x) = sv x := by
  unfold sv
  rw [ZMod.neg_val]
  split_ifs with hx
  · simp [hx]
  · exact_mod_cast sin_pi_sub_div (ZMod.val_lt x).le

theorem sv_natCast {i : ℕ} (hi : i < p) : sv (i : ZMod p) = Real.sin (Real.pi * i / p) := by
  unfold sv; rw [ZMod.val_cast_of_lt hi]

theorem sv_intCast (m : ℤ) : sv (m : ZMod p) = |Real.sin (Real.pi * m / p)| := by
  have hp0 := p_pos_real (p := p)
  have hv : (((m : ZMod p).val : ℕ) : ℤ) = m % p := ZMod.val_intCast m
  have hm : (m : ℝ) = ((m % p : ℤ) : ℝ) + ((m / p : ℤ) : ℝ) * p := by
    have h := Int.mul_ediv_add_emod m (p : ℤ)
    have h' : (m : ℝ) = (((p : ℤ) * (m / p) + m % p : ℤ) : ℝ) := by rw [h]
    rw [h']; push_cast; ring
  have hr : (((m : ZMod p).val : ℕ) : ℝ) = ((m % p : ℤ) : ℝ) := by exact_mod_cast hv
  have key : Real.pi * m / p = Real.pi * ((m : ZMod p).val) / p + ((m / p : ℤ) : ℝ) * Real.pi := by
    rw [hr, hm]; field_simp
  rw [key, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact (abs_of_nonneg (sv_nonneg (m : ZMod p))).symm

theorem sv_ne_zero {x : ZMod p} (hx : x ≠ 0) : sv x ≠ 0 := (sin_val_pos hx).ne'

theorem sv_eq_jj (h : ZMod p) (i : ℕ) : sv (h * (i : ZMod p)) = Real.sin (Real.pi * jj p h i / p) := by
  unfold jj sv
  split_ifs
  · rfl
  · exact (sin_pi_sub_div (ZMod.val_lt _).le).symm

theorem jj_cast (h : ZMod p) (i : ℕ) :
    ((jj p h i : ℕ) : ZMod p) = h * i ∨ ((jj p h i : ℕ) : ZMod p) = -(h * i) := by
  unfold jj
  split_ifs
  · left; exact ZMod.natCast_zmod_val _
  · right
    rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]

theorem norm_one_sub_e_sv (x : ZMod p) : ‖1 - 𝐞 x‖ = 2 * sv x := norm_one_sub_e x

/-- Pairing `k ↔ -k`: `∑_{k ≠ 0} F(k) = 2 ∑_{i=1}^{q} F(i)` for even `F`. -/
theorem sum_pair (h4 : p % 4 = 1) (F : ZMod p → ℝ) (hF : ∀ k, F (-k) = F k) :
    ∑ k ∈ univ.erase 0, F k = 2 * ∑ i ∈ Icc 1 (qq p), F (i : ZMod p) := by
  have hp1 := one_lt_p (p := p)
  have hpq : p = 2 * qq p + 1 := by unfold qq; omega
  have h1 : ∑ k ∈ univ.erase 0, F k = ∑ n ∈ Ico 1 p, F (n : ZMod p) := by
    have e := Finset.add_sum_erase univ F (mem_univ 0)
    rw [← sum_range_cast F, range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at e
    simp only [Nat.cast_zero, zero_add] at e
    linarith
  have h2 : ∑ n ∈ Ico 1 p, F (n : ZMod p) =
      ∑ n ∈ Ico 1 (qq p + 1), F (n : ZMod p) + ∑ n ∈ Ico (qq p + 1) p, F (n : ZMod p) :=
    (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  have h3 : ∑ n ∈ Ico (qq p + 1) p, F (n : ZMod p) = ∑ n ∈ Ico 1 (qq p + 1), F (n : ZMod p) := by
    have e := Finset.sum_Ico_reflect (fun j => F (j : ZMod p)) 1 (m := qq p + 1) (n := p) (by omega)
    rw [show p + 1 - (qq p + 1) = qq p + 1 by omega, show p + 1 - 1 = p by omega] at e
    rw [← e]
    refine sum_congr rfl (fun j hj => ?_)
    have hjp : j ≤ p := by simp at hj; omega
    rw [Nat.cast_sub hjp, ZMod.natCast_self, zero_sub, hF]
  rw [h1, h2, h3, ← two_mul, Finset.Ico_add_one_right_eq_Icc]

/-! ### Bound (1) -/

/-- **Bound (1).** For `u, v < p` and `h ≠ 0`:
`|T_h(u) - T_h(v)| ≤ (p √p / π²) ∑_{i=1}^{q} a_i a_{j(i)} |sin(π j(i) (u - v)/p)|`. -/
theorem bound1 (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) {u v : ℕ} (hu : u < p) (hv : v < p) :
    |((T p h u - T p h v : ℤ) : ℝ)| ≤ (p * Real.sqrt p / Real.pi ^ 2) *
      ∑ i ∈ Icc 1 (qq p), A p i * A p (jj p h i) *
        |Real.sin (Real.pi * (jj p h i) * ((u : ℝ) - v) / p)| := by
  have hp0 := p_pos_real (p := p)
  have hpi := Real.pi_pos
  set δ : ZMod p := (u : ZMod p) - v
  let F : ZMod p → ℝ := fun k => sv (k * h * δ) / (sv (k * h) * sv k)
  have hterm : ∀ k ∈ univ.erase (0 : ZMod p),
      ‖1 - 𝐞 (k * h * δ)‖ / (‖1 - 𝐞 (-k * h)‖ * ‖1 - 𝐞 (-k)‖) = F k / 2 := by
    intro k hk
    rw [norm_one_sub_e_sv, norm_one_sub_e_sv, norm_one_sub_e_sv, neg_mul, sv_neg, sv_neg]
    simp only [F]
    have h1 := sv_ne_zero (mul_ne_zero (ne_of_mem_erase hk) hh)
    have h2 := sv_ne_zero (ne_of_mem_erase hk)
    field_simp
  have hFneg : ∀ k, F (-k) = F k := by
    intro k; simp only [F, neg_mul, sv_neg]
  have hB := bound_T h4 hh hu hv
  rw [sum_congr rfl hterm, ← sum_div, sum_pair h4 F hFneg] at hB
  have h2' : (2 * ∑ i ∈ Icc 1 (qq p), F (i : ZMod p)) / 2 = ∑ i ∈ Icc 1 (qq p), F (i : ZMod p) := by ring
  rw [h2'] at hB
  refine hB.trans (le_of_eq ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  have hiq : i ≤ qq p := (mem_Icc.mp hi).2
  have hip : i < p := by unfold qq at hiq; have := one_lt_p (p := p); omega
  have hi0 : (i : ZMod p) ≠ 0 := by
    intro h0
    rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt hip] at h0
    omega
  simp only [F]
  have e1 : sv (i : ZMod p) = Real.sin (Real.pi * i / p) := sv_natCast hip
  have e2 : sv ((i : ZMod p) * h) = Real.sin (Real.pi * jj p h i / p) := by
    rw [mul_comm]; exact sv_eq_jj h i
  have e3 : sv ((i : ZMod p) * h * δ) = |Real.sin (Real.pi * (jj p h i) * ((u : ℝ) - v) / p)| := by
    have : ((i : ZMod p) * h * δ = (((jj p h i : ℤ) * ((u : ℤ) - v) : ℤ) : ZMod p)) ∨
        ((i : ZMod p) * h * δ = -((((jj p h i : ℤ) * ((u : ℤ) - v) : ℤ) : ZMod p))) := by
      rcases jj_cast h i with e | e
      · left; push_cast; rw [e]; simp only [δ]; ring
      · right; push_cast; rw [e]; simp only [δ]; ring
    have hc : (((jj p h i : ℤ) * ((u : ℤ) - v) : ℤ) : ℝ) = (jj p h i : ℝ) * ((u : ℝ) - v) := by
      push_cast; ring
    rcases this with e | e
    · rw [e, sv_intCast, hc, mul_assoc]
    · rw [e, sv_neg, sv_intCast, hc, mul_assoc]
  have hs1 : 0 < Real.sin (Real.pi * i / p) := by rw [← e1]; exact sin_val_pos hi0
  have hs2 : 0 < Real.sin (Real.pi * jj p h i / p) := by
    rw [← e2]; exact sin_val_pos (mul_ne_zero hi0 hh)
  rw [e1, e2, e3]
  unfold A
  field_simp

/-! ### Formula (2) -/

theorem tau_real (h4 : p % 4 = 1) :
    ∃ τr : ℝ, (τr = Real.sqrt p ∨ τr = -Real.sqrt p) ∧ tau p = (τr : ℂ) := by
  have hs : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  have h := tau_sq (p := p) h4
  have : (tau p - Real.sqrt p) * (tau p + Real.sqrt p) = 0 := by
    rw [show (tau p - Real.sqrt p) * (tau p + Real.sqrt p) = tau p ^ 2 - ((Real.sqrt p : ℝ) : ℂ) ^ 2 by ring,
      h, hs, sub_self]
  rcases mul_eq_zero.mp this with e | e
  · exact ⟨Real.sqrt p, Or.inl rfl, sub_eq_zero.mp e⟩
  · exact ⟨-Real.sqrt p, Or.inr rfl, by push_cast; exact eq_neg_of_add_eq_zero_left e⟩

theorem e_over_sq {k : ZMod p} (hk : k ≠ 0) :
    𝐞 (-k) / ((1 - 𝐞 (-k)) * (1 - 𝐞 (-k))) = -1 / ((4 * sv k ^ 2 : ℝ) : ℂ) := by
  set w := 𝐞 (-k) with hw
  have hw1 : ‖w‖ = 1 := norm_e _
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; norm_num at hw1
  have hne : 1 - w ≠ 0 := one_sub_e_ne_zero (neg_ne_zero.mpr hk)
  have hns : ‖1 - w‖ = 2 * sv k := by rw [hw, norm_one_sub_e_sv, sv_neg]
  have hconj : (starRingEnd ℂ) w = w⁻¹ := (Complex.inv_eq_conj hw1).symm
  have hn : (1 - w) * (starRingEnd ℂ) (1 - w) = ((4 * sv k ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hns]; push_cast; ring
  rw [map_sub, map_one, hconj] at hn
  have hs : ((4 * sv k ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← hn]; exact mul_ne_zero hne (by rw [sub_ne_zero]; intro h1; apply hne; rw [← inv_inv w, ← h1, inv_one, sub_self])
  rw [div_eq_div_iff (mul_ne_zero hne hne) hs, ← hn]
  field_simp
  ring

theorem re_e (x : ZMod p) : (𝐞 x).re = Real.cos (2 * Real.pi * x.val / p) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have : (2 * ↑Real.pi * I * ↑x.val / ↑p : ℂ) = ((2 * Real.pi * x.val / p : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem re_e_neg (x : ZMod p) : (𝐞 (-x)).re = (𝐞 x).re := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_e x), Complex.conj_re]

theorem cos_q_term (h4 : p % 4 = 1) {i : ℕ} :
    (𝐞 ((i : ZMod p) * (qq p : ZMod p))).re = (-1) ^ i * Real.cos (Real.pi * i / p) := by
  have hp0 := p_pos_real (p := p)
  have hp1 := one_lt_p (p := p)
  rw [re_e, ← Nat.cast_mul, ZMod.val_natCast]
  have hN : ((i * qq p % p : ℕ) : ℝ) = ((i * qq p : ℕ) : ℝ) - ((i * qq p / p : ℕ) : ℝ) * p := by
    have h := Nat.mod_add_div (i * qq p) p
    have h' : ((i * qq p % p : ℕ) : ℝ) + (p : ℝ) * ((i * qq p / p : ℕ) : ℝ) = ((i * qq p : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith
  have e1 : 2 * Real.pi * ((i * qq p % p : ℕ) : ℝ) / p =
      2 * Real.pi * ((i * qq p : ℕ) : ℝ) / p - ((i * qq p / p : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hN]; field_simp
  have e2 : ∀ (x : ℝ) (n : ℕ), Real.cos (x - n * (2 * Real.pi)) = Real.cos x := by
    intro x n
    have := Real.cos_add_nat_mul_two_pi (x - n * (2 * Real.pi)) n
    rw [sub_add_cancel] at this
    exact this.symm
  rw [e1, e2]
  have hq : (2 * qq p : ℝ) = p - 1 := by
    have : 2 * qq p + 1 = p := by unfold qq; omega
    have : ((2 * qq p + 1 : ℕ) : ℝ) = p := by exact_mod_cast this
    push_cast at this; linarith
  have e3 : 2 * Real.pi * ((i * qq p : ℕ) : ℝ) / p = (i : ℝ) * Real.pi - Real.pi * i / p := by
    push_cast
    rw [show 2 * Real.pi * ((i : ℝ) * qq p) / p = Real.pi * i * (2 * qq p) / p by ring, hq]
    field_simp
  rw [e3, Real.cos_nat_mul_pi_sub]

/-- **Formula (2).** With `τ = ±√p` (sign not used):
`p (T_1(p-1) - T_1(q-1)) = -(τ/2) ∑_{i=1}^{q} χ(i) (1 - (-1)^i cos(π i/p)) / sin²(π i/p)`. -/
theorem formula2 (h4 : p % 4 = 1) (hp5 : 5 ≤ p) :
    ∃ τr : ℝ, (τr = Real.sqrt p ∨ τr = -Real.sqrt p) ∧
      (p : ℝ) * ((T p 1 (p - 1) : ℝ) - T p 1 (qq p - 1)) =
        -(τr / 2) * ∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) *
          (1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / Real.sin (Real.pi * i / p) ^ 2 := by
  obtain ⟨τr, hτr, hτ⟩ := tau_real (p := p) h4
  refine ⟨τr, hτr, ?_⟩
  have hp1 := one_lt_p (p := p)
  have hq1 : 1 ≤ qq p := by unfold qq; omega
  have hF := fourier_T (p := p) h4 (h := 1) one_ne_zero (u := p - 1) (v := qq p - 1) (by omega)
    (by unfold qq; omega)
  let H : ZMod p → ℝ := fun k => (chi p k : ℝ) * (1 - (𝐞 (k * (qq p : ZMod p))).re) / sv k ^ 2
  have hterm : ∀ k ∈ univ.erase (0 : ZMod p),
      (chi p k : ℂ) * tau p * (𝐞 (k * (1 * ((p - 1 : ℕ) : ZMod p))) - 𝐞 (k * (1 * ((qq p - 1 : ℕ) : ZMod p)))) /
        ((1 - 𝐞 (-k * 1)) * (1 - 𝐞 (-k))) =
      ((-(τr / 4) * (chi p k : ℝ) / sv k ^ 2 : ℝ) : ℂ) * (1 - 𝐞 (k * (qq p : ZMod p))) := by
    intro k hk
    have hk0 := ne_of_mem_erase hk
    have hs := sv_ne_zero hk0
    have c1 : ((p - 1 : ℕ) : ZMod p) = -1 := neg_one_eq_cast.symm
    have c2 : ((qq p - 1 : ℕ) : ZMod p) = (qq p : ZMod p) - 1 := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    have e1' : 𝐞 (k * (1 * (-1 : ZMod p))) = 𝐞 (-k) := by congr 1; ring
    have e2' : 𝐞 (-k * 1) = 𝐞 (-k) := by rw [mul_one]
    have e3 : 𝐞 (k * (1 * ((qq p : ZMod p) - 1))) = 𝐞 (-k) * 𝐞 (k * (qq p : ZMod p)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [c1, c2, e1', e3, e2']
    calc _ = (chi p k : ℂ) * tau p * (1 - 𝐞 (k * (qq p : ZMod p))) *
          (𝐞 (-k) / ((1 - 𝐞 (-k)) * (1 - 𝐞 (-k)))) := by ring
      _ = ((-(τr / 4) * (chi p k : ℝ) / sv k ^ 2 : ℝ) : ℂ) * (1 - 𝐞 (k * (qq p : ZMod p))) := by
          rw [e_over_sq hk0, hτ]; push_cast; ring
  rw [sum_congr rfl hterm] at hF
  have hre := congrArg Complex.re hF
  rw [Complex.re_sum] at hre
  simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re] at hre
  have hl : ((p : ℂ) * ((T p 1 (p - 1) : ℂ) - T p 1 (qq p - 1))).re =
      (p : ℝ) * ((T p 1 (p - 1) : ℝ) - T p 1 (qq p - 1)) := by
    simp
  rw [hl] at hre
  rw [hre]
  have hsum : ∑ k ∈ univ.erase (0 : ZMod p), -(τr / 4) * (chi p k : ℝ) / sv k ^ 2 * (1 - (𝐞 (k * (qq p : ZMod p))).re) =
      -(τr / 4) * ∑ k ∈ univ.erase (0 : ZMod p), H k := by
    rw [mul_sum]; refine sum_congr rfl (fun k _ => ?_); simp only [H]; ring
  have hHneg : ∀ k, H (-k) = H k := by
    intro k; simp only [H, sv_neg, chi_neg h4, neg_mul, re_e_neg]
  rw [hsum, sum_pair h4 H hHneg, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hiq : i ≤ qq p := (mem_Icc.mp hi).2
  have hip : i < p := by unfold qq at hiq; omega
  simp only [H]
  rw [cos_q_term h4, sv_natCast hip]
  ring

/-- **Lower bound for `K(p,1)`** from (2):
`K(p,1) ≥ (p √p / π²) |∑_{i=1}^{q} χ(i) a_i² (1 - (-1)^i cos(π i/p))/2|`. -/
theorem K1_lower (h4 : p % 4 = 1) (hp5 : 5 ≤ p) :
    (p * Real.sqrt p / Real.pi ^ 2) *
      |∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) * A p i ^ 2 * ((1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2)| ≤
      (K p 1 : ℝ) := by
  obtain ⟨τr, hτr, h2⟩ := formula2 (p := p) h4 hp5
  have hp0 := p_pos_real (p := p)
  have hpi := Real.pi_pos
  have hp1 := one_lt_p (p := p)
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have habs : |τr| = Real.sqrt p := by rcases hτr with e | e <;> rw [e] <;> simp [abs_of_pos hsp]
  have hK1 : (T p 1 (p - 1) : ℝ) - T p 1 (qq p - 1) ≤ K p 1 := by
    have a1 := Finset.le_sup' (T p 1) (mem_range.mpr (show p - 1 < p by omega))
    have a2 := Finset.inf'_le (T p 1) (mem_range.mpr (show qq p - 1 < p by unfold qq; omega))
    unfold K; exact_mod_cast (by linarith : T p 1 (p - 1) - T p 1 (qq p - 1) ≤ _)
  have hK2 : (T p 1 (qq p - 1) : ℝ) - T p 1 (p - 1) ≤ K p 1 := by
    have a1 := Finset.le_sup' (T p 1) (mem_range.mpr (show qq p - 1 < p by unfold qq; omega))
    have a2 := Finset.inf'_le (T p 1) (mem_range.mpr (show p - 1 < p by omega))
    unfold K; exact_mod_cast (by linarith : T p 1 (qq p - 1) - T p 1 (p - 1) ≤ _)
  have hKabs : |(T p 1 (p - 1) : ℝ) - T p 1 (qq p - 1)| ≤ K p 1 := abs_le.mpr ⟨by linarith, hK1⟩
  have hsum : ∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) * A p i ^ 2 * ((1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / 2) =
      (Real.pi ^ 2 / (2 * (p : ℝ) ^ 2)) * ∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) *
          (1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / Real.sin (Real.pi * i / p) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_); unfold A; field_simp
  have hT : |(T p 1 (p - 1) : ℝ) - T p 1 (qq p - 1)| =
      Real.sqrt p / (2 * p) * |∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) *
          (1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / Real.sin (Real.pi * i / p) ^ 2| := by
    have : (T p 1 (p - 1) : ℝ) - T p 1 (qq p - 1) = (-(τr / 2) / p) * ∑ i ∈ Icc 1 (qq p), (chi p i : ℝ) *
          (1 - (-1) ^ i * Real.cos (Real.pi * i / p)) / Real.sin (Real.pi * i / p) ^ 2 := by
      rw [div_mul_eq_mul_div, ← h2]; field_simp
    rw [this, abs_mul, abs_div, abs_neg, abs_div, habs, abs_of_pos hp0, abs_two]
    field_simp
  rw [hsum, abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.pi ^ 2 / (2 * (p : ℝ) ^ 2))]
  refine le_trans (le_of_eq ?_) (hT ▸ hKabs)
  field_simp

end LegendreStride
