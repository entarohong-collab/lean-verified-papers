module

public import StrideDefs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-!
# Paper 3B, Section 2 — Fourier expansion of `T_h` (finite-sum identities (1), (2))

`e(x) = exp(2πi x/p)` is `ZMod.stdAddChar`, `τ = ∑ χ(x) e(x)` is the Gauss sum.
Only `τ² = p` (hence `|τ| = √p`) is used; the sign of `τ` is never used.
-/

namespace LegendreStride

open Finset Complex

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝐞" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

/-- `χ` as a complex-valued multiplicative character. -/
noncomputable def chiC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem chiC_apply (x : ZMod p) : chiC p x = (chi p x : ℂ) := by
  simp [chiC, chi, MulChar.ringHomComp_apply]

/-- The quadratic Gauss sum `τ = ∑ χ(x) e(x)`. -/
noncomputable def tau (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiC p) ZMod.stdAddChar

theorem chiC_ne_one (hp2 : p ≠ 2) : chiC p ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have ha0 : a ≠ 0 := by intro h0; rw [h0, quadraticChar_zero] at ha; norm_num at ha
  have h2 := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h1
  simp only [chiC_apply, chi, ha] at h2
  rw [MulChar.one_apply (IsUnit.mk0 a ha0)] at h2
  norm_num at h2

/-- `τ² = p` for `p ≡ 1 (mod 4)` (Mathlib `gaussSum_sq`). -/
theorem tau_sq (h4 : p % 4 = 1) : tau p ^ 2 = p := by
  have hp2 := p_ne_two_of_mod4 h4
  have hq : (chiC p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have key : gaussSum (chiC p) ZMod.stdAddChar ^ 2 = chiC p (-1) * Fintype.card (ZMod p) :=
    gaussSum_sq (chiC_ne_one hp2) hq (ZMod.isPrimitive_stdAddChar p)
  rw [tau, key, chiC_apply, chi_neg_one h4, ZMod.card]
  simp

theorem norm_tau (h4 : p % 4 = 1) : ‖tau p‖ = Real.sqrt p := by
  have h := congrArg norm (tau_sq (p := p) h4)
  rw [norm_pow, Complex.norm_natCast] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_e (x : ZMod p) : ‖𝐞 x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

/-- `‖1 - e(x)‖ = 2 sin(π x/p)`, `x ∈ {0,…,p-1}`. -/
theorem norm_one_sub_e (x : ZMod p) : ‖1 - 𝐞 x‖ = 2 * Real.sin (Real.pi * x.val / p) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, norm_sub_rev]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have : (2 * ↑Real.pi * I * ↑x.val / ↑p : ℂ) = I * ↑(2 * Real.pi * x.val / p) := by
    push_cast; ring
  rw [this, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  congr 1
  have e2 : 2 * Real.pi * x.val / p / 2 = Real.pi * x.val / p := by ring
  rw [e2, abs_of_nonneg]
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  rw [mul_div_assoc]
  have : (x.val : ℝ) / p ≤ 1 := by
    rw [div_le_one hp0]; exact_mod_cast (ZMod.val_lt x).le
  nlinarith [Real.pi_pos]

theorem sin_val_pos {x : ZMod p} (hx : x ≠ 0) : 0 < Real.sin (Real.pi * x.val / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hv : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < x.val := by exact_mod_cast hv
    positivity
  · rw [mul_div_assoc]
    have : (x.val : ℝ) / p < 1 := by
      rw [div_lt_one hp0]; exact_mod_cast ZMod.val_lt x
    nlinarith [Real.pi_pos]

theorem one_sub_e_ne_zero {x : ZMod p} (hx : x ≠ 0) : 1 - 𝐞 x ≠ 0 := by
  intro h
  have := norm_one_sub_e x
  rw [h, norm_zero] at this
  linarith [sin_val_pos hx]

/-! ### Discrete Fourier transform on `ZMod p` -/

/-- `f̂(k) = ∑ f(x) e(-k x)`. -/
noncomputable def fhat (f : ZMod p → ℂ) (k : ZMod p) : ℂ := ∑ x, f x * 𝐞 (-k * x)

theorem fhat_sub_shift (f : ZMod p → ℂ) (a k : ZMod p) :
    fhat (fun x => f x - f (x - a)) k = fhat f k * (1 - 𝐞 (-k * a)) := by
  unfold fhat
  simp only [sub_mul, sum_sub_distrib]
  have : ∑ x, f (x - a) * 𝐞 (-k * x) = ∑ y, f y * 𝐞 (-k * y) * 𝐞 (-k * a) := by
    rw [← sum_shift a (fun x => f (x - a) * 𝐞 (-k * x))]
    refine sum_congr rfl (fun y _ => ?_)
    rw [add_sub_cancel_right, mul_add, AddChar.map_add_eq_mul]; ring
  rw [this, ← sum_mul]; ring

/-- Fourier inversion: `∑_k f̂(k) e(k y) = p f(y)`. -/
theorem inversion (f : ZMod p → ℂ) (y : ZMod p) :
    ∑ k, fhat f k * 𝐞 (k * y) = p * f y := by
  unfold fhat
  simp only [sum_mul]
  rw [sum_comm]
  have hx : ∀ x, ∑ k, f x * 𝐞 (-k * x) * 𝐞 (k * y) = if x = y then (p : ℂ) * f y else 0 := by
    intro x
    have h := AddChar.sum_mulShift (ψ := (𝐞)) (y - x) (ZMod.isPrimitive_stdAddChar p)
    rw [ZMod.card] at h
    calc ∑ k, f x * 𝐞 (-k * x) * 𝐞 (k * y) = f x * ∑ k, 𝐞 (k * (y - x)) := by
          rw [mul_sum]; refine sum_congr rfl (fun k _ => ?_)
          rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
      _ = _ := by
          rw [h]
          by_cases hxy : x = y
          · subst hxy; simp; ring
          · have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
            simp [this, hxy]
  simp only [hx, sum_ite_eq', mem_univ, ite_true]

/-- `Ĝ(k)(1 - e(-kh))(1 - e(-k)) = χ̂(k)`. -/
theorem Ghat_rel (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) (k : ZMod p) :
    fhat (fun x => (G p h x : ℂ)) k * (1 - 𝐞 (-k * h)) * (1 - 𝐞 (-k)) =
      fhat (fun x => (chi p x : ℂ)) k := by
  have hp2 := p_ne_two_of_mod4 h4
  have e1 : (fun x => (chi p x : ℂ)) = fun x => (S p x : ℂ) - (S p (x - 1) : ℂ) := by
    funext x; rw [← S_sub hp2 x]; push_cast; ring
  have e2 : (fun x => (S p x : ℂ)) = fun x => (G p h x : ℂ) - (G p h (x - h) : ℂ) := by
    funext x; rw [← G_sub h4 hh x]; push_cast; ring
  rw [e1, fhat_sub_shift (fun x => (S p x : ℂ)) 1 k, e2, fhat_sub_shift _ h k, mul_one]

/-- `χ̂(k) = χ(k) τ` for `k ≠ 0` (uses `χ(-1) = 1`). -/
theorem chi_hat (h4 : p % 4 = 1) {k : ZMod p} (hk : k ≠ 0) :
    fhat (fun x => (chi p x : ℂ)) k = (chi p k : ℂ) * tau p := by
  have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
  have hm := gaussSum_mulShift (chiC p) (𝐞) (Units.mk0 (-k) hk')
  simp only [Units.val_mk0] at hm
  have hsq : chiC p (-k) * chiC p (-k) = 1 := by
    rw [chiC_apply]; exact_mod_cast chi_sq_of_ne hk'
  have hg : gaussSum (chiC p) ((𝐞).mulShift (-k)) = fhat (fun x => (chi p x : ℂ)) k := by
    simp only [gaussSum, AddChar.mulShift_apply, chiC_apply, fhat]
  rw [← hg]
  calc gaussSum (chiC p) ((𝐞).mulShift (-k))
      = (chiC p (-k) * chiC p (-k)) * gaussSum (chiC p) ((𝐞).mulShift (-k)) := by rw [hsq, one_mul]
    _ = chiC p (-k) * tau p := by rw [mul_assoc, hm, tau]
    _ = (chi p k : ℂ) * tau p := by rw [chiC_apply, chi_neg h4]

/-- `Ĝ(k) = χ(k) τ / ((1 - e(-kh))(1 - e(-k)))` for `k ≠ 0`. -/
theorem Ghat_eq (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) {k : ZMod p} (hk : k ≠ 0) :
    fhat (fun x => (G p h x : ℂ)) k =
      (chi p k : ℂ) * tau p / ((1 - 𝐞 (-k * h)) * (1 - 𝐞 (-k))) := by
  have h1 := one_sub_e_ne_zero (p := p) (x := -k * h) (mul_ne_zero (neg_ne_zero.mpr hk) hh)
  have h2 := one_sub_e_ne_zero (p := p) (x := -k) (neg_ne_zero.mpr hk)
  rw [eq_div_iff (mul_ne_zero h1 h2), ← mul_assoc, Ghat_rel h4 hh k, chi_hat h4 hk]

/-- **Fourier expansion of `T_h` differences** (Section 2):
`p (T_h(u) - T_h(v)) = ∑_{k ≠ 0} χ(k) τ (e(khu) - e(khv)) / ((1 - e(-kh))(1 - e(-k)))`. -/
theorem fourier_T (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) {u v : ℕ} (hu : u < p) (hv : v < p) :
    (p : ℂ) * ((T p h u : ℂ) - T p h v) =
      ∑ k ∈ univ.erase 0, (chi p k : ℂ) * tau p * (𝐞 (k * (h * u)) - 𝐞 (k * (h * v))) /
        ((1 - 𝐞 (-k * h)) * (1 - 𝐞 (-k))) := by
  rw [← G_eq_T_of_lt hh hu, ← G_eq_T_of_lt hh hv, mul_sub,
    ← inversion (fun x => (G p h x : ℂ)) (h * u), ← inversion (fun x => (G p h x : ℂ)) (h * v),
    ← sum_sub_distrib, ← Finset.add_sum_erase _ _ (mem_univ 0)]
  simp only [zero_mul, sub_self, zero_add]
  refine sum_congr rfl (fun k hk => ?_)
  have hk0 : k ≠ 0 := ne_of_mem_erase hk
  rw [Ghat_eq h4 hh hk0]
  ring

/-- **Bound (1), unnormalized form.** For `u, v < p`,
`|T_h(u) - T_h(v)| ≤ (√p/p) ∑_{k≠0} ‖1 - e(kh(u-v))‖ / (‖1 - e(-kh)‖ ‖1 - e(-k)‖)`. -/
theorem bound_T (h4 : p % 4 = 1) {h : ZMod p} (hh : h ≠ 0) {u v : ℕ} (hu : u < p) (hv : v < p) :
    |((T p h u - T p h v : ℤ) : ℝ)| ≤
      Real.sqrt p / p * ∑ k ∈ univ.erase 0,
        ‖1 - 𝐞 (k * h * ((u : ZMod p) - v))‖ / (‖1 - 𝐞 (-k * h)‖ * ‖1 - 𝐞 (-k)‖) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have key := congrArg norm (fourier_T h4 hh hu hv)
  rw [norm_mul, Complex.norm_natCast] at key
  have hl : ‖((T p h u : ℂ) - T p h v)‖ = |((T p h u - T p h v : ℤ) : ℝ)| := by
    rw [← Complex.norm_intCast]; push_cast; rfl
  rw [hl] at key
  have hle : ‖∑ k ∈ univ.erase 0, (chi p k : ℂ) * tau p * (𝐞 (k * (h * u)) - 𝐞 (k * (h * v))) /
        ((1 - 𝐞 (-k * h)) * (1 - 𝐞 (-k)))‖ ≤
      ∑ k ∈ univ.erase 0, Real.sqrt p *
        (‖1 - 𝐞 (k * h * ((u : ZMod p) - v))‖ / (‖1 - 𝐞 (-k * h)‖ * ‖1 - 𝐞 (-k)‖)) := by
    refine (norm_sum_le _ _).trans (sum_le_sum (fun k hk => le_of_eq ?_))
    have hk0 : k ≠ 0 := ne_of_mem_erase hk
    have hchi : ‖(chi p k : ℂ)‖ = 1 := by
      unfold chi
      rcases quadraticChar_dichotomy hk0 with e | e <;> simp [e]
    have hdiff : ‖𝐞 (k * (h * u)) - 𝐞 (k * (h * v))‖ = ‖1 - 𝐞 (k * h * ((u : ZMod p) - v))‖ := by
      have : 𝐞 (k * (h * u)) - 𝐞 (k * (h * v)) =
          -(𝐞 (k * (h * v)) * (1 - 𝐞 (k * h * ((u : ZMod p) - v)))) := by
        rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul]; ring_nf
      rw [this, norm_neg, norm_mul, norm_e, one_mul]
    rw [norm_div, norm_mul, norm_mul, hchi, norm_tau h4, hdiff, norm_mul]
    ring
  rw [← mul_sum] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith

end LegendreStride
