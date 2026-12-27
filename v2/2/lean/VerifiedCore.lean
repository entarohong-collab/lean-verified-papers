module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Lean.Data.Json

@[expose] public section


set_option Elab.async false
/- Direct excerpts from the released 1.2.3 mathematical library. -/
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Paths
variable {X A : Type*}

def walk (step : A → X → X) (x : X) (w : List A) : X :=
  w.foldl (fun y a => step a y) x

def Always (step : A → X → X) (safe : X → Prop) (x : X) :=
  ∀ w, safe (walk step x w)

def Through (step : A → X → X) (safe : X → Prop) (D : ℕ) (x : X) :=
  ∀ w : List A, w.length ≤ D → safe (walk step x w)

lemma walk_append (step : A → X → X) (x : X) (w₁ w₂ : List A) :
    walk step x (w₁ ++ w₂) = walk step (walk step x w₁) w₂ := by
  unfold walk
  exact List.foldl_append

lemma always_step {step : A → X → X} {safe : X → Prop} {x : X}
    (hx : Always step safe x) (a : A) : Always step safe (step a x) := by
  intro w
  exact hx (a :: w)

lemma always_walk {step : A → X → X} {safe : X → Prop} {x : X}
    (hx : Always step safe x) (w : List A) : Always step safe (walk step x w) := by
  intro w'
  rw [← walk_append]
  exact hx (w ++ w')

theorem induction_bound {step : A → X → X} {safe inv : X → Prop}
    (out : ∀ x, inv x → safe x)
    (next : ∀ a x, inv x → inv (step a x)) {x : X} (hx : inv x) :
    Always step safe x := by
  intro w
  induction w generalizing x with
  | nil => exact out _ hx
  | cons a u ih => exact ih (next a x hx)

theorem exact_test {step : A → X → X} {safe inv : X → Prop} {D : ℕ}
    (out : ∀ x, inv x → safe x)
    (next : ∀ a x, inv x → inv (step a x))
    (cover : ∀ x, Through step safe D x → inv x) (x : X) :
    (Always step safe x ↔ inv x) ∧ (Always step safe x ↔ Through step safe D x) := by
  have small : Always step safe x → Through step safe D x := fun h w _ => h w
  have full := fun h => induction_bound out next (x := x) h
  exact ⟨⟨fun h => cover x (small h), full⟩, ⟨small, fun h => full (cover x h)⟩⟩

theorem exact_test_with_rays {step : A → X → X} {safe inv : X → Prop}
    (out : ∀ x, inv x → safe x)
    (next : ∀ a x, inv x → inv (step a x))
    (nec : ∀ x, Always step safe x → inv x) (x : X) :
    Always step safe x ↔ inv x :=
  ⟨nec x, induction_bound out next⟩

def repeatWalk (step : A → X → X) (w : List A) : ℕ → X → X
  | 0, x => x
  | n + 1, x => repeatWalk step w n (walk step x w)

lemma always_repeatWalk {step : A → X → X} {safe : X → Prop} (w : List A) :
    ∀ n x, Always step safe x → Always step safe (repeatWalk step w n x)
  | 0, _, hx => hx
  | n + 1, x, hx => always_repeatWalk w n (walk step x w) (always_walk hx w)

theorem jordan_ray_necessary {step : A → X → X} {safe : X → Prop}
    {u r : X → ℝ} (w : List A)
    (hu : ∀ x, Always step safe x → 0 ≤ u x)
    (hstep_u : ∀ x, u (walk step x w) = u x + r x)
    (hstep_r : ∀ x, r (walk step x w) = r x)
    {x : X} (hx : Always step safe x) : 0 ≤ r x := by
  have hiter : ∀ n : ℕ, u (repeatWalk step w n x) = u x + (n : ℝ) * r x ∧
      r (repeatWalk step w n x) = r x := by
    intro n
    induction n generalizing x with
    | zero => simp [repeatWalk]
    | succ n ih =>
      have ih' := ih (x := walk step x w) (always_walk hx w)
      rw [repeatWalk, ih'.1, ih'.2, hstep_u, hstep_r]
      push_cast
      exact ⟨by ring, rfl⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (u x / (-r x))
  have hmul : u x < (n : ℝ) * (-r x) := (div_lt_iff₀ (by linarith)).mp hn
  have hnonneg := hu (repeatWalk step w n x) (always_repeatWalk w n x hx)
  rw [(hiter n).1] at hnonneg
  linarith

theorem dominant_eigenray_necessary {step : A → X → X} {safe : X → Prop}
    {u r e : X → ℝ} {lam mu : ℝ} (w : List A)
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu : mu < lam)
    (hu : ∀ x, Always step safe x → 0 ≤ u x)
    (hdec : ∀ x, u x = r x + e x)
    (hstep_r : ∀ x, r (walk step x w) = lam * r x)
    (hstep_e : ∀ x, |e (walk step x w)| ≤ mu * |e x|)
    {x : X} (hx : Always step safe x) : 0 ≤ r x := by
  have hiter : ∀ n : ℕ, r (repeatWalk step w n x) = lam ^ n * r x ∧
      |e (repeatWalk step w n x)| ≤ mu ^ n * |e x| := by
    intro n
    induction n generalizing x with
    | zero => simp [repeatWalk]
    | succ n ih =>
      have ih' := ih (x := walk step x w) (always_walk hx w)
      rw [repeatWalk, ih'.1, hstep_r]
      refine ⟨by ring, ?_⟩
      calc |e (repeatWalk step w n (walk step x w))|
          ≤ mu ^ n * |e (walk step x w)| := ih'.2
        _ ≤ mu ^ n * (mu * |e x|) := mul_le_mul_of_nonneg_left (hstep_e x) (by positivity)
        _ = mu ^ (n + 1) * |e x| := by ring
  by_contra hneg
  push Not at hneg
  have hratio_pos : 0 < (lam - mu) / lam := div_pos (by linarith) hlam
  obtain ⟨n, hn⟩ := exists_nat_gt (|e x| / ((-r x) * ((lam - mu) / lam)))
  have hbern : ∀ k : ℕ, (1 + (k : ℝ) * ((lam - mu) / lam)) * (mu / lam) ^ k ≤ 1 := by
    intro k
    have hq : 0 ≤ mu / lam := div_nonneg hmu0 hlam.le
    have h1q : 0 ≤ 1 - mu / lam := by
      have : mu / lam ≤ 1 := (div_le_one hlam).mpr hmu.le
      linarith
    have h_eq : (lam - mu) / lam = 1 - mu / lam := by field_simp
    rw [h_eq]
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      have hsub : (1 + ((k : ℝ) + 1) * (1 - mu / lam)) * (mu / lam) ≤
          1 + (k : ℝ) * (1 - mu / lam) := by
        nlinarith [sq_nonneg (1 - mu / lam)]
      calc (1 + ((k : ℝ) + 1) * (1 - mu / lam)) * (mu / lam) ^ (k + 1)
          = ((1 + ((k : ℝ) + 1) * (1 - mu / lam)) * (mu / lam)) * (mu / lam) ^ k := by ring
        _ ≤ (1 + (k : ℝ) * (1 - mu / lam)) * (mu / lam) ^ k :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ ≤ 1 := ih
  have hden_pos : 0 < 1 + (n : ℝ) * ((lam - mu) / lam) := by positivity
  have hpow_le : (mu / lam) ^ n ≤ 1 / (1 + (n : ℝ) * ((lam - mu) / lam)) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    exact hbern n
  have he_lt : |e x| * (mu / lam) ^ n < -r x := by
    have h1 : |e x| < (n : ℝ) * ((-r x) * ((lam - mu) / lam)) :=
      (div_lt_iff₀ (mul_pos (by linarith) hratio_pos)).mp hn
    have h2 : |e x| < (-r x) * (1 + (n : ℝ) * ((lam - mu) / lam)) := by nlinarith
    have h3 : |e x| / (1 + (n : ℝ) * ((lam - mu) / lam)) < -r x :=
      (div_lt_iff₀ hden_pos).mpr h2
    calc |e x| * (mu / lam) ^ n
        ≤ |e x| * (1 / (1 + (n : ℝ) * ((lam - mu) / lam))) :=
          mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = |e x| / (1 + (n : ℝ) * ((lam - mu) / lam)) := by ring
      _ < -r x := h3
  have hnonneg := hu (repeatWalk step w n x) (always_repeatWalk w n x hx)
  rw [hdec, (hiter n).1] at hnonneg
  have he_bound : e (repeatWalk step w n x) ≤ mu ^ n * |e x| :=
    (le_abs_self _).trans (hiter n).2
  have hlam_pow : 0 < lam ^ n := pow_pos hlam n
  have hmu_eq : mu ^ n * |e x| = lam ^ n * (|e x| * (mu / lam) ^ n) := by
    rw [div_pow]; field_simp [hlam_pow.ne']
  have hstrict : lam ^ n * (|e x| * (mu / lam) ^ n) < lam ^ n * (-r x) :=
    mul_lt_mul_of_pos_left he_lt hlam_pow
  linarith

end Paths
namespace Paths
variable {X A : Type*}

/-! ### Layer 3: Nonlinear Quadratic / SOS / Ellipsoidal & Conic Invariants -/

theorem quadratic_lyapunov_safety {step : A → X → X} {safe : X → Prop}
    {V : X → ℝ} {R2 : ℝ}
    (hdec : ∀ a y, V (step a y) ≤ V y)
    (hout : ∀ y, V y ≤ R2 → safe y)
    {x : X} (hinit : V x ≤ R2) : Always step safe x := by
  exact induction_bound (inv := fun y => V y ≤ R2) hout (fun a y hy => (hdec a y).trans hy) hinit

theorem quadratic_cone_invariant {step : A → X → X} {safe : X → Prop}
    {Q : X → ℝ} {alpha : A → ℝ}
    (halpha : ∀ a, 0 ≤ alpha a)
    (hinv : ∀ a y, alpha a * Q y ≤ Q (step a y))
    (hout : ∀ y, 0 ≤ Q y → safe y)
    {x : X} (hinit : 0 ≤ Q x) : Always step safe x := by
  exact induction_bound (inv := fun y => 0 ≤ Q y) hout
    (fun a y hy => (mul_nonneg (halpha a) hy).trans (hinv a y)) hinit

/-! ### Layer 2 (Upgraded): Arbitrary-Order Polynomial & Higher Jordan Rays -/

theorem poly_growth_ray_necessary {step : A → X → X} {safe : X → Prop}
    {u r : X → ℝ} (w : List A) (m : ℕ) (hm : 0 < m)
    (hu : ∀ x, Always step safe x → 0 ≤ u x)
    (hpoly : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      u (repeatWalk step w n x) ≤ C * (n : ℝ) ^ (m - 1) + r x * (n : ℝ) ^ m)
    {x : X} (hx : Always step safe x) : 0 ≤ r x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨C, hC0, hC⟩ := hpoly x
  obtain ⟨n0, hn0⟩ := exists_nat_gt (C / (-r x))
  set n := max n0 1
  have hn1 : 1 ≤ n := le_max_right n0 1
  have hn_gt : C / (-r x) < (n : ℝ) := lt_of_lt_of_le hn0 (by exact_mod_cast le_max_left n0 1)
  have hmul : C < (n : ℝ) * (-r x) := (div_lt_iff₀ (by linarith)).mp hn_gt
  have hnonneg := hu (repeatWalk step w n x) (always_repeatWalk w n x hx)
  have hub := hC n hn1
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (m - 1) := pow_pos (by exact_mod_cast hn1) (m - 1)
  have hpow_eq : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  rw [hpow_eq] at hub
  have hneg_rhs : C * (n : ℝ) ^ (m - 1) + r x * ((n : ℝ) ^ (m - 1) * (n : ℝ)) < 0 := by
    have hfac : C * (n : ℝ) ^ (m - 1) + r x * ((n : ℝ) ^ (m - 1) * (n : ℝ)) =
        (n : ℝ) ^ (m - 1) * (C + (n : ℝ) * r x) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg hpow_pos (by linarith)
  linarith

theorem jordan2_ray_necessary {step : A → X → X} {safe : X → Prop}
    {u v r : X → ℝ} (w : List A)
    (hu : ∀ x, Always step safe x → 0 ≤ u x)
    (hstep_u : ∀ x, u (walk step x w) = u x + v x)
    (hstep_v : ∀ x, v (walk step x w) = v x + r x)
    (hstep_r : ∀ x, r (walk step x w) = r x)
    {x : X} (hx : Always step safe x) : 0 ≤ r x := by
  have hiter : ∀ n : ℕ, ∀ y : X,
      u (repeatWalk step w n y) = u y + (n : ℝ) * v y + ((n : ℝ) * ((n : ℝ) - 1) / 2) * r y ∧
      v (repeatWalk step w n y) = v y + (n : ℝ) * r y ∧
      r (repeatWalk step w n y) = r y := by
    intro n
    induction n with
    | zero => intro y; simp [repeatWalk]
    | succ n ih =>
      intro y
      have ih' := ih (walk step y w)
      rw [repeatWalk, ih'.1, ih'.2.1, ih'.2.2, hstep_u, hstep_v, hstep_r]
      push_cast
      exact ⟨by ring, by ring, rfl⟩
  have hhalf : 0 ≤ r x / 2 := by
    apply poly_growth_ray_necessary (u := u) (r := fun y => r y / 2) w 2 (by decide) hu
    · intro y
      refine ⟨|u y| + |v y| + |r y|, by positivity, ?_⟩
      intro n hn1
      rw [(hiter n y).1]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h1 : u y ≤ |u y| * (n : ℝ) := by
        have := le_abs_self (u y)
        nlinarith [abs_nonneg (u y)]
      have h2 : (n : ℝ) * v y ≤ |v y| * (n : ℝ) := by
        have := le_abs_self (v y)
        nlinarith
      have h3 : -(n : ℝ) * (r y / 2) ≤ |r y| * (n : ℝ) := by
        have := neg_le_abs (r y)
        nlinarith [abs_nonneg (r y)]
      have hpow : ((n : ℝ) ^ (2 - 1) : ℝ) = (n : ℝ) := by norm_num
      rw [hpow]
      nlinarith
    · exact hx
  linarith

/-! ### Layer 2 + Layer 3 Hybrid: Complex-Conjugate Residual Quadratic Eigenray -/

theorem hybrid_complex_eigenray_necessary {step : A → X → X} {safe : X → Prop}
    {u r e E : X → ℝ} {lam mu2 : ℝ} (w : List A)
    (hlam : 0 < lam) (hmu2_0 : 0 ≤ mu2) (hmu2 : mu2 < lam ^ 2)
    (hu : ∀ x, Always step safe x → 0 ≤ u x)
    (hdec : ∀ x, u x = r x + e x)
    (hE0 : ∀ x, 0 ≤ E x)
    (heE : ∀ x, (e x) ^ 2 ≤ E x)
    (hstep_r : ∀ x, r (walk step x w) = lam * r x)
    (hstep_E : ∀ x, E (walk step x w) ≤ mu2 * E x)
    {x : X} (hx : Always step safe x) : 0 ≤ r x := by
  have hiter : ∀ n : ℕ, ∀ y : X,
      r (repeatWalk step w n y) = lam ^ n * r y ∧
      E (repeatWalk step w n y) ≤ mu2 ^ n * E y := by
    intro n
    induction n with
    | zero => intro y; simp [repeatWalk]
    | succ n ih =>
      intro y
      have ih' := ih (walk step y w)
      rw [repeatWalk, ih'.1, hstep_r]
      refine ⟨by ring, ?_⟩
      calc E (repeatWalk step w n (walk step y w))
          ≤ mu2 ^ n * E (walk step y w) := ih'.2
        _ ≤ mu2 ^ n * (mu2 * E y) := mul_le_mul_of_nonneg_left (hstep_E y) (by positivity)
        _ = mu2 ^ (n + 1) * E y := by ring
  by_contra hneg
  push Not at hneg
  set L2 : ℝ := lam ^ 2
  have hL2 : 0 < L2 := sq_pos_of_pos hlam
  have hgap : 0 < (L2 - mu2) / L2 := div_pos (by linarith) hL2
  have hr2 : 0 < (-r x) ^ 2 := sq_pos_of_pos (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (E x / ((-r x) ^ 2 * ((L2 - mu2) / L2)))
  have hbern : ∀ k : ℕ, (1 + (k : ℝ) * ((L2 - mu2) / L2)) * (mu2 / L2) ^ k ≤ 1 := by
    intro k
    have hq : 0 ≤ mu2 / L2 := div_nonneg hmu2_0 hL2.le
    have h1q : 0 ≤ 1 - mu2 / L2 := by
      have : mu2 / L2 ≤ 1 := (div_le_one hL2).mpr hmu2.le
      linarith
    have h_eq : (L2 - mu2) / L2 = 1 - mu2 / L2 := by field_simp
    rw [h_eq]
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      have hsub : (1 + ((k : ℝ) + 1) * (1 - mu2 / L2)) * (mu2 / L2) ≤
          1 + (k : ℝ) * (1 - mu2 / L2) := by
        nlinarith [sq_nonneg (1 - mu2 / L2)]
      calc (1 + ((k : ℝ) + 1) * (1 - mu2 / L2)) * (mu2 / L2) ^ (k + 1)
          = ((1 + ((k : ℝ) + 1) * (1 - mu2 / L2)) * (mu2 / L2)) * (mu2 / L2) ^ k := by ring
        _ ≤ (1 + (k : ℝ) * (1 - mu2 / L2)) * (mu2 / L2) ^ k :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ ≤ 1 := ih
  have hden_pos : 0 < 1 + (n : ℝ) * ((L2 - mu2) / L2) := by positivity
  have hpow_le : (mu2 / L2) ^ n ≤ 1 / (1 + (n : ℝ) * ((L2 - mu2) / L2)) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    exact hbern n
  have hE_lt : E x * (mu2 / L2) ^ n < (-r x) ^ 2 := by
    have h1 : E x < (n : ℝ) * ((-r x) ^ 2 * ((L2 - mu2) / L2)) :=
      (div_lt_iff₀ (mul_pos hr2 hgap)).mp hn
    have h2 : E x < (-r x) ^ 2 * (1 + (n : ℝ) * ((L2 - mu2) / L2)) := by nlinarith
    have h3 : E x / (1 + (n : ℝ) * ((L2 - mu2) / L2)) < (-r x) ^ 2 := (div_lt_iff₀ hden_pos).mpr h2
    calc E x * (mu2 / L2) ^ n
        ≤ E x * (1 / (1 + (n : ℝ) * ((L2 - mu2) / L2))) :=
          mul_le_mul_of_nonneg_left hpow_le (hE0 x)
      _ = E x / (1 + (n : ℝ) * ((L2 - mu2) / L2)) := by ring
      _ < (-r x) ^ 2 := h3
  have hnonneg := hu (repeatWalk step w n x) (always_repeatWalk w n x hx)
  rw [hdec, (hiter n x).1] at hnonneg
  have hlam_n : 0 < lam ^ n := pow_pos hlam n
  have hle_e : lam ^ n * (-r x) ≤ e (repeatWalk step w n x) := by linarith
  have hsq : (lam ^ n * (-r x)) ^ 2 ≤ (e (repeatWalk step w n x)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hlam_n.le (by linarith)) hle_e 2
  have hE_n := (hiter n x).2
  have hcomb : L2 ^ n * (-r x) ^ 2 ≤ mu2 ^ n * E x := by
    have h1 : L2 ^ n * (-r x) ^ 2 = (lam ^ n * (-r x)) ^ 2 := by
      dsimp [L2]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
    linarith [heE (repeatWalk step w n x)]
  have hL2n : 0 < L2 ^ n := pow_pos hL2 n
  have hmu_eq : mu2 ^ n * E x = L2 ^ n * (E x * (mu2 / L2) ^ n) := by
    rw [div_pow]; field_simp [hL2n.ne']
  have hstrict : L2 ^ n * (E x * (mu2 / L2) ^ n) < L2 ^ n * (-r x) ^ 2 :=
    mul_lt_mul_of_pos_left hE_lt hL2n
  linarith

end Paths
set_option autoImplicit false
open Filter Topology Finset

namespace LimitRows

/-- The top coefficient of a polynomial is its normalized limit at the naturals. -/
theorem top_limit (k : ℕ) (c : ℕ → ℝ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range (k+1), c i * (n:ℝ)^i) / (n:ℝ)^k) atTop (𝓝 (c k)) := by
  let P : ℝ → ℝ := fun y => ∑ i ∈ range (k+1), c i * y^(k-i)
  have cont : Continuous P := by fun_prop
  have P0 : P 0 = c k := by
    simp only [P, sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    rw [sum_eq_zero, zero_add]
    intro i hi
    rw [mem_range] at hi
    rw [zero_pow (by omega), mul_zero]
  have lim : Tendsto (fun n : ℕ => P ((n:ℝ)⁻¹)) atTop (𝓝 (c k)) := by
    rw [← P0]
    exact (cont.tendsto 0).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  apply lim.congr'
  rw [EventuallyEq, eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [P]
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by rw [mem_range] at hi; omega
  have e : (n:ℝ)^k = (n:ℝ)^(k-i) * (n:ℝ)^i := by rw [← pow_add, Nat.sub_add_cancel hik]
  rw [e, inv_pow]
  field_simp

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exact closed form of `M^n (s 0)` from the chain identities
    `M s_l = ρ ∑_i C(i,l) s_i`, `l ≤ k`. -/
theorem closed_form (M : Module.End ℝ V) (ρ : ℝ) (k : ℕ) (s : ℕ → V)
    (chain : ∀ l ∈ range (k+1), M (s l) = ρ • ∑ i ∈ range (k+1), ((i.choose l : ℕ) : ℝ) • s i)
    (n : ℕ) : (M^n) (s 0) = ρ^n • ∑ i ∈ range (k+1), ((n:ℝ)^i) • s i := by
  induction n with
  | zero => simp [sum_range_succ']
  | succ n ih =>
    have binom : ∀ i ∈ range (k+1),
        ∑ l ∈ range (k+1), (n:ℝ)^l * ((i.choose l : ℕ) : ℝ) = ((n:ℝ)+1)^i := by
      intro i hi
      rw [mem_range] at hi
      rw [add_pow]
      simp only [one_pow, mul_one]
      symm
      have sub : range (i+1) ⊆ range (k+1) := by
        intro x hx
        simp only [mem_range] at hx ⊢
        omega
      apply sum_subset sub
      intro l _ hl
      rw [mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    have step : ∑ l ∈ range (k+1), M ((n:ℝ)^l • s l)
        = ρ • ∑ i ∈ range (k+1), (((n:ℝ)+1)^i) • s i := by
      calc ∑ l ∈ range (k+1), M ((n:ℝ)^l • s l)
          = ∑ l ∈ range (k+1), ∑ i ∈ range (k+1),
              (ρ * ((n:ℝ)^l * ((i.choose l : ℕ) : ℝ))) • s i := by
            apply sum_congr rfl
            intro l hl
            rw [map_smul, chain l hl, smul_sum, smul_sum]
            apply sum_congr rfl
            intro i _
            rw [smul_smul, smul_smul]
            congr 1
            ring
        _ = ∑ i ∈ range (k+1), ∑ l ∈ range (k+1),
              (ρ * ((n:ℝ)^l * ((i.choose l : ℕ) : ℝ))) • s i := sum_comm
        _ = ρ • ∑ i ∈ range (k+1), (((n:ℝ)+1)^i) • s i := by
            rw [smul_sum]
            apply sum_congr rfl
            intro i hi
            rw [← sum_smul, ← mul_sum, binom i hi, smul_smul]
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, map_sum, step, smul_smul, ← pow_succ]
    push_cast
    rfl

/-- A finite sum of slower exponential-polynomial terms is negligible against `ρ^n n^k`. -/
theorem remainder_small {k m : ℕ} {ρ : ℝ} (pos : 0 < ρ) (μ : ℕ → ℝ) (K : ℕ → ℕ)
    (s : ℕ → ℕ → V) (dom : ∀ j ∈ range m, |μ j| < ρ) (φ : V →ₗ[ℝ] ℝ) :
    Tendsto (fun n : ℕ => φ (∑ j ∈ range m, (μ j)^n • ∑ i ∈ range (K j + 1),
      ((n:ℝ)^i) • s j i) / (ρ^n * (n:ℝ)^k)) atTop (𝓝 0) := by
  have hρ : ρ ≠ 0 := pos.ne'
  have inv0 : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^k) atTop (𝓝 ((0:ℝ)^k)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow k
  have each : ∀ j ∈ range m, ∀ i ∈ range (K j + 1),
      Tendsto (fun n : ℕ => φ (s j i) * (((n:ℝ)^i * (μ j/ρ)^n) * ((n:ℝ)⁻¹)^k))
        atTop (𝓝 0) := by
    intro j hj i _
    have r : |μ j / ρ| < 1 := by
      rw [abs_div, abs_of_pos pos, div_lt_one pos]
      exact dom j hj
    have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one i r).mul inv0).const_mul (φ (s j i))
    rwa [zero_mul, mul_zero] at h
  have total := tendsto_finsetSum (range m)
    (fun j hj => tendsto_finsetSum (range (K j + 1)) (each j hj))
  simp only [sum_const_zero] at total
  refine total.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  rw [mul_sum, sum_div]
  apply sum_congr rfl
  intro i _
  rw [div_pow, inv_pow]
  field_simp

section Orbit
variable {A : Type*} (T : A → Module.End ℝ V)

/-- Rows reached from `g`; the first letter acts first. -/
def walk (g : V) (w : List A) : V := w.foldl (fun r a => T a r) g

def InOrbit (g r : V) : Prop := ∃ w, walk T g w = r

/-- The endomorphism of a word. -/
def word (v : List A) : Module.End ℝ V := v.foldl (fun f a => T a * f) 1

lemma walk_append (g : V) (u v : List A) : walk T g (u ++ v) = walk T (walk T g u) v := by
  simp [walk, List.foldl_append]

lemma fold_apply (v : List A) : ∀ (F : Module.End ℝ V) (r : V),
    (v.foldl (fun f a => T a * f) F) r = walk T (F r) v := by
  induction v with
  | nil => intro F r; rfl
  | cons a v ih =>
    intro F r
    simp only [List.foldl_cons]
    rw [ih, Module.End.mul_apply]
    rfl

lemma walk_word (v : List A) (r : V) : walk T r v = word T v r := by
  rw [word, fold_apply]
  rfl

lemma walk_power (v : List A) (n : ℕ) : ∀ g : V,
    walk T g (List.flatten (List.replicate n v)) = (word T v ^ n) g := by
  induction n with
  | zero => intro g; simp [walk]
  | succ n ih =>
    intro g
    rw [List.replicate_succ, List.flatten_cons, walk_append, ih, walk_word, pow_succ,
      Module.End.mul_apply]

/-- `r` is admitted: it is the top coefficient of a family of real rows
    `f n = ρ^n (∑_{i ≤ k} n^i s_i) + e n`, with `e` negligible against `ρ^n n^k`. -/
def Certified (g r : V) : Prop :=
  ∃ (f : ℕ → V) (ρ : ℝ) (k : ℕ) (s e : ℕ → V), 0 < ρ ∧ s k = r ∧
    (∀ n, InOrbit T g (f n)) ∧
    (∀ n, f n = ρ^n • ∑ i ∈ range (k+1), ((n:ℝ)^i) • s i + e n) ∧
    ∀ φ : V →ₗ[ℝ] ℝ, Tendsto (fun n : ℕ => φ (e n) / (ρ^n * (n:ℝ)^k)) atTop (𝓝 0)

/-- Necessity: an admitted row is nonnegative wherever all real rows are. -/
theorem certified_nonneg {g r : V} (φ : V →ₗ[ℝ] ℝ) (all : ∀ w, 0 ≤ φ (walk T g w))
    (hr : Certified T g r) : 0 ≤ φ r := by
  obtain ⟨f, ρ, k, s, e, pos, top, orb, form, small⟩ := hr
  have h3 := (top_limit k (fun i => φ (s i))).add (small φ)
  rw [add_zero, top] at h3
  have lim : Tendsto (fun n : ℕ => φ (f n) / (ρ^n * (n:ℝ)^k)) atTop (𝓝 (φ r)) := by
    refine h3.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hs : ∑ i ∈ range (k+1), (n:ℝ)^i * φ (s i)
        = ∑ i ∈ range (k+1), φ (s i) * (n:ℝ)^i := sum_congr rfl (fun i _ => mul_comm _ _)
    rw [form n, map_add, map_smul, map_sum, smul_eq_mul, add_div,
      mul_div_mul_left _ _ (pow_pos pos n).ne']
    simp only [map_smul, smul_eq_mul]
    rw [hs]
  apply ge_of_tendsto lim
  rw [eventually_atTop]
  refine ⟨0, fun n _ => ?_⟩
  obtain ⟨w, hw⟩ := orb n
  exact div_nonneg (hw ▸ all w) (mul_nonneg (pow_pos pos n).le (by positivity))

theorem word_certified (g : V) (w : List A) : Certified T g (walk T g w) :=
  ⟨fun _ => walk T g w, 1, 0, fun _ => walk T g w, fun _ => 0, one_pos, rfl,
    fun _ => ⟨w, rfl⟩, fun n => by simp, fun φ => by simp⟩

theorem certified_step {g r : V} (a : A) (hr : Certified T g r) : Certified T g (T a r) := by
  obtain ⟨f, ρ, k, s, e, pos, top, orb, form, small⟩ := hr
  refine ⟨fun n => T a (f n), ρ, k, fun i => T a (s i), fun n => T a (e n), pos,
    congrArg (T a) top, fun n => ?_, fun n => ?_, fun φ => small (φ.comp (T a))⟩
  · obtain ⟨w, hw⟩ := orb n
    exact ⟨w ++ [a], by rw [walk_append, hw]; rfl⟩
  · show T a (f n) = ρ^n • ∑ i ∈ range (k+1), ((n:ℝ)^i) • T a (s i) + T a (e n)
    rw [form n, map_add, map_smul, map_sum]
    simp only [map_smul]

/-- Rational-spectrum certificate. The base row `walk g w0` splits into one dominant chain `d`
    with rate `ρ` and finitely many chains `s j` with rates `|μ j| < ρ`, each checked by
    finitely many identities for the power word `v`. The top dominant vector is admitted. -/
theorem chain_certified (g : V) (w0 v : List A) {ρ : ℝ} (pos : 0 < ρ) (k : ℕ) (d : ℕ → V)
    (m : ℕ) (μ : ℕ → ℝ) (K : ℕ → ℕ) (s : ℕ → ℕ → V)
    (base : walk T g w0 = d 0 + ∑ j ∈ range m, s j 0)
    (top : ∀ l ∈ range (k+1),
      word T v (d l) = ρ • ∑ i ∈ range (k+1), ((i.choose l : ℕ) : ℝ) • d i)
    (rest : ∀ j ∈ range m, ∀ l ∈ range (K j + 1),
      word T v (s j l) = μ j • ∑ i ∈ range (K j + 1), ((i.choose l : ℕ) : ℝ) • s j i)
    (dom : ∀ j ∈ range m, |μ j| < ρ) :
    Certified T g (d k) := by
  refine ⟨fun n => walk T g (w0 ++ List.flatten (List.replicate n v)), ρ, k, d,
    fun n => ∑ j ∈ range m, (μ j)^n • ∑ i ∈ range (K j + 1), ((n:ℝ)^i) • s j i,
    pos, rfl, fun n => ⟨_, rfl⟩, fun n => ?_, remainder_small pos μ K s dom⟩
  show walk T g (w0 ++ List.flatten (List.replicate n v)) = ρ^n • ∑ i ∈ range (k+1), ((n:ℝ)^i) • d i
    + ∑ j ∈ range m, (μ j)^n • ∑ i ∈ range (K j + 1), ((n:ℝ)^i) • s j i
  rw [walk_append, walk_power, base, map_add, map_sum, closed_form _ ρ k d top n]
  congr 1
  apply sum_congr rfl
  intro j hj
  exact closed_form _ (μ j) (K j) (s j) (rest j hj) n

/-- Exact finite test. If `g` and the images of finitely many admitted rows stay in their
    nonnegative cone, the infinite test over all words is equivalent to the finite test. -/
theorem exact_criterion {m : ℕ} (g : V) (R : Fin m → V)
    (start : ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j) ∧ g = ∑ j, c j • R j)
    (closed : ∀ a j, ∃ c : Fin m → ℝ, (∀ l, 0 ≤ c l) ∧ T a (R j) = ∑ l, c l • R l)
    (cert : ∀ j, Certified T g (R j)) (φ : V →ₗ[ℝ] ℝ) :
    (∀ w, 0 ≤ φ (walk T g w)) ↔ ∀ j, 0 ≤ φ (R j) := by
  constructor
  · intro all j
    exact certified_nonneg T φ all (cert j)
  · intro hR w
    choose C hC hE using closed
    have cone : ∀ (w : List A) (r : V),
        (∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j) ∧ r = ∑ j, c j • R j) →
        ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j) ∧ walk T r w = ∑ j, c j • R j := by
      intro w
      induction w with
      | nil => intro r h; exact h
      | cons a w ih =>
        rintro r ⟨c, hc, rfl⟩
        apply ih (T a (∑ j, c j • R j))
        refine ⟨fun l => ∑ j, c j * C a j l,
          fun l => sum_nonneg (fun j _ => mul_nonneg (hc j) (hC a j l)), ?_⟩
        rw [map_sum]
        simp_rw [map_smul, hE, smul_sum, smul_smul]
        rw [sum_comm]
        simp_rw [← sum_smul]
    obtain ⟨c, hc, e⟩ := cone w g start
    rw [e, map_sum]
    exact sum_nonneg (fun j _ => by rw [map_smul, smul_eq_mul]; exact mul_nonneg (hc j) (hR j))

end Orbit
end LimitRows
end

namespace UV
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

section
abbrev Row (n : ℕ) := Fin n → ℚ
abbrev Mat (n : ℕ) := Fin n → Row n
abbrev X (n : ℕ) := Fin n → ℝ

variable {n m : ℕ}
def dot (a b : Row n) : ℚ := ∑ i, a i * b i
noncomputable def emb (a : Row n) : X n := fun i => a i
noncomputable def ev (a : Row n) (x : X n) : ℝ := ∑ i, (a i:ℝ)*x i
def act (A : Mat n) (b : Row n) : Row n := fun i => dot (A i) b
noncomputable def step (A : Mat n) (x : X n) : X n := fun i => ev (A i) x
def extR (a : Row n) (A : Mat n) : Row n := fun j => ∑ i, a i * A i j
def pull (A : Fin m → Mat n) (a : Row n) (w : List (Fin m)) :=
  w.foldr (fun j b => extR b (A j)) a

@[simp] theorem ev_emb (a b : Row n) : ev a (emb b) = (dot a b : ℝ) := by
  simp [ev,emb,dot]

theorem step_emb (A : Mat n) (a : Row n) : step A (emb a) = emb (act A a) := by
  funext i; exact ev_emb _ _

@[simp] theorem ev_zero (x : X n) : ev 0 x = 0 := by simp [ev]
theorem ev_add (a b : Row n) (x : X n) : ev (a+b) x = ev a x + ev b x := by
  simp [ev,add_mul,sum_add_distrib]

theorem ev_sub (a b : Row n) (x : X n) : ev (a-b) x = ev a x - ev b x := by
  simp [ev,sub_mul,sum_sub_distrib]

theorem ev_sc (q : ℚ) (a : Row n) (x : X n) : ev (q • a) x = (q:ℝ) * ev a x := by
  simp [ev,mul_sum,mul_assoc]

theorem ev_ext (a : Row n) (A : Mat n) (x : X n) :
    ev (extR a A) x = ev a (step A x) := by
  simp only [extR,ev,Rat.cast_sum,Rat.cast_mul,sum_mul,step,mul_sum,mul_assoc]
  rw [sum_comm]

theorem ev_pull (A : Fin m → Mat n) (a : Row n) (w : List (Fin m)) (x : X n) :
    ev (pull A a w) x = ev a (Paths.walk (step ∘ A) x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    change ev (extR (pull A a w) (A j)) x = _
    rw [ev_ext,ih];rfl

def Safe (g : List (Row n)) (x : X n) := ∀ a ∈ g, 0 ≤ ev a x
def Good (A : Fin m → Mat n) (g : List (Row n)) (x : X n) :=
    Paths.Always (step ∘ A) (Safe g) x

variable (A : Fin m → Mat n) (g : List (Row n))
def Needed (r : Row n) := ∀ x, Good A g x → 0 ≤ ev r x
abbrev Proven := {r : Row n // Needed A g r}
theorem from_word {a : Row n} (ha : a ∈ g) (w : List (Fin m)) :
    Needed A g (pull A a w) := by
  intro x hx
  rw [ev_pull];exact hx w a ha
theorem from_step {a : Row n} (ha : Needed A g a) (j : Fin m) :
    Needed A g (extR a (A j)) := by
  intro x hx
  rw [ev_ext]
  exact ha _ (Paths.always_step hx j)

end

section
variable {m n : ℕ}
def fitsAll (v : List (Row n)) (x : Row n) : Bool := v.all fun r => decide (0 ≤ dot r x)
theorem fitsAll_ok (v : List (Row n)) (x : Row n) :
    fitsAll v x = true ↔ Safe v (emb x) := by
  simp [fitsAll,Safe]

def combo : List (Row n) → List ℚ → Row n
  | r::rs,a::as => a • r + combo rs as
  | _,_ => 0
def covers (R : List (Row n)) (a : List ℚ) (r : Row n) : Prop :=
  r = combo R a ∧ ∀ v ∈ a, 0 ≤ v
instance (R : List (Row n)) (a : List ℚ) (r : Row n) : Decidable (covers R a r) := by
  unfold covers;infer_instance

theorem satisfies {R : List (Row n)} {a : List ℚ} {r : Row n} (h : covers R a r)
    {x : X n} (hx : Safe R x) : 0 ≤ ev r x := by
  obtain ⟨rfl,ha⟩ := h
  induction R generalizing a with
  | nil => simp [combo]
  | cons v R ih =>
    cases a with
    | nil => simp [combo]
    | cons t a =>
      rw [combo,ev_add,ev_sc]
      simp only [List.forall_mem_cons] at ha
      exact add_nonneg (mul_nonneg (by exact_mod_cast ha.1) (hx _ (by simp)))
        (ih (fun u h => hx u (by simp [h])) ha.2)

def closed (A : Fin m → Mat n) (g R : List (Row n)) (out : Row n → List ℚ)
    (arcs : Row n → Fin m → List ℚ) :=
  (∀ a ∈ g, covers R (out a) a) ∧ (∀ r ∈ R, ∀ j, covers R (arcs r j) (extR r (A j)))

theorem closed_ok {A : Fin m → Mat n} {g R : List (Row n)} {out arcs}
    (h : closed A g R out arcs) (x : X n) (hx : Safe R x) : Good A g x := by
  refine Paths.induction_bound (inv:=Safe R) (step:=step ∘ A) (safe:=Safe g) ?_ ?_ hx
  · exact fun _ hR a ha => satisfies (h.1 a ha) hR
  · intro j y hY r hr
    change 0 ≤ ev r (step (A j) y)
    rw [← ev_ext];exact satisfies (h.2 r hr j) hY

instance (A : Fin m → Mat n) (g R : List (Row n)) (out : Row n → List ℚ)
    (arcs : Row n → Fin m → List ℚ) : Decidable (closed A g R out arcs) := by
  unfold closed covers
  infer_instance

def tab {α β : Type} [BEq α] [Inhabited β] (g : List α) (z : List β) (a : α) : β :=
  z[g.idxOf a]?.getD default

def witnesses (g : List (Row n)) (a : List (List ℚ)) := tab g a

end

section
/- The file format. Integer tokens and quoted rationals stay exact.
   Fractional and exponent JSON numbers are metadata only. -/
inductive J where
  | null | flag (b : Bool) | int (a : ℤ) | decimal | str (s : String)
  | arr (l : List J) | obj (l : List (String × J))

abbrev Chars := List Char
def trimWS (s : Chars) := s.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
def hexVal (c : Char) : Option ℕ := do
  if c.isDigit then return c.toNat - 48
  if 'a' ≤ c && c ≤ 'f' then return c.toNat - 87
  if 'A' ≤ c && c ≤ 'F' then return c.toNat - 55
  none

def quoted : Chars → Chars → Option (String × Chars)
  | [], _ => none
  | '"'::xs, acc => some (String.ofList acc.reverse, xs)
  | '\\'::'u'::a::b::c::d::xs, acc => do
    let v := ((← hexVal a) * 16 + (← hexVal b))*256 + (← hexVal c)*16 + (← hexVal d)
    guard (v < 55296 || 57343 < v)
    quoted xs (Char.ofNat v :: acc)
  | '\\'::c::xs, acc => do
    let v ← match c with
      | '"' | '\\' | '/' => some c
      | 'b' => some (Char.ofNat 8)
      | 'f' => some (Char.ofNat 12)
      | 't' => some '\t'
      | 'r' => some '\r'
      | 'n' => some '\n'
      | _ => none
    quoted xs (v::acc)
  | c::xs, acc => do
    guard (c != '\\' && 32 ≤ c.toNat)
    quoted xs (c::acc)

def number (cs : Chars) : Option (J × Chars) := do
  let neg := cs.head? == some '-'
  let tail := if neg then cs.tail else cs
  let ds := tail.takeWhile Char.isDigit
  guard (0 < ds.length && ds.length ≤ 320)
  guard (ds.length == 1 || ds.head? != some '0')
  let k ← (String.ofList ds).toNat?
  let mut rest := tail.drop ds.length
  let mut integral := true
  if rest.head? == some '.' then
    integral := false
    guard (rest.tail.head?.any Char.isDigit)
    rest := rest.tail.dropWhile Char.isDigit
  if rest.head? == some 'e' || rest.head? == some 'E' then
    integral := false
    rest := rest.tail
    if rest.head? == some '+' || rest.head? == some '-' then rest := rest.tail
    guard (rest.head?.any Char.isDigit)
    rest := rest.dropWhile Char.isDigit
  return (if integral then J.int (if neg then -(k:ℤ) else k) else J.decimal, rest)

abbrev ParseV := Chars → Option (J × Chars)
def arrayTail (parse : ParseV) : ℕ → List J → ParseV
  | 0, _, _ => none
  | n+1, acc, cs => do
    let (v,xs) ← parse cs
    match trimWS xs with
    | ']'::t => return (.arr (v::acc).reverse,t)
    | ','::t => arrayTail parse n (v::acc) t
    | _ => none

def objectTail (parse : ParseV) : ℕ → List (String × J) → ParseV
  | 0, _, _ => none
  | n+1, acc, cs => do
    let '"'::tail := trimWS cs | none
    let (k,xs) ← quoted tail []
    guard (!acc.any (fun a => a.1 == k))
    let ':'::ys := trimWS xs | none
    let (v,zs) ← parse ys
    match trimWS zs with
    | '}'::t => return (.obj ((k,v)::acc).reverse,t)
    | ','::t => objectTail parse n ((k,v)::acc) t
    | _ => none

def parseV : ℕ → ParseV
  | 0, _ => none
  | n+1, cs =>
    match trimWS cs with
    | 'n'::'u'::'l'::'l'::t => some (.null,t)
    | 't'::'r'::'u'::'e'::t => some (.flag true,t)
    | 'f'::'a'::'l'::'s'::'e'::t => some (.flag false,t)
    | '"'::t => (quoted t []).map (fun p => (.str p.1,p.2))
    | '['::t => match trimWS t with
      | ']'::ys => some (.arr [],ys)
      | ys => arrayTail (parseV n) 2048 [] ys
    | '{'::t => match trimWS t with
      | '}'::ys => some (.obj [],ys)
      | ys => objectTail (parseV n) 512 [] ys
    | ys => number ys

def parseDoc (s : String) : Option J := do
  guard (s.utf8ByteSize ≤ 2000000)
  let (v,r) ← parseV 64 s.toList
  guard (trimWS r).isEmpty
  return v

def field (o : J) (key : String) : Option J := do
  let .obj a := o | none
  (a.find? fun e => e.1 == key).map Prod.snd
def has (o : J) (key : String) := (field o key).isSome
def keys (o : J) (allowed : List String) : Bool :=
  match o with
  | .obj a => a.all fun e => allowed.contains e.1
  | _ => false
def certKeys (o : J) (allowed : List String) :=
  keys o (["kind","elapsed_ms","stage","external_hint"] ++ allowed)
def items : J → Option (List J)
  | .arr a => some a
  | _ => none
def string : J → Option String
  | .str s => some s
  | _ => none
def nat : J → Option ℕ
  | .int i => if i < 0 then none else some i.toNat
  | _ => none
def idx (n : ℕ) (v : J) : Option (Fin n) := do
  let i ← nat v
  if h : i < n then some ⟨i,h⟩ else none

def ratio (s : String) : Option ℚ := do
  let (neg,cs) := match s.toList with
    | '-'::t => (true,t)
    | '+'::t => (false,t)
    | t => (false,t)
  let (a,b) ← match (String.ofList cs).splitOn "/" with
    | [a] => some (a,"1")
    | [a,b] => some (a,b)
    | _ => none
  guard (a.length ≤ 320 && b.length ≤ 320)
  let m ← a.toNat?
  let n ← b.toNat?
  guard (0 < n && m < 2^1024 && n < 2^1024)
  return (if neg then -(m:ℚ) else m) / n
def num : J → Option ℚ
  | .int a => if a.natAbs < 2^1024 then some (a:ℚ) else none
  | .str s => ratio s
  | _ => none

def fixed {α β : Type} (n : ℕ) (f : α → Option β) (l : List α) : Option (Fin n → β) := do
  let r ← l.mapM f
  if h : r.length = n then return fun i => r.get (i.cast h.symm)
  else none
def vec (n : ℕ) (v : J) : Option (Row n) := do fixed n num (← items v)
def mat (n : ℕ) (v : J) : Option (Mat n) := do fixed n (vec n) (← items v)
def word (m : ℕ) (v : J) : Option (List (Fin m)) := do
  let w ← items v
  guard (w.length ≤ 1024)
  w.mapM (idx m)

end

section
variable {n m : ℕ}
abbrev Steps (n m : ℕ) := Fin m → Mat n
def words (m : ℕ) : ℕ → List (List (Fin m))
  | 0 => [[]]
  | k+1 => [] :: (List.finRange m).flatMap fun i => (words m k).map (i :: ·)
theorem words_mem (w : List (Fin m)) (d : ℕ) : w ∈ words m d ↔ w.length ≤ d := by
  induction d generalizing w with
  | zero => simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons i t => simp [words,ih]

def throughF (A : Steps n m) (g : List (Row n)) (d : ℕ) (x : Row n) : Bool :=
  (words m d).all (fun w => (g.all (fun a => decide (0 ≤ dot (pull A a w) x))))
theorem throughF_ok (A : Steps n m) (g : List (Row n)) (d : ℕ) (x : Row n) :
    throughF A g d x = true ↔ Paths.Through (step ∘ A) (Safe g) d (emb x) := by
  simp only [throughF,List.all_eq_true,words_mem,decide_eq_true_eq,Paths.Through,Safe]
  exact forall_congr' fun w => forall_congr' fun _ => forall_congr' fun a =>
    forall_congr' fun _ => by rw [← ev_pull,ev_emb,Rat.cast_nonneg]

def admissible (slice : Bool) (x : X n) : Prop :=
  slice = true → ∀ i : Fin n, i.val + 1 = n → x i = 1

def Sharp (A : Steps n m) (g : List (Row n)) (slice : Bool) (d : ℕ) :=
  ∃ x, admissible slice x ∧ Paths.Through (step ∘ A) (Safe g) (d-1) x ∧ ¬ Good A g x

def Relevant (A : Steps n m) (g : List (Row n)) (d : Option ℕ) (x : X n) : Prop :=
  match d with
  | none => Good A g x
  | some k => Paths.Through (step ∘ A) (Safe g) k x

structure Criterion (A : Steps n m) (g : List (Row n)) (slice : Bool) where
  rows : List (Row n)
  depth : Option ℕ
  sharp : Bool
  exactTest : ∀ x, Good A g x ↔ Safe rows x
  complete : ∀ x, Relevant A g depth x → Good A g x
  minimal : sharp = true → ∃ d, depth = some d ∧ 0 < d ∧ Sharp A g slice d

variable {A : Steps n m} {g : List (Row n)} {sl : Bool}
theorem Criterion.depth_iff (c : Criterion A g sl) {d : ℕ} (hd : c.depth = some d) (x : X n) :
    Good A g x ↔ Paths.Through (step ∘ A) (Safe g) d x :=
  ⟨fun h w _ => h w, fun h => c.complete x (by simpa [hd,Relevant] using h)⟩

theorem Criterion.minimal_depth (c : Criterion A g sl) (hs : c.sharp = true)
    {d k : ℕ} (hd : c.depth = some d)
    (hc : ∀ x, admissible sl x → Paths.Through (step ∘ A) (Safe g) k x → Good A g x) : d ≤ k := by
  obtain ⟨b,hb,_,x,hx,hy,hz⟩ := c.minimal hs
  have := Option.some.inj (hb.symm.trans hd)
  by_contra h
  exact hz (hc x hx fun w hw => hy w (by omega))

def Necessary (A : Steps n m) (g : List (Row n)) (d : Option ℕ) (r : Row n) :=
  ∀ x, Relevant A g d x → 0 ≤ ev r x

def rowFromWord (A : Steps n m) (g : List (Row n)) (d : Option ℕ) (s : J) :
    Option {r : Row n // Necessary A g d r} := do
  guard (keys s ["word","output_index"])
  let i ← idx g.length ((field s "output_index").getD (.int 0))
  let w ← word m (← field s "word")
  if h : ∀ b ∈ d, w.length ≤ b then
    return ⟨pull A (g.get i) w, by
      intro x hx
      rw [ev_pull]
      cases d with
      | none => exact hx w _ (List.get_mem _ _)
      | some b => exact hx w (h _ rfl) _ (List.get_mem _ _)⟩
  else none

end

section
variable {n m : ℕ}
def ratVec (n : ℕ) (v : J) : Option (List ℚ) := do
  let l ← items v
  guard (l.length == n)
  l.mapM num

def sized {α : Type} (i : ℕ) (f : J → Option α) (v : J) : Option (List α) := do
  let l ← items v
  guard (l.length == i)
  l.mapM f

def checkSharp (A : Steps n m) (g : List (Row n)) (sl : Bool) (d : ℕ) (s : J) :
    Option {v : Bool // v = true → 0 < d ∧ Sharp A g sl d} := do
  if let .null := s then return ⟨false,by simp⟩
  guard (keys s ["depth_insufficient","witness_state","failing_word","output_index","value"])
  let prev ← nat (← field s "depth_insufficient")
  let x ← vec n (← field s "witness_state")
  let w ← word m (← field s "failing_word")
  let i ← idx g.length ((field s "output_index").getD (.int 0))
  let v ← num (← field s "value")
  guard (prev+1 == d && w.length == d && v == dot (pull A (g.get i) w) x)
  guard (d ≤ 20 && (m+1)^d ≤ 250000)
  if h : 0 < d ∧ (sl = true → ∀ j : Fin n, j.val+1 = n → x j = 1) ∧
      throughF A g (d-1) x = true ∧ dot (pull A (g.get i) w) x < 0 then
    return ⟨true,fun _ => ⟨h.1,emb x,by
      intro he j hj
      simp [emb,h.2.1 he j hj], (throughF_ok ..).mp h.2.2.1,by
      intro hall
      have he := hall w _ (List.get_mem _ i)
      rw [← ev_pull,ev_emb,Rat.cast_nonneg] at he
      exact (not_lt_of_ge he) h.2.2.2⟩⟩
  else none

def certifyClosure (A : Steps n m) (g : List (Row n)) (sl : Bool) (d : Option ℕ)
    (rows : List {r : Row n // Necessary A g d r})
    (s : J) (out : List (List ℚ)) : Option (Criterion A g sl) := do
  let R := rows.map Subtype.val
  guard (0 < R.length && R.length ≤ 512 && R.length*m*(max n R.length) ≤ 250000)
  let arcs ← sized R.length (fun v => do fixed m (ratVec R.length) (← items v))
    (← field s "coefficients")
  let z ← (show Option {v : Bool // v = true → ∃ k, d = some k ∧ 0 < k ∧ Sharp A g sl k} from
    match d with
    | none => some ⟨false,by simp⟩
    | some k => (checkSharp A g sl k ((field s "sharpness").getD .null)).map
        (fun b => ⟨b.val,fun t => ⟨k,rfl,b.property t⟩⟩))
  if h : closed A g R (tab g out) (tab R arcs) then
    have nec : ∀ x, Relevant A g d x → Safe R x := by
      intro x hx r hr
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
      exact b.property x hx
    return ⟨R,d,z.val,fun x => ⟨fun hx => nec x (by
      cases d with
      | none => exact hx
      | some k => exact fun w _ => hx w),closed_ok h x⟩,
      fun x hx => closed_ok h x (nec x hx),z.property⟩
  else none

end

section
variable {n m : ℕ}
def ray (A : Steps n m) (g : List (Row n)) (li : List (Proven A g)) (s : J) :
    Option (Proven A g) := do
  let i ← idx li.length (← field s "source_row")
  let u := li.get i
  let w ← word m (← field s "word")
  let r ← vec n (← field s "row")
  guard (r ≠ 0)
  let kind ← string (← field s "type")
  if kind == "jordan" then
    guard (keys s ["type","word","source_row","row"])
    if h : pull A u.val w = u.val+r ∧ pull A r w = r then
      return ⟨r,fun _ hx => Paths.jordan_ray_necessary (u:=ev u.val) (r:=ev r) w
        u.property (fun x => by rw [← ev_pull,h.1,ev_add]) (fun x => by rw [← ev_pull,h.2]) hx⟩
    else none
  else
    guard (kind == "eigen" && keys s ["type","word","source_row","row","lambda","mu","residual"])
    let t ← num (← field s "lambda")
    let z ← num (← field s "mu")
    let a ← vec n (← field s "residual")
    if h : |z| < t ∧ u.val = r+a ∧ pull A r w = t • r ∧ pull A a w = z • a then
      return ⟨r,by
        intro x hx
        have ht : |(z:ℝ)| < (t:ℝ) := by exact_mod_cast h.1
        exact Paths.dominant_eigenray_necessary
          (lam:=(t:ℝ)) (mu:=|(z:ℝ)|) (u:=ev u.val) (r:=ev r) (e:=ev a) w
          ((abs_nonneg _).trans_lt ht) (abs_nonneg _) ht u.property
          (fun y => by rw [h.2.1,ev_add])
          (fun y => by rw [← ev_pull,h.2.2.1,ev_sc])
          (fun y => by rw [← ev_pull,h.2.2.2,ev_sc,abs_mul]) hx⟩
    else none

def entryRows (A : Steps n m) (g : List (Row n)) (d : Option ℕ) (s : J) :
    Option (List {r : Row n // Necessary A g d r}) := do
  let specs ← items (← field s "word_rows")
  guard (0 < specs.length && specs.length ≤ 512)
  let l ← specs.mapM (rowFromWord A g d)
  if let some k := d then
    let ws ← specs.mapM (fun z => do word m (← field z "word"))
    guard ((ws.map List.length).max? == some k)
  return l

def closeCase (A : Steps n m) (g : List (Row n)) (sl useRay : Bool) (c : J) :
    Option (Criterion A g sl) := do
  let ks := ["word_rows","rays","output_covers","coefficients"]
  guard (certKeys c (if useRay then ks else ks ++ ["depth","sharpness"]))
  let rays ← items ((field c "rays").getD (.arr []))
  if useRay then
    let init ← entryRows A g none c
    guard (0 < rays.length && init.length+rays.length ≤ 512)
    let rs ← rays.foldlM (fun l z => do return l ++ [← ray A g l z])
      (show List (Proven A g) from init)
    let out ← sized g.length (ratVec rs.length) (← field c "output_covers")
    certifyClosure A g sl none rs c out
  else
    guard rays.isEmpty
    let d ← nat (← field c "depth")
    let rs ← entryRows A g (some d) c
    let out ← sized g.length (ratVec rs.length) (← field c "output_covers")
    certifyClosure A g sl (some d) rs c out

end

section
theorem eventual_drop (u v : ℕ → ℝ) (h : ∀ j, u (j+1) = u j + v j)
    {b : ℝ} (hb : b < 0) {k : ℕ} (hv : ∀ j, k ≤ j → v j ≤ b) :
    ∃ l, ∀ j, l ≤ j → u j ≤ b := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((u k - b) / (-b))
  have he := (div_lt_iff₀ (by linarith : 0 < -b)).mp hd
  have bound (i : ℕ) : u (k+i) ≤ u k + (i:ℝ) * b := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc,h,Nat.cast_succ]
      linarith [hv (k+i) (by omega)]
  refine ⟨k+d, fun j hj => ?_⟩
  have hlt : (d:ℝ) ≤ ((j-k:ℕ):ℝ) := by exact_mod_cast (show d ≤ j-k by omega)
  have hm := mul_le_mul_of_nonpos_right hlt hb.le
  have hg := bound (j-k)
  rw [Nat.add_sub_of_le (show k ≤ j by omega)] at hg
  linarith

theorem difference_sign (u : ℕ → ℕ → ℝ) (d : ℕ)
    (hu : ∀ i < d, ∀ j, u i (j+1) = u i j + u (i+1) j)
    (ht : ∀ j, u d (j+1) = u d j) (h : ∀ j, 0 ≤ u 0 j) : 0 ≤ u d 0 := by
  by_contra! neg
  have top (j : ℕ) : u d j = u d 0 := by induction j with
    | zero => rfl
    | succ j ih => exact (ht j).trans ih
  have descent (a : ℕ) (ha : a ≤ d) : ∃ l, ∀ j, l ≤ j → u (d-a) j ≤ u d 0 := by
    induction a with
    | zero => exact ⟨0,fun j _ => (top j).le⟩
    | succ a ih =>
      obtain ⟨l,hl⟩ := ih (by omega)
      have he := hu (d-(a+1)) (by omega)
      rw [show d-(a+1)+1=d-a by omega] at he
      exact eventual_drop _ _ he neg hl
  obtain ⟨l,hl⟩ := descent d le_rfl
  rw [Nat.sub_self] at hl
  exact (not_le_of_gt neg) ((h l).trans (hl l le_rfl))

variable {n m : ℕ}
def jordan (A : Steps n m) (g : List (Row n)) (c : J) : Option (Proven A g) := do
  guard (certKeys c ["output_index","base_word","word","order","diff_chain","value"])
  let oi ← idx g.length ((field c "output_index").getD (.int 0))
  let k ← nat (← field c "order")
  guard (0 < k && k ≤ min n 16)
  let w ← word m (← field c "word")
  let b ← word m ((field c "base_word").getD (.arr []))
  let l ← sized (k+1) (vec n) (← field c "diff_chain")
  let r := fun j : ℕ => l[j]?.getD 0
  if h : r 0 = pull A (g.get oi) b ∧ pull A (r k) w = r k ∧
      ∀ i ∈ range k, pull A (r i) w = r i + r (i+1) then
    return ⟨r k,by
      intro x hx
      let y := fun j => (fun z => Paths.walk (step ∘ A) z w)^[j] x
      have he (j) : y (j+1) = Paths.walk (step ∘ A) (y j) w :=
        Function.iterate_succ_apply' _ j x
      have hy (j) : Good A g (y j) := by
        induction j with
        | zero => exact hx
        | succ j ih => rw [he];exact Paths.always_walk ih w
      refine difference_sign (fun i j => ev (r i) (y j)) k ?_ ?_ ?_
      · intro i hi j
        rw [he,← ev_pull,h.2.2 i (mem_range.mpr hi),ev_add]
      · intro j;rw [he,← ev_pull,h.2.1]
      · intro j;rw [h.1];exact from_word A g (List.get_mem ..) b _ (hy j)⟩
  else none
end

section
variable {n m : ℕ}
noncomputable def pre (A : Steps n m) (i : Fin m) : Module.End ℝ (X n → ℝ) where
  toFun f := f ∘ step (A i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def sample (x : X n) : (X n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem walk_pre (A : Steps n m) (f : X n → ℝ) (w : List (Fin m)) (x : X n) :
    LimitRows.walk (pre A) f w x = f (Paths.walk (step ∘ A) x w.reverse) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,Paths.walk_append]
    exact ih (pre A a f)

theorem pre_word (A : Steps n m) (r : Row n) (w : List (Fin m)) :
    LimitRows.word (pre A) w.reverse (ev r) = ev (pull A r w) := by
  rw [← LimitRows.walk_word]
  funext x
  rw [walk_pre,List.reverse_reverse,ev_pull]

theorem ev_sum (p : ℕ) (d : ℕ → Row n) :
    ev (∑ j ∈ range p, d j) = ∑ j ∈ range p, ev (d j) := by
  induction p with
  | zero => funext x; simp
  | succ p ih =>
    rw [sum_range_succ,sum_range_succ,← ih]
    funext x;exact ev_add _ _ _

theorem ev_smul (q : ℚ) (a : Row n) : ev (q • a) = (q:ℝ) • ev a := by
  funext;exact ev_sc .. 

def Chain (A : Steps n m) (w : List (Fin m)) (q : ℚ) (k : ℕ) (d : ℕ → Row n) :=
  ∀ l ∈ range (k+1), pull A (d l) w = q • ∑ i ∈ range (k+1), (i.choose l : ℚ) • d i

instance (A : Steps n m) (w : List (Fin m)) (q : ℚ) (k : ℕ) (d : ℕ → Row n) :
    Decidable (Chain A w q k d) := by unfold Chain;infer_instance

theorem Chain.valid {A : Steps n m} {w : List (Fin m)} {q : ℚ} {k : ℕ} {d : ℕ → Row n}
    (h : Chain A w q k d) (l : ℕ) (hl : l ∈ range (k+1)) :
    LimitRows.word (pre A) w.reverse (ev (d l)) =
      (q:ℝ) • ∑ i ∈ range (k+1), (i.choose l : ℝ) • ev (d i) := by
  rw [pre_word,h l hl,ev_smul,ev_sum]
  simp only [ev_smul,Rat.cast_natCast]

theorem limit_necessary {A : Steps n m} {g : List (Row n)} {a : Row n} (ha : a ∈ g)
    (b w : List (Fin m)) (t : ℚ) (ht : 0 < t) (k : ℕ) (D : ℕ → Row n)
    (l : ℕ) (u : ℕ → ℚ) (e : ℕ → ℕ) (E : ℕ → ℕ → Row n)
    (base : pull A a b = D 0 + ∑ j ∈ range l, E j 0)
    (top : Chain A w t k D) (rest : ∀ j ∈ range l, Chain A w (u j) (e j) (E j))
    (dom : ∀ j ∈ range l, |u j| < t) : Needed A g (D k) := by
  have hc : LimitRows.Certified (pre A) (ev a) (ev (D k)) := by
    refine LimitRows.chain_certified (pre A) (ev a) b.reverse w.reverse
      (ρ:=(t:ℝ)) (by exact_mod_cast ht) k (fun i => ev (D i)) l (fun j => (u j:ℝ)) e
      (fun j i => ev (E j i)) ?_ top.valid (fun j hj => (rest j hj).valid) ?_
    · rw [LimitRows.walk_word,pre_word,base,← ev_sum]
      funext x;exact ev_add _ _ _
    · intro j hj;exact_mod_cast dom j hj
  intro x hx
  apply LimitRows.certified_nonneg (pre A) (sample x) _ hc
  intro v
  change 0 ≤ LimitRows.walk (pre A) (ev a) v x
  rw [walk_pre]
  exact hx v.reverse a ha

end

section
variable {n m : ℕ}
def readChain (n : ℕ) (s : J) : Option (List (Row n)) := do
  let l ← items s
  guard (0 < l.length && l.length ≤ 512)
  l.mapM (vec n)
def readTail (n : ℕ) (s : J) : Option (ℚ × List (Row n)) := do
  guard (keys s ["mu","chain"])
  return (← num (← field s "mu"), ← readChain n (← field s "chain"))
def seqAt (l : List (Row n)) (i : ℕ) := l[i]?.getD 0
def limitRow (A : Steps n m) (a : Row n) (s : J) : Option (Proven A [a]) := do
  guard (keys s ["base","power","rho","top","rest"])
  let b ← word m (← field s "base")
  let w ← word m (← field s "power")
  guard (!w.isEmpty)
  let t ← num (← field s "rho")
  let top ← readChain n (← field s "top")
  let rs ← items (← field s "rest")
  guard (rs.length ≤ 512)
  let l ← rs.mapM (readTail n)
  guard ((top.length^2 + (l.map (fun z => z.2.length^2)).sum) * (n*n + w.length*n) ≤ 250000)
  let k := top.length-1
  let D := seqAt top
  let u := fun j : ℕ => (l[j]?.getD (0,[])).1
  let tails := fun j : ℕ => (l[j]?.getD (0,[])).2
  let e := fun j => (tails j).length - 1
  let E := fun j => seqAt (tails j)
  if h : 0 < t ∧ pull A a b = D 0 + ∑ j ∈ range l.length, E j 0 ∧
      Chain A w t k D ∧ (∀ j ∈ range l.length, Chain A w (u j) (e j) (E j)) ∧
      ∀ j ∈ range l.length, |u j| < t then
    return ⟨D k,limit_necessary (a:=a) (by simp) b w t h.1 k D l.length u e E
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  else none

def derive (A : Steps n m) (a : Row n) (l : List (Proven A [a])) (s : J) :
    Option (Proven A [a]) := do
  if keys s ["word"] then
    let w ← word m (← field s "word")
    return ⟨pull A a w,from_word A [a] (by simp) w⟩
  else if keys s ["limit"] then
    limitRow A a (← field s "limit")
  else
    guard (keys s ["image"])
    let [i,j] ← items (← field s "image") | none
    let r := l.get (← idx l.length i)
    let k ← idx m j
    return ⟨extR r.val (A k),from_step A [a] r.property k⟩
def limitCase (A : Steps n m) (a : Row n) (c : J) :
    Option (Criterion A [a] false) := do
  guard (certKeys c ["rows","coefficients"])
  let s :: tail ← items (← field c "rows") | none
  guard (tail.length < 512 && keys s ["word"])
  guard (← items (← field s "word")).isEmpty
  let seed : Proven A [a] := ⟨a,from_word A [a] (a:=a) (by simp) []⟩
  let l ← tail.foldlM (fun li z => do return li ++ [← derive A a li z]) [seed]
  certifyClosure A [a] false none l c [1 :: List.replicate tail.length 0]

def limitCounter (A : Steps n m) (a : Row n) (c : J) :
    Option (Proven A [a]) := do
  guard (certKeys c ["base","power","count","after"])
  let b ← word m (← field c "base")
  let w ← word m (← field c "power")
  let k ← nat (← field c "count")
  let z ← word m (← field c "after")
  guard ((k == 0 || !w.isEmpty) && k*w.length + b.length + z.length ≤ 8192)
  let h := z.reverse ++ (List.replicate k w).flatten ++ b
  return ⟨pull A a h,from_word A _ (by simp) h⟩
end
end UV

/-! ## Program layer (this part was `VerifiedProgram.lean` in the Zenodo snapshot) -/

namespace UV
open Finset
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

section
variable {n m : ℕ}
def counter (A : Steps n m) (g : List (Row n)) (k : String) (c : J) : Option (Proven A g) := do
  if k == "witness" then
    guard (certKeys c ["word","output_index","value"])
    let i ← idx g.length ((field c "output_index").getD (.int 0))
    let w ← word m (← field c "word")
    return ⟨pull A (g.get i) w,from_word A _ (List.get_mem _ _) w⟩
  else if k == "ray_refutation" then
    guard (certKeys c ["word_rows","ray","value"])
    ray A g (← entryRows A g none c) (← field c "ray")
  else
    guard (k == "poly_jordan_refutation")
    jordan A g c

theorem refutes {A : Steps n m} {g : List (Row n)} {x : Row n}
    (r : Proven A g) (h : dot r.val x < 0) : ¬ Good A g (emb x) := by
  intro hg
  have hp := r.property _ hg
  rw [ev_emb] at hp
  exact (not_lt_of_ge hp) (by exact_mod_cast h)

structure Hybrid (A : Steps n m) (g : Row n) where
  j : Fin m
  r : Row n
  u : Row n
  v : Row n
  t : ℚ
  s : ℚ
  p : ℚ
  c : ℚ
  spectral : 0 < t ∧ s*s < 4*p ∧ p < t*t ∧ c*(4*p-s*s) = 4
  split : g = r+u
  dynamics : ∀ i, extR r (A i) = t • r ∧ extR u (A i) = v ∧ extR v (A i) = s • v - p • u

def hybrid (A : Steps n m) (g : Row n) (z : J) : Option (Hybrid A g) := do
  let j ← idx m (.int 0)
  guard (n == 3 && m == 1)
  let t ← num (← field z "lambda_")
  let p ← num (← field z "quad_p")
  let s ← num (← field z "quad_s")
  let c ← num (← field z "scale_c")
  let r ← vec n (← field z "r_vec")
  let u ← vec n (← field z "e0")
  let v ← vec n (← field z "e1")
  guard (r ≠ 0)
  if h : (0 < t ∧ s*s < 4*p ∧ p < t*t ∧ c*(4*p-s*s) = 4) ∧ g = r+u ∧
      ∀ i, extR r (A i) = t • r ∧ extR u (A i) = v ∧ extR v (A i) = s • v - p • u then
    return ⟨j,r,u,v,t,s,p,c,h.1,h.2.1,h.2.2⟩
  else none

variable {A : Steps n m} {g : Row n} (b : Hybrid A g)
noncomputable def Hybrid.energy (x : X n) : ℝ :=
  b.c * (ev b.v x ^ 2 - b.s * ev b.v x * ev b.u x + b.p * ev b.u x ^ 2)

def Hybrid.cone (x : X n) := 0 ≤ ev b.r x ∧ b.energy x ≤ ev b.r x ^ 2


end

section
variable {n m : ℕ} {A : Steps n m} {g : Row n} (b : Hybrid A g)
theorem Hybrid.gap : (0:ℝ) < b.t ∧ (0:ℝ) ≤ b.p ∧ (b.p:ℝ) < (b.t:ℝ)^2 := by
  obtain ⟨ht,hs,hp,_⟩ := b.spectral
  have h : 0 ≤ b.p := by nlinarith only [hs, sq_nonneg b.s]
  rw [sq]
  exact_mod_cast And.intro ht (And.intro h hp)

theorem Hybrid.energy_lo (x : X n) : ev b.u x ^ 2 ≤ b.energy x := by
  have h : (0:ℝ) < 4*b.p-b.s*b.s := sub_pos.mpr (by exact_mod_cast b.spectral.2.1)
  have hc : (b.c:ℝ)*(4*b.p-b.s*b.s) = 4 := by exact_mod_cast b.spectral.2.2.2
  apply le_of_mul_le_mul_right _ h
  unfold Hybrid.energy
  rw [mul_right_comm (b.c:ℝ), hc]
  nlinarith only [sq_nonneg (2 * ev b.v x - b.s * ev b.u x)]

theorem Hybrid.evolve (i : Fin m) (x : X n) :
    ev b.r (step (A i) x) = b.t * ev b.r x ∧
    b.energy (step (A i) x) = b.p * b.energy x := by
  obtain ⟨h,h',h''⟩ := b.dynamics i
  refine ⟨by rw [← ev_ext,h,ev_sc],?_⟩
  unfold Hybrid.energy
  rw [← ev_ext,← ev_ext,h'',h',ev_sub,ev_sc,ev_sc]
  ring


end

section
variable {n m : ℕ} {A : Steps n m} {g : Row n} (b : Hybrid A g)
theorem Hybrid.decomp (x : X n) : ev g x = ev b.r x + ev b.u x :=
  (congrArg (fun r => ev r x) b.split).trans (ev_add b.r b.u x)

set_option maxHeartbeats 100000 in
theorem Hybrid.required : Needed A [g] b.r := by
  intro x hx
  refine Paths.hybrid_complex_eigenray_necessary (step:=step ∘ A) (safe:=Safe [g])
    (u:=ev g) (r:=ev b.r) (e:=ev b.u) (E:=b.energy) (lam:=(b.t:ℝ)) (mu2:=(b.p:ℝ))
    [b.j] b.gap.1 b.gap.2.1 b.gap.2.2 ?_ b.decomp ?_ b.energy_lo ?_ ?_ hx
  · exact fun _ h => h [] g (List.mem_singleton_self g)
  · exact fun y => (sq_nonneg _).trans (b.energy_lo y)
  · intro y
    change ev b.r (step (A b.j) y) = (b.t:ℝ) * ev b.r y
    exact (b.evolve b.j y).1
  · intro y
    change b.energy (step (A b.j) y) ≤ (b.p:ℝ) * b.energy y
    exact (b.evolve b.j y).2.le
end

section
variable {n m : ℕ} {A : Steps n m} {g : Row n} (b : Hybrid A g)
theorem cone_out (r u : ℝ) (h : 0 ≤ r) (k : u^2 ≤ r^2) : 0 ≤ r+u := by
  have h' : -u ≤ r := le_of_sq_le_sq (by rw [neg_sq];exact k) h
  linarith only [h']
theorem Hybrid.suffices_at (x : X n) (h : b.cone x) : Good A [g] x := by
  refine Paths.induction_bound (step:=step ∘ A) (safe:=Safe [g]) (inv:=b.cone) ?_ ?_ h
  · intro y hy a ha
    have he : a = g := List.mem_singleton.mp ha
    rw [he,b.decomp y]
    exact cone_out _ _ hy.1 ((b.energy_lo y).trans hy.2)
  · intro i y hy
    change b.cone (step (A i) y)
    unfold Hybrid.cone
    rw [(b.evolve i y).1,(b.evolve i y).2,mul_pow]
    exact ⟨mul_nonneg b.gap.1.le hy.1,(mul_le_mul_of_nonneg_left hy.2 b.gap.2.1).trans
      (mul_le_mul_of_nonneg_right b.gap.2.2.le (sq_nonneg _))⟩
end

section
variable {n m : ℕ} {A : Steps n m} {g : Row n} (b : Hybrid A g)
def Hybrid.enters (y : Row n) :=
  0 ≤ dot b.r y ∧
    b.c * (dot b.v y ^ 2 - b.s * dot b.v y * dot b.u y + b.p * dot b.u y ^ 2) ≤ dot b.r y ^ 2
instance (y : Row n) : Decidable (b.enters y) := by unfold Hybrid.enters;infer_instance

def Hybrid.run (b : Hybrid A g) : ℕ → Row n → Bool
  | 0,y => decide (b.enters y)
  | k+1,y => decide (0 ≤ dot g y) && b.run k (act (A b.j) y)

theorem Hybrid.run_ok (eq : ∀ i, i = b.j) (k : ℕ) (y : Row n)
    (hr : b.run k y = true) : Good A [g] (emb y) := by
  induction k generalizing y with
  | zero =>
    apply b.suffices_at
    simp only [Hybrid.run,decide_eq_true_eq,Hybrid.enters] at hr
    simp only [Hybrid.cone,Hybrid.energy,ev_emb]
    exact_mod_cast hr
  | succ k ih =>
    simp only [Hybrid.run,Bool.and_eq_true,decide_eq_true_eq] at hr
    intro w
    cases w with
    | nil =>
      intro r h
      obtain rfl := List.mem_singleton.mp h
      change 0 ≤ ev _ (emb y)
      rw [ev_emb]
      exact_mod_cast hr.1
    | cons i w =>
      rw [eq i]
      change Safe [g] (Paths.walk (step ∘ A) (step (A b.j) (emb y)) w)
      rw [step_emb]
      exact ih _ hr.2 w
end

section
variable {n : ℕ}
def qe (P : Mat n) (y : Row n) := ∑ i, y i * dot (P i) y
noncomputable def form (P : Mat n) (x : X n) : ℝ := ∑ i, x i * ev (P i) x
theorem form_rat (P : Mat n) (y : Row n) : form P (emb y) = (qe P y:ℝ) := by
  simp only [form,qe,ev_emb,Rat.cast_sum,Rat.cast_mul];rfl
@[simp] theorem form_zero (x : X n) : form 0 x = 0 := by simp [form]
theorem form_add (P Q : Mat n) (x : X n) : form (P+Q) x = form P x + form Q x := by
  simp only [form,Pi.add_apply,ev_add,mul_add,sum_add_distrib]
theorem form_sub (P Q : Mat n) (x : X n) : form (P-Q) x = form P x - form Q x := by
  simp only [form,Pi.sub_apply,ev_sub,mul_sub,sum_sub_distrib]
theorem form_sc (a : ℚ) (P : Mat n) (x : X n) : form (a • P) x = a * form P x := by
  simp only [form,Pi.smul_apply,ev_sc,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)
def conjM (A P : Mat n) : Mat n := fun i => ∑ j, A j i • extR (P j) A
theorem ev_finsum {ι : Type} (S : Finset ι) (v : ι → Row n) (x : X n) :
    ev (∑ i ∈ S, v i) x = ∑ i ∈ S, ev (v i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h,sum_insert h,ev_add,ih]
theorem form_conj (A P : Mat n) (x : X n) :
    form (conjM A P) x = form P (step A x) := by
  unfold form conjM
  simp only [ev_finsum,ev_sc,ev_ext,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change _ = (∑ i, (A j i:ℝ) * x i) * ev (P j) (step A x)
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

abbrev Term (d : ℕ) := {w : ℚ // 0 ≤ w} × Row d × ℚ
def gram (l : List (Term n)) : Mat n := l.foldr
  (fun z G => (fun i => (z.1.val * z.2.1 i) • z.2.1) + G) 0
def lin (l : List (Term n)) : Row n := l.foldr
  (fun z g => (2 * z.1.val * z.2.2) • z.2.1 + g) 0
def cst (l : List (Term n)) : ℚ := l.foldr (fun z a => z.1.val * z.2.2^2 + a) 0
theorem rank_form (w : ℚ) (v : Row n) (x : X n) :
    form (fun i => (w*v i) • v) x = w * (ev v x)^2 := by
  rw [sq,← mul_assoc]
  change _ = (w:ℝ) * (∑ i, (v i:ℝ)*x i) * ev v x
  simp only [form,ev_sc,Rat.cast_mul,mul_sum,sum_mul]
  exact sum_congr rfl (fun i _ => by ring)
theorem gram_pos (l : List (Term n)) (x : X n) : 0 ≤ form (gram l) x := by
  induction l with
  | nil => change 0 ≤ form 0 x;simp
  | cons z l ih =>
    change 0 ≤ form ((fun i => (z.1.val*z.2.1 i) • z.2.1) + gram l) x
    rw [form_add,rank_form]
    exact add_nonneg (mul_nonneg (by exact_mod_cast z.1.property) (sq_nonneg _)) ih
theorem sq_pos (l : List (Term n)) (x : X n) :
    0 ≤ form (gram l) x + ev (lin l) x + cst l := by
  induction l with
  | nil => change 0 ≤ form 0 x + ev 0 x + ((0:ℚ):ℝ);simp
  | cons z l ih =>
    change 0 ≤ form ((fun i => (z.1.val*z.2.1 i) • z.2.1) + gram l) x +
      ev ((2*z.1.val*z.2.2) • z.2.1 + lin l) x + ((z.1.val*z.2.2^2 + cst l:ℚ):ℝ)
    rw [form_add,rank_form,ev_add,ev_sc]
    push_cast
    have h : (0:ℝ) ≤ z.1.val := by exact_mod_cast z.1.property
    linarith only [ih,mul_nonneg h (sq_nonneg (ev z.2.1 x + z.2.2))]

end

section
variable {n m : ℕ}
def readTerm (n : ℕ) (shift : Bool) (z : J) : Option (Term n) := do
  let a :: b :: l ← items z | none
  let w ← num a
  let v ← vec n b
  let q ← if shift then do
      let [c] := l | none
      num c
    else do
      guard l.isEmpty
      pure 0
  if h : 0 ≤ w then return (⟨w,h⟩,v,q)
  else none

def readTerms (n : ℕ) (shift : Bool) (z : J) : Option (List (Term n)) := do
  let l ← items z
  guard (l.length ≤ 512 && l.length * n*n ≤ 250000)
  l.mapM (readTerm n shift)

def Invariant (A : Steps n m) (P : X n → Prop) (g : X n → Prop) :=
  ∀ x, P x → Paths.Always (step ∘ A) g x

def Quad (P : Mat n) (x : X n) := 0 ≤ form P x
def Offset (g : Row n) (b : ℚ) (x : X n) := 0 ≤ ev g x + b
def Inside (P : Mat n) (r : ℚ) (x : X n) := form P x ≤ r

structure Ellip (A : Steps n m) (g : Row n) (b : ℚ) where
  P : Mat n
  r : ℚ
  pos : 0 < r
  psd : ∀ x, 0 ≤ form P x
  ok : Invariant A (Inside P r) (Offset g b)

theorem output_safe (P : Mat n) (g : Row n) (b r t s : ℚ) (l : List (Term n))
    (ht : 0 < t) (hs : 0 ≤ s) (hP : gram l = t • P) (hg : lin l = g)
    (hb : s + cst l = b - t*r) (x : X n) (hx : Inside P r x) : Offset g b x := by
  have h := sq_pos l x
  rw [hP,hg,form_sc] at h
  have st : (0:ℝ) ≤ s := by exact_mod_cast hs
  have tt : (0:ℝ) < t := by exact_mod_cast ht
  have he : (s:ℝ) + cst l = b - (t:ℝ)*r := by exact_mod_cast hb
  unfold Offset
  unfold Inside at hx
  linarith only [h,st,he,mul_le_mul_of_nonneg_left hx tt.le]

def ellipsoid (A : Steps n m) (g : Row n) (b : ℚ) (c : J) : Option (Ellip A g b) := do
  guard (certKeys c ["P","R2","max_R2","lambda_","slack","P_sos","step_sos","output_sos"])
  let P ← mat n (← field c "P")
  let r ← num (← field c "R2")
  let t ← num (← field c "lambda_")
  let s ← num (← field c "slack")
  let l ← readTerms n true (← field c "output_sos")
  let p ← readTerms n false (← field c "P_sos")
  let f ← fixed m (readTerms n false) (← items (← field c "step_sos"))
  if h : 0 < r ∧ 0 < t ∧ 0 ≤ s ∧ gram l = t • P ∧ lin l = g ∧
      s + cst l = b - t*r ∧ gram p = P ∧ ∀ i, gram (f i) = P - conjM (A i) P then
    return ⟨P,r,h.1,fun x => h.2.2.2.2.2.2.1 ▸ gram_pos p x,by
      obtain ⟨_,ht,hs,hP,hg,hb,_,hf⟩ := h
      apply Paths.induction_bound (output_safe P g b r t s l ht hs hP hg hb)
      intro i x hx
      have diff := gram_pos (f i) x
      rw [hf,form_sub,form_conj] at diff
      exact (sub_nonneg.mp diff).trans hx⟩
  else none

def quadratic (A : Steps n m) (Q : Mat n) (c : J) :
    Option {_u : Unit // Invariant A (Quad Q) (Quad Q)} := do
  guard (certKeys c ["Q","alphas","step_sos"])
  guard ((← mat n (← field c "Q")) = Q)
  let a ← vec m (← field c "alphas")
  let f ← fixed m (readTerms n false) (← items (← field c "step_sos"))
  if h : ∀ i, 0 ≤ a i ∧ gram (f i) = conjM (A i) Q - a i • Q then
    return ⟨(),by
      apply Paths.induction_bound (inv:=Quad Q) (fun _ hx => hx)
      intro i x hx
      have diff := gram_pos (f i) x
      rw [(h i).2,form_sub,form_conj,form_sc] at diff
      exact (mul_nonneg (by exact_mod_cast (h i).1) hx).trans (sub_nonneg.mp diff)⟩
  else none
end

section
abbrev Key := ℕ × ℕ × ℕ
abbrev Poly := List (Key × ℚ)
abbrev Triple (α : Type) := α × α × α
abbrev Point := Triple ℝ

def mono {R : Type} [CommRing R] (k : Key) (x : Triple R) :=
  x.1^k.1 * x.2.1^k.2.1 * x.2.2^k.2.2
noncomputable def pe (l : Poly) (x : Point) : ℝ :=
  (l.map (fun z => (z.2:ℝ) * mono z.1 x)).sum
def pr (l : Poly) (x : Triple ℚ) : ℚ := (l.map (fun z => z.2 * mono z.1 x)).sum
noncomputable def tripleCast (x : Triple ℚ) : Point := (x.1,x.2.1,x.2.2)
@[simp] theorem pe_nil (x : Point) : pe [] x = 0 := by simp [pe]
theorem pe_cons (z : Key × ℚ) (l : Poly) (x : Point) :
    pe (z :: l) x = (z.2:ℝ) * mono z.1 x + pe l x := by simp [pe]
theorem pe_pr (l : Poly) (x : Triple ℚ) : pe l (tripleCast x) = (pr l x:ℝ) := by
  induction l with
  | nil => simp [pr]
  | cons z l ih =>
    rw [pe_cons,ih]
    simp [pr,mono,tripleCast]
theorem pe_append (l u : Poly) (x : Point) : pe (l++u) x = pe l x + pe u x := by
  simp [pe]

def insertTerm (z : Key × ℚ) : Poly → Poly
  | [] => [z]
  | a :: l => if z.1 = a.1 then (a.1,z.2+a.2)::l else a::insertTerm z l
def polyMerge (u : Poly) := u.foldl (fun l z => insertTerm z l) []
def vanishes (u : Poly) : Bool := (polyMerge u).all (fun z => decide (z.2 = 0))

theorem pe_insert (z : Key × ℚ) (l : Poly) (x : Point) :
    pe (insertTerm z l) x = z.2 * mono z.1 x + pe l x := by
  induction l with
  | nil => exact pe_cons .. 
  | cons a l ih =>
    rw [insertTerm,pe_cons a]
    split
    · rename_i h
      rw [pe_cons,h];simp only [Rat.cast_add];ring
    · rw [pe_cons,ih];ring

theorem pe_fold (l u : Poly) (x : Point) :
    pe (l.foldl (fun v z => insertTerm z v) u) x = pe l x + pe u x := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons,ih,pe_insert,pe_cons];ring
theorem pe_vanish {l : Poly} (h : vanishes l = true) (x : Point) : pe l x = 0 := by
  have h0 : pe (polyMerge l) x = 0 := by
    unfold vanishes at h
    generalize polyMerge l = u at *
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [pe_cons,h.1,ih h.2];simp
  simpa only [polyMerge,pe_fold,pe_nil,add_zero] using h0

def pscale (c : ℚ) (l : Poly) : Poly := l.map (fun z => (z.1,c*z.2))
def timesOne (a : Key × ℚ) (l : Poly) : Poly := l.map (fun z => (a.1+z.1,a.2*z.2))
def pmul (u l : Poly) : Poly := u.flatMap (fun a => timesOne a l)
theorem pe_scale (c : ℚ) (l : Poly) (x : Point) : pe (pscale c l) x = c * pe l x := by
  induction l with
  | nil => simp [pscale]
  | cons a l ih =>
    change pe ((a.1,c*a.2)::pscale c l) x = _
    rw [pe_cons,ih,pe_cons];simp only [Rat.cast_mul];ring
theorem pe_one (a : Key × ℚ) (l : Poly) (x : Point) :
    pe (timesOne a l) x = (a.2:ℝ) * mono a.1 x * pe l x := by
  induction l with
  | nil => simp [timesOne]
  | cons z l ih =>
    change pe ((a.1+z.1,a.2*z.2)::timesOne a l) x = _
    rw [pe_cons,ih,pe_cons];simp only [mono,Prod.fst_add,Prod.snd_add,pow_add,Rat.cast_mul];ring
theorem pe_mul (u l : Poly) (x : Point) : pe (pmul u l) x = pe u x * pe l x := by
  induction u with
  | nil => simp [pmul]
  | cons a u ih =>
    change pe (timesOne a l ++ pmul u l) x = _
    rw [pe_append,pe_one,ih,pe_cons];ring
end

section
abbrev Flow := Triple Poly
def partialX (l : Poly) : Poly := l.map fun z => ((z.1.1-1,z.1.2),z.2*z.1.1)
def partialY (l : Poly) : Poly := l.map fun z => ((z.1.1,z.1.2.1-1,z.1.2.2),z.2*z.1.2.1)
def partialZ (l : Poly) : Poly := l.map fun z => ((z.1.1,z.1.2.1,z.1.2.2-1),z.2*z.1.2.2)
def lie (f : Flow) (l : Poly) : Poly :=
  pmul (partialX l) f.1 ++ pmul (partialY l) f.2.1 ++ pmul (partialZ l) f.2.2
def AtFlow (f : Flow) (x : ℝ → Point) (t : ℝ) :=
  HasDerivAt (fun u => (x u).1) (pe f.1 (x t)) t ∧
  HasDerivAt (fun u => (x u).2.1) (pe f.2.1 (x t)) t ∧
  HasDerivAt (fun u => (x u).2.2) (pe f.2.2 (x t)) t

theorem chain_rule (l : Poly) (f : Flow) (x : ℝ → Point) (t : ℝ) (h : AtFlow f x t) :
    HasDerivAt (fun u => pe l (x u)) (pe (lie f l) (x t)) t := by
  simp only [lie,pe_append,pe_mul]
  induction l with
  | nil =>
    simp only [partialX,partialY,partialZ,List.map_nil,pe_nil,zero_mul,add_zero]
    exact hasDerivAt_const _ _
  | cons a l ih =>
    have d := (((h.1.pow a.1.1).mul (h.2.1.pow a.1.2.1)).mul
      (h.2.2.pow a.1.2.2)).const_mul (a.2:ℝ)
    simp only [partialX,partialY,partialZ,List.map_cons,pe_cons]
    simp only [partialX,partialY,partialZ] at ih
    unfold mono
    convert d.add ih using 1
    simp only [Pi.pow_apply,Pi.mul_apply]
    push_cast
    ring

def Decays (f : Flow) (V : Poly) : Prop :=
  (∃ x y, pe V x ≠ pe V y) ∧ ∀ x t, AtFlow f x t →
    HasDerivAt (fun u => pe V (x u)) (pe (lie f V) (x t)) t ∧ pe (lie f V) (x t) ≤ 0

def Positive (V : Poly) (eps : ℚ) : Prop := 0 < eps ∧ pe V (0,0,0) = 0 ∧
  ∀ x : Point, eps * (x.1^2 + x.2.1^2 + x.2.2^2) ≤ pe V x
theorem strictly_positive {V : Poly} {eps : ℚ} (h : Positive V eps)
    (x : Point) (hx : x ≠ (0,0,0)) : 0 < pe V x := by
  apply lt_of_lt_of_le _ (h.2.2 x)
  apply mul_pos (by exact_mod_cast h.1)
  by_contra! hn
  have a : x.1 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
  have b : x.2.1 = 0 := by nlinarith [sq_nonneg x.2.2]
  have c : x.2.2 = 0 := by nlinarith
  exact hx (Prod.ext a (Prod.ext b c))
end

section
def basis1 : List Key := [(1,0,0),(0,1,0),(0,0,1)]
def basis2 : List Key := [(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
abbrev Square := {q : ℚ // 0 ≤ q} × Poly
def sos (l : List Square) : Poly := l.flatMap fun s => pscale s.1.val (pmul s.2 s.2)
theorem sos_nonneg (l : List Square) (x : Point) : 0 ≤ pe (sos l) x := by
  induction l with
  | nil => simp [sos]
  | cons a l ih =>
    change 0 ≤ pe (pscale a.1.val (pmul a.2 a.2) ++ sos l) x
    rw [pe_append,pe_scale,pe_mul]
    exact add_nonneg (mul_nonneg (by exact_mod_cast a.1.property) (mul_self_nonneg _)) ih

def readSquares (base : List Key) (z : J) : Option (List Square) := do
  let l ← items z
  guard (l.length ≤ 256)
  l.mapM fun a => do
    let [w,v] ← items a | none
    let t ← num w
    let u ← ratVec base.length v
    if h : 0 ≤ t then return (⟨t,h⟩,base.zip u) else none

def normPoly : Poly := [((2,0,0),1),((0,2,0),1),((0,0,2),1)]
def unitPoly (a : ℚ) : Poly := [((0,0,0),a)]
theorem pe_unit (a : ℚ) (x : Point) : pe (unitPoly a) x = (a:ℝ) := by
  simp [unitPoly,pe_cons,mono]
theorem pe_norm (x : Point) : pe normPoly x = x.1^2 + x.2.1^2 + x.2.2^2 := by
  simp [normPoly,pe_cons,mono,add_assoc]

def readExp (k : String) : Option Key := do
  let s := k.trimAscii.toString
  let t := if (s.startsWith "(" && s.endsWith ")") || (s.startsWith "[" && s.endsWith "]")
    then ((s.drop 1).dropEnd 1).toString else s
  let [a,b,c] := (t.splitOn ",").map (fun p => p.trimAscii.toString) | none
  guard (a.length ≤ 3 && b.length ≤ 3 && c.length ≤ 3)
  let i ← a.toNat?
  let j ← b.toNat?
  let l ← c.toNat?
  guard (max i (max j l) ≤ 32)
  return (i,j,l)
def readPoly (j : J) : Option Poly := do
  let .obj l := j | none
  guard (l.length ≤ 128)
  let p : Poly ← l.mapM fun (s,u) => do return (← readExp s, ← num u)
  guard (p.map Prod.fst).Nodup
  return p.filter (fun z => z.2 != 0)

def decayProof (f : Flow) (V : Poly) (c : J) : Option {_u : Unit // Decays f V} := do
  guard (certKeys c ["const_slack","deg2_sos","deg4_gram","deg4_sos","v_pos_def_eps",
    "v_minus_eps_deg2_sos","v_minus_eps_deg4_sos"])
  let probes : List (Triple ℚ) :=
    [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,2,3),(2,3,1),(3,1,2),(-2,3,-5)]
  let y ← probes.find? (fun x => pr V x != pr V (0,0,0))
  let s ← num (← field c "const_slack")
  let l ← readSquares basis1 (← field c "deg2_sos")
  let m ← readSquares basis2 (← field c "deg4_sos")
  guard (V.length * (f.1.length + f.2.1.length + f.2.2.length) ≤ 8192)
  if h : pr V y ≠ pr V (0,0,0) ∧ 0 ≤ s ∧
      vanishes (lie f V ++ unitPoly s ++ sos l ++ sos m) = true then
    return ⟨(),by
      refine ⟨⟨tripleCast y,tripleCast (0,0,0),?_⟩,?_⟩
      · rw [pe_pr,pe_pr];exact_mod_cast h.1
      intro x t ht
      refine ⟨chain_rule V f x t ht,?_⟩
      have hz := pe_vanish h.2.2 (x t)
      simp only [pe_append,pe_unit] at hz
      have hs : (0:ℝ) ≤ s := by exact_mod_cast h.2.1
      linarith only [hz,hs,sos_nonneg l (x t),sos_nonneg m (x t)]⟩
  else none

theorem pd_sound {V : Poly} {e : ℚ} {l m : List Square}
    (h : 0 < e ∧ pr V (0,0,0) = 0 ∧
      vanishes (pscale (-1) V ++ pscale e normPoly ++ sos l ++ sos m) = true) : Positive V e :=
  ⟨h.1,by
    have hz := pe_pr V (0,0,0)
    rw [h.2.1] at hz
    simpa only [tripleCast,Rat.cast_zero] using hz,by
    intro x
    have hz := pe_vanish h.2.2 x
    simp only [pe_append,pe_scale,pe_norm,Rat.cast_neg,Rat.cast_one] at hz
    linarith only [hz,sos_nonneg l x,sos_nonneg m x]⟩

def pdProof (V : Poly) (c : J) : Option {e : ℚ // Positive V e} := do
  let e ← num (← field c "v_pos_def_eps")
  let l ← readSquares basis1 (← field c "v_minus_eps_deg2_sos")
  let m ← readSquares basis2 ((field c "v_minus_eps_deg4_sos").getD (.arr []))
  if h : 0 < e ∧ pr V (0,0,0) = 0 ∧
      vanishes (pscale (-1) V ++ pscale e normPoly ++ sos l ++ sos m) = true then
    return ⟨e,pd_sound h⟩
  else none
end

section
variable {n m : ℕ}
def aug (a : Row n) (q : ℚ) : Row (n+1) := Fin.snoc a q
noncomputable def liftX (x : X n) : X (n+1) := Fin.snoc x 1
def affineMat (M : Mat n) (b : Row n) : Mat (n+1) :=
  Fin.snoc (fun i => aug (M i) (b i)) (aug 0 1)
def affA (A : Steps n m) (b : Fin m → Row n) : Steps (n+1) m := fun i => affineMat (A i) (b i)
def affG (g : List (Row n × ℚ)) : List (Row (n+1)) := g.map (fun a => aug a.1 a.2)
noncomputable def motion (A : Steps n m) (b : Fin m → Row n) (i : Fin m) (x : X n) :=
  step (A i) x + emb (b i)
def guards (g : List (Row n × ℚ)) (x : X n) := ∀ a ∈ g, 0 ≤ ev a.1 x + a.2

theorem aug_ev (a : Row n) (q : ℚ) (x : X n) : ev (aug a q) (liftX x) = ev a x + q := by
  unfold ev aug liftX
  rw [Fin.sum_univ_castSucc]
  simp
theorem aug_emb (a : Row n) : emb (aug a 1) = liftX (emb a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftX,aug,emb]
theorem aug_step (M : Mat n) (b : Row n) (x : X n) :
    step (affineMat M b) (liftX x) = liftX (step M x + emb b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [step,affineMat,Fin.snoc_last,aug_ev,ev_zero,Rat.cast_one,zero_add]
    simp [liftX]
  · simp only [step,affineMat,Fin.snoc_castSucc,aug_ev]
    simp [liftX,emb,step]
theorem aug_walk (A : Steps n m) (b : Fin m → Row n) (x : X n) (w : List (Fin m)) :
    Paths.walk (step ∘ affA A b) (liftX x) w = liftX (Paths.walk (motion A b) x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change Paths.walk _ (step (affineMat (A a) (b a)) (liftX x)) w = _
    rw [aug_step]; exact ih _
theorem aff_guards (g : List (Row n × ℚ)) (x : X n) :
    Safe (affG g) (liftX x) ↔ guards g x := by
  simp only [Safe,affG,List.forall_mem_map,aug_ev,guards]
theorem aff_good (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ)) (x : X n) :
    Good (affA A b) (affG g) (liftX x) ↔ Paths.Always (motion A b) (guards g) x := by
  simp only [Good,Paths.Always,aug_walk,aff_guards]
theorem aff_through (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ)) (x : X n) (d : ℕ) :
    Paths.Through (step ∘ affA A b) (Safe (affG g)) d (liftX x) ↔
    Paths.Through (motion A b) (guards g) d x := by
  simp only [Paths.Through,aug_walk,aff_guards]
theorem slice_lift (y : X (n+1)) (hy : admissible true y) : ∃ x, y = liftX (n:=n) x := by
  refine ⟨fun i => y i.castSucc,?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [liftX] using hy rfl (Fin.last n) rfl
  · simp [liftX]
end

section
inductive Problem where
  | linear {n m : ℕ} (A : Steps n m) (g : List (Row n)) (init : Option (Row n))
  | affine {n m : ℕ} (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ))
      (init : Option (Row n))
  | offset {n m : ℕ} (A : Steps n m) (g : Row n) (b : ℚ) (init : Option (Row n))
  | quad {n m : ℕ} (A : Steps n m) (Q : Mat n) (init : Option (Row n))
  | ode (f : Flow) (V : Poly)

def readInitial (n : ℕ) (z : J) : Option (Option (Row n)) := do
  if let some v := field z "initial" then return some (← vec n v)
  else return none

def readProblem (z : J) : Option Problem := do
  let infoKeys := ["name","description"]
  if has z "vector_field" then
    guard (keys z (infoKeys ++ ["vector_field","lyapunov"]))
    let [a,b,c] ← items (← field z "vector_field") | none
    return .ode (← readPoly a, ← readPoly b, ← readPoly c) (← readPoly (← field z "lyapunov"))
  let t ← items (← field z "steps")
  let m := t.length
  guard (0 < m && m ≤ 512)
  let base := infoKeys ++ ["steps","initial"]
  if has z "quadratic_output" then
    guard (keys z (base ++ ["quadratic_output"]))
    let u ← field z "quadratic_output"
    let n := (← items u).length
    guard (0 < n && n ≤ 32)
    let Q ← mat n u
    guard (∃ i j, Q i j ≠ -Q j i)
    return .quad (← fixed m (mat n) t) Q (← readInitial n z)
  let outs ← if let some v := field z "outputs" then items v
    else do pure [← field z "output"]
  let a :: _ := outs | none
  let n := (← items a).length
  guard (0 < n && n ≤ 32 && outs.length ≤ 512)
  let A ← fixed m (mat n) t
  let init ← readInitial n z
  let g ← outs.mapM (vec n)
  if let some y := field z "output" then
    guard (g.head? = some (← vec n y))
  let fields := base ++ ["output","outputs"]
  if has z "output_offset" then
    guard (keys z (fields ++ ["output_offset"]))
    let [u] := g | none
    return .offset A u (← num (← field z "output_offset")) init
  guard (keys z (fields ++ ["affine_biases","output_offsets"]))
  if has z "affine_biases" || has z "output_offsets" then
    let b ← if let some y := field z "affine_biases" then do fixed m (vec n) (← items y)
      else pure (fun _ : Fin m => (0:Row n))
    let d ← if let some y := field z "output_offsets" then ratVec g.length y
      else pure (List.replicate g.length 0)
    return .affine A b (g.zip d) init
  return .linear A g init

def decode (s : String) := parseDoc s >>= readProblem
end

section
inductive Answer where
  | yes | no
  | rows (f : List (List ℚ)) (depth : Option ℕ) (sharp : Bool)
  | curved | ellipsoid | cone | lie | pd (e : ℚ)
  deriving Repr

variable {n m : ℕ}
def printed (r : List (Row n)) : List (List ℚ) := r.map List.ofFn

def LinearConclusion (A : Steps n m) (g : List (Row n)) (sl : Bool)
    (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Good A g (emb x)
  | .no => ∃ x, y = some x ∧ ¬Good A g (emb x)
  | .rows r d s => y = none ∧ ∃ c : Criterion A g sl,
      r = printed c.rows ∧ d = c.depth ∧ s = c.sharp
  | _ => False
abbrev Checked (P : Answer → Prop) := {v : Answer // P v}

def finish (A : Steps n m) (g : List (Row n)) (sl : Bool)
    (y : Option (Row n)) (c : Criterion A g sl) :
    Checked (LinearConclusion A g sl y) :=
  match y with
  | none => ⟨.rows (printed c.rows) c.depth c.sharp,rfl,c,rfl,rfl,rfl⟩
  | some x =>
    if h : fitsAll c.rows x = true then
      ⟨.yes,x,rfl,(c.exactTest _).mpr ((fitsAll_ok _ _).mp h)⟩
    else ⟨.no,x,rfl,fun h' => h ((fitsAll_ok _ _).mpr ((c.exactTest _).mp h'))⟩

def basic (A : Steps n m) (g : List (Row n)) (sl : Bool) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (LinearConclusion A g sl y)) := do
  if k == "closed" || k == "closed_with_rays" then
    return finish A g sl y (← closeCase A g sl (k == "closed_with_rays") c)
  let r ← counter A g k c
  let x ← y
  guard (dot r.val x = (← num (← field c "value")))
  if h : y = some x ∧ dot r.val x < 0 then return ⟨.no,x,h.1,refutes r h.2⟩
  else none

def AffResult (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ))
    (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Paths.Always (motion A b) (guards g) (emb x)
  | .no => ∃ x, y = some x ∧ ¬Paths.Always (motion A b) (guards g) (emb x)
  | .rows r d s => y = none ∧ ∃ l : List (Row (n+1)), r = printed l ∧
      (∀ x, Paths.Always (motion A b) (guards g) x ↔ Safe l (liftX x)) ∧
      (∀ i ∈ d, ∀ x, Paths.Always (motion A b) (guards g) x ↔
        Paths.Through (motion A b) (guards g) i x) ∧
      (s = true → ∃ i, d = some i ∧ 0 < i ∧ ∃ x,
        Paths.Through (motion A b) (guards g) (i-1) x ∧ ¬ Paths.Always (motion A b) (guards g) x)
  | _ => False

theorem toAffine (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ))
    (y : Option (Row n)) (v : Answer)
    (h : LinearConclusion (affA A b) (affG g) true (y.map (fun x => aug x 1)) v) :
    AffResult A b g y v := by
  cases v with
  | yes =>
    obtain ⟨z,hz,hg⟩ := h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [aug_emb,aff_good] at hg
    exact ⟨x,hx,hg⟩
  | no =>
    obtain ⟨z,hz,hg⟩ := h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [aug_emb,aff_good] at hg
    exact ⟨x,hx,hg⟩
  | rows r d s =>
    obtain ⟨hy,c,rfl,rfl,rfl⟩ := h
    refine ⟨by simpa using hy,c.rows,rfl,fun x => ?_,fun i hi x => ?_,?_⟩
    · rw [← aff_good];exact c.exactTest _
    · rw [← aff_good,← aff_through];exact c.depth_iff hi _
    · intro hs
      obtain ⟨k,hk,hp,z,hz,ht,hg⟩ := c.minimal hs
      obtain ⟨x,rfl⟩ := slice_lift z hz
      rw [aff_through] at ht
      rw [aff_good] at hg
      exact ⟨k,hk,hp,x,ht,hg⟩
  | _ => contradiction
end

section
variable {n m : ℕ}
def OffsetResult (A : Steps n m) (g : Row n) (b : ℚ) (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Offset g b) (emb x)
  | .ellipsoid => y = none ∧ Nonempty (Ellip A g b)
  | _ => False

def QuadResult (A : Steps n m) (Q : Mat n) (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Quad Q) (emb x)
  | .cone => y = none ∧ ∀ x, Paths.Always (step ∘ A) (Quad Q) x ↔ Quad Q x
  | _ => False
def OdeResult (f : Flow) (V : Poly) : Answer → Prop
  | .lie => Decays f V
  | .pd e => Decays f V ∧ Positive V e
  | _ => False

def FullLinear (A : Steps n m) (g : List (Row n)) (y : Option (Row n)) (v : Answer) : Prop :=
  LinearConclusion A g false y v ∨ (v = .curved ∧ ∃ a, g = [a] ∧ ∃ b : Hybrid A a,
    Needed A [a] b.r ∧ ∀ x, b.cone x → Good A [a] x) ∨
    (v = .ellipsoid ∧ y = none ∧ ∃ a, g = [a] ∧ Nonempty (Ellip A a 0))

def Meaning : Problem → Answer → Prop
  | .linear A g y => FullLinear A g y
  | .affine A b g y => AffResult A b g y
  | .offset A g b y => OffsetResult A g b y
  | .quad A Q y => QuadResult A Q y
  | .ode f V => OdeResult f V

def checkQuad (A : Steps n m) (Q : Mat n) (y : Option (Row n)) (c : J) :
    Option (Checked (QuadResult A Q y)) := do
  let h ← quadratic A Q c
  match hyx : y with
  | none => return ⟨.cone,hyx,fun x => ⟨fun hx => hx [],h.property x⟩⟩
  | some x =>
    if hy : 0 ≤ qe Q x then
      return ⟨.yes,x,hyx,h.property _ (by unfold Quad;rw [form_rat];exact_mod_cast hy)⟩
    else none

def checkOffset (A : Steps n m) (g : Row n) (b : ℚ) (y : Option (Row n)) (c : J) :
    Option (Checked (OffsetResult A g b y)) := do
  let h ← ellipsoid A g b c
  match hyx : y with
  | none => return ⟨.ellipsoid,hyx,⟨h⟩⟩
  | some x =>
    if hy : qe h.P x ≤ h.r then
      return ⟨.yes,x,hyx,h.ok _ (by unfold Inside;rw [form_rat];exact_mod_cast hy)⟩
    else none

def checkODE (f : Flow) (V : Poly) (c : J) : Option (Checked (OdeResult f V)) := do
  let h ← decayProof f V c
  if has c "v_pos_def_eps" then
    let e ← pdProof V c
    return ⟨.pd e.val,h.property,e.property⟩
  else return ⟨.lie,h.property⟩

theorem noOffset {A : Steps n m} {a : Row n} {y : Option (Row n)}
    {v : Answer} (h : OffsetResult A a 0 y v) : FullLinear A [a] y v := by
  cases v with
  | yes =>
    obtain ⟨x,hx,hg⟩ := h
    left
    refine ⟨x,hx,?_⟩
    intro w r hr
    rw [List.mem_singleton.mp hr]
    simpa only [Offset,Rat.cast_zero,add_zero] using hg w
  | ellipsoid =>
    obtain ⟨hy,hh⟩ := h
    exact Or.inr (Or.inr ⟨rfl,hy,a,rfl,hh⟩)
  | _ => contradiction
end

section
variable {n m : ℕ}
def checkOne (A : Steps n m) (a : Row n) (y : Option (Row n)) (k : String) (c : J) :
    Option (Checked (FullLinear A [a] y)) := do
  if k == "sos_ellipsoid" then
    let b ← checkOffset A a 0 y c
    return ⟨b.val,noOffset b.property⟩
  if k == "limit_closed" then
    let z := finish A [a] false y (← limitCase A a c)
    return ⟨z.val,Or.inl z.property⟩
  if k == "limit_witness" then
    let r ← limitCounter A a c
    let x ← y
    if h : y = some x ∧ dot r.val x < 0 then
      return ⟨.no,Or.inl ⟨x,h.1,refutes r h.2⟩⟩
    else none
  let b ← hybrid A a c
  let ref := k == "hybrid_complex_refutation"
  guard (certKeys c ["lambda_","quad_s","quad_p","r_vec","e0","e1","scale_c",
    if ref then "r_value" else "entry_step"])
  if k == "hybrid_complex_cone" then
    return ⟨.curved,Or.inr (Or.inl ⟨rfl,a,rfl,b,b.required,b.suffices_at⟩)⟩
  let x ← y
  if ref then
    guard (dot b.r x = (← num (← field c "r_value")))
    if h : y = some x ∧ dot b.r x < 0 then
      return ⟨.no,Or.inl ⟨x,h.1,refutes (A:=A) (g:=[a]) ⟨b.r,b.required⟩ h.2⟩⟩
    else none
  else
    guard (k == "hybrid_complex_proved")
    let i ← nat ((field c "entry_step").getD (.int 0))
    guard (i ≤ 10000)
    if h : y = some x ∧ (∀ j, j = b.j) ∧ b.run i x = true then
      return ⟨.yes,Or.inl ⟨x,h.1,b.run_ok h.2.1 _ _ h.2.2⟩⟩
    else none

def exactChoice (A : Steps n m) (g : List (Row n)) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (FullLinear A g y)) :=
  match g with
  | [a] => checkOne A a y k c
  | _ => none

def checkLinear (A : Steps n m) (g : List (Row n)) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (FullLinear A g y)) := do
  if ["closed","closed_with_rays","witness","ray_refutation","poly_jordan_refutation"].contains k then
    let z ← basic A g false y k c
    return ⟨z.val,Or.inl z.property⟩
  exactChoice A g y k c


def route (p : Problem) (k : String) (c : J) : Option (Checked (Meaning p)) :=
  match p with
  | .linear A g y => checkLinear A g y k c
  | .affine A b g y => do
    let z ← basic (affA A b) (affG g) true (y.map (fun x => aug x 1)) k c
    return ⟨z.val,toAffine A b g y z.val z.property⟩
  | .offset A g b y => do
    guard (k == "sos_ellipsoid")
    checkOffset A g b y c
  | .quad A Q y => do
    guard (k == "sos_quadratic_cone")
    checkQuad A Q y c
  | .ode f V => do
    guard (k == "ode_sos_lyapunov_3d")
    checkODE f V c

def replay (p : Problem) (c : J) : Option (Checked (Meaning p)) := do
  route p (← string (← field c "kind")) c

def accepts (doc : String) (v : Answer) := ∃ p, decode doc = some p ∧ Meaning p v
def checked (doc cert : String) : Option (Checked (accepts doc)) := do
  if h : (decode doc).isSome then
    let p := (decode doc).get h
    let a ← replay p (← parseDoc cert)
    return ⟨a.val,p, (Option.some_get h).symm,a.property⟩
  else none

def decideText (doc cert : String) : Option Answer :=
  (checked doc cert).map Subtype.val

theorem input_to_decision (doc cert : String) (v : Answer)
    (h : decideText doc cert = some v) : ∃ p, decode doc = some p ∧ Meaning p v := by
  obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact u.property
end

section
def UTF (b : ByteArray) : Option String :=
  if b.size ≤ 2000000 then String.fromUTF8? b else none

def decideBytes (p c : ByteArray) : Option Answer := do
  decideText (← UTF p) (← UTF c)

def status : Answer → String
  | .yes => "PROVED"
  | .no => "REFUTED"
  | .rows .. => "EXACT_CRITERION"
  | .curved => "SUFFICIENT_HYBRID_CONE"
  | .ellipsoid => "SUFFICIENT_ELLIPSOID"
  | .cone => "INVARIANT_QUADRATIC_CONE"
  | .lie => "PROVED_ODE_LIE_NONPOS"
  | .pd _ => "PROVED_ODE_LYAPUNOV_PD"

def output (p c : ByteArray) : String :=
  ((decideBytes p c).map status).getD "UNKNOWN"

theorem bytes_sound {p c : ByteArray} {v : Answer} (h : decideBytes p c = some v) :
    ∃ s t a, UTF p = some s ∧ UTF c = some t ∧ decode s = some a ∧ Meaning a v := by
  unfold decideBytes at h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,ha,hm⟩ := input_to_decision s t v h
  exact ⟨s,t,a,hs,ht,ha,hm⟩

theorem file_to_stdout (p c : ByteArray) :
    (output p c = "UNKNOWN" ∧ decideBytes p c = none) ∨
    ∃ s t a v, UTF p = some s ∧ UTF c = some t ∧ decode s = some a ∧
      decideBytes p c = some v ∧ output p c = status v ∧ Meaning a v := by
  cases h : decideBytes p c with
  | none => exact .inl ⟨by simp [output,h], rfl⟩
  | some v =>
    obtain ⟨s,t,a,hs,ht,ha,hm⟩ := bytes_sound h
    exact .inr ⟨s,t,a,v,hs,ht,ha,rfl,by simp [output,h],hm⟩

def AllSafe : Problem → Prop
  | .linear A g y => ∃ x, y = some x ∧ Good A g (emb x)
  | .affine A b g y => ∃ x, y = some x ∧ Paths.Always (motion A b) (guards g) (emb x)
  | .offset A g b y => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Offset g b) (emb x)
  | .quad A Q y => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Quad Q) (emb x)
  | .ode .. => False

def Failure : Problem → Prop
  | .linear A g y => ∃ x, y = some x ∧ ∃ w a, a ∈ g ∧ ev a (Paths.walk (step ∘ A) (emb x) w) < 0
  | .affine A b g y => ∃ x, y = some x ∧ ∃ w a, a ∈ g ∧
      ev a.1 (Paths.walk (motion A b) (emb x) w) + a.2 < 0
  | _ => False

theorem yes_sound (a : Problem) (h : Meaning a .yes) : AllSafe a := by
  cases a with
  | linear =>
    rcases h with h|h|h
    · exact h
    · cases h.1
    · cases h.1
  | _ => exact h

theorem no_sound (a : Problem) (h : Meaning a .no) : Failure a := by
  cases a with
  | linear =>
    rcases h with h|h|h
    · simpa only [LinearConclusion,Good,Paths.Always,Safe,not_forall,not_le,
        not_imp,exists_prop,Failure] using h
    · cases h.1
    · cases h.1
  | affine =>
    simpa only [Meaning,AffResult,Paths.Always,guards,not_forall,not_le,
      not_imp,exists_prop,Failure] using h
  | _ => exact h

theorem printed_positive (p c : ByteArray) (h : output p c = "PROVED") :
    ∃ s a, UTF p = some s ∧ decode s = some a ∧ AllSafe a := by
  rcases file_to_stdout p c with ⟨hu,_⟩|⟨s,_,a,v,hs,_,ha,_,hv,hm⟩
  · rw [hu] at h;contradiction
  have hey : v = .yes := by
    have hh := h.symm.trans hv
    cases v <;> simp only [status] at hh <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hh)
  subst v
  exact ⟨s,a,hs,ha,yes_sound _ hm⟩
theorem printed_negative (p c : ByteArray) (h : output p c = "REFUTED") :
    ∃ s a, UTF p = some s ∧ decode s = some a ∧ Failure a := by
  rcases file_to_stdout p c with ⟨hu,_⟩|⟨s,_,a,v,hs,_,ha,_,hv,hm⟩
  · rw [hu] at h;contradiction
  have hey : v = .no := by
    have hh := h.symm.trans hv
    cases v <;> simp only [status] at hh <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hh)
  subst v
  exact ⟨s,a,hs,ha,no_sound _ hm⟩
end

section
theorem ode_lie_output (p c : ByteArray)
    (h : output p c = "PROVED_ODE_LIE_NONPOS" ∨ output p c = "PROVED_ODE_LYAPUNOV_PD") :
    ∃ s f V, UTF p = some s ∧ decode s = some (.ode f V) ∧
      (∃ x y, pe V x ≠ pe V y) ∧
      ∀ x t, AtFlow f x t → deriv (fun u => pe V (x u)) t ≤ 0 := by
  rcases file_to_stdout p c with ⟨hu,_⟩|⟨s,_,a,v,hs,_,ha,_,hv,hm⟩
  · rw [hu] at h;rcases h with h|h <;> contradiction
  rw [hv] at h
  have hv' : v = .lie ∨ ∃ e, v = .pd e := by
    cases v <;> simp only [status] at h <;> first | exact .inl rfl | exact .inr ⟨_,rfl⟩ | exact False.elim ((by decide : ¬ _) h)
  have hz : ∃ f V, a = .ode f V ∧ Decays f V := by
    rcases hv' with rfl|⟨e,rfl⟩ <;> cases a <;>
      simp [Meaning,FullLinear,LinearConclusion,AffResult,QuadResult,OffsetResult,OdeResult] at hm ⊢
    · exact hm
    · exact hm.1
  obtain ⟨f,V,rfl,hv0,hv1⟩ := hz
  refine ⟨s,f,V,hs,ha,hv0,fun x t ht => ?_⟩
  exact (hv1 x t ht).1.deriv.le.trans (hv1 x t ht).2

theorem ode_pd_output (p c : ByteArray) (h : output p c = "PROVED_ODE_LYAPUNOV_PD") :
    ∃ s f V e, UTF p = some s ∧ decode s = some (.ode f V) ∧
      Decays f V ∧ Positive V e ∧ ∀ x, x ≠ (0,0,0) → 0 < pe V x := by
  rcases file_to_stdout p c with ⟨hu,_⟩|⟨s,_,a,v,hs,_,ha,_,hv,hm⟩
  · rw [hu] at h; contradiction
  have hv' : ∃ e, v = .pd e := by
    have h' := h.symm.trans hv
    cases v <;> simp only [status] at h' <;> first | exact ⟨_,rfl⟩ | exact False.elim ((by decide : ¬ _) h')
  obtain ⟨e,rfl⟩ := hv'
  cases a <;> simp [Meaning,FullLinear,LinearConclusion,AffResult,QuadResult,OffsetResult,OdeResult] at hm
  exact ⟨s,_,_,e,hs,ha,hm.1,hm.2,strictly_positive hm.2⟩
end
end UV


#print axioms UV.input_to_decision
#print axioms UV.bytes_sound
#print axioms UV.file_to_stdout
#print axioms UV.printed_positive
#print axioms UV.printed_negative
#print axioms UV.ode_lie_output
#print axioms UV.ode_pd_output
#print axioms UV.Criterion.depth_iff
#print axioms UV.Criterion.minimal_depth
#print axioms UV.limit_necessary
#print axioms UV.Hybrid.required
#print axioms UV.Hybrid.suffices_at
#print axioms UV.output_safe
#print axioms UV.ellipsoid
#print axioms UV.quadratic
#print axioms UV.chain_rule
#print axioms UV.strictly_positive
#print axioms UV.toAffine
#print axioms UV.replay
#print axioms UV.output
