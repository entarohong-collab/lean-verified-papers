/- Supplementary checks for the 2026-12-21 revisions. See README.md. -/
module

public import Mathlib.Tactic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section


noncomputable section
set_option autoImplicit false

-- Paper 1A
namespace StaircaseAudit

/-- Along a single rectangular step, the entire segment stays inside the step. -/
theorem step_segment (t h x y x' y' a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : x ∈ Set.Icc 0 t) (hy : y ∈ Set.Icc h 1)
    (hx' : x' ∈ Set.Icc 0 t) (hy' : y' ∈ Set.Icc h 1) :
    a*x + (1-a)*x' ∈ Set.Icc 0 t ∧ a*y + (1-a)*y' ∈ Set.Icc h 1 := by
  have mix (l u m n : ℝ) (hm : m ∈ Set.Icc l u) (hn : n ∈ Set.Icc l u) :
      a*m + (1-a)*n ∈ Set.Icc l u := by
    have hb' : 0 ≤ 1 - a := sub_nonneg.mpr hb
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hm.1 ha, mul_le_mul_of_nonneg_left hn.1 hb']
    · linarith only [mul_le_mul_of_nonneg_left hm.2 ha, mul_le_mul_of_nonneg_left hn.2 hb']
  exact ⟨mix _ _ _ _ hx hx', mix _ _ _ _ hy hy'⟩

/-- The precise inequalities in the two-point sharpness witness. -/
theorem midpoint_gap :
    let x := ((1 : ℚ) + 1/2)/2
    let y := ((5 : ℚ)/8 + 1/4)/2
    x = 3/4 ∧ y = 7/16 ∧ 1/10 < x ∧ y < 5/8 ∧ y < x^2 ∧ (1/2 : ℚ)^2 = 1/4 := by
  norm_num

#print axioms step_segment
#print axioms midpoint_gap
end StaircaseAudit

-- Paper 1B
namespace DiameterAudit

/-- Squared form of the two rational second-order cones, including their signs. -/
theorem two_cones (x y : ℝ) (hx : 0 ≤ x) :
    y = Real.sqrt 2 * x ↔
    0 ≤ y ∧ x^2 + x^2 ≤ y^2 ∧ (y/2)^2 + (y/2)^2 ≤ x^2 := by
  have he : (Real.sqrt 2 * x)^2 = 2*x^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hn : 0 ≤ Real.sqrt 2 * x := mul_nonneg (Real.sqrt_nonneg _) hx
  constructor
  · rintro rfl
    exact ⟨hn, by linarith, by linarith⟩
  · rintro ⟨hy, h₁, h₂⟩
    have hs : y^2 = (Real.sqrt 2 * x)^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact h
    · linarith

/-- Integer projection pinning at the third coordinate. -/
theorem forced_zero (z : ℤ) (y u : ℝ) (hz : 0 ≤ z) (hb : (z : ℝ) ≤ 1/2)
    (hy : y^2 ≤ u * (z : ℝ)) : z = 0 ∧ y = 0 := by
  have h : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
  have e : z = 0 := by omega
  subst z
  norm_num at hy
  exact ⟨rfl, by nlinarith⟩

#print axioms two_cones
#print axioms forced_zero
end DiameterAudit

-- Paper 2
/- The Paths section is reproduced from the original finite criteria in the
   companion verifier release. The examples and additional proofs audit its
   lifted and affine domains. See the accompanying provenance note. -/
-- Published Paths declarations, through exact_test.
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

end Paths

-- Generated body of ReviewConstant.lean
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReviewConstant
structure State where
  z0 : ℝ
  z1 : ℝ
inductive Op where
  | a0
noncomputable def step : Op → State → State
  | .a0, x => ⟨(1 : ℝ) * x.z1, (1 : ℝ) * x.z1⟩
def safe (x : State) := 0 ≤ (1 : ℝ) * x.z0
def test (x : State) :=
  0 ≤ (1 : ℝ) * x.z0 ∧
  0 ≤ (1 : ℝ) * x.z1
theorem result (x : State) :
    (Paths.Always step safe x ↔ test x) ∧
    (Paths.Always step safe x ↔ Paths.Through step safe 1 x) := by
  apply Paths.exact_test
  · intro y h
    unfold test at h
    unfold safe
    rcases h with ⟨h0,h1⟩
    linarith only [h0]
  · intro a y h
    unfold test at h ⊢
    rcases h with ⟨h0,h1⟩
    cases a
    · simp only [step]
      refine ⟨?_ ,?_ ⟩
      linarith only [h1]
      linarith only [h1]
  · intro y h
    unfold test
    refine ⟨?_ ,?_ ⟩
    · have hs := h [] (by decide)
      simp only [safe,Paths.walk,List.foldl] at hs
      linarith only [hs]
    · have hs := h [.a0] (by decide)
      simp only [safe,Paths.walk,List.foldl,step] at hs
      linarith only [hs]
end ReviewConstant
#print axioms ReviewConstant.result


-- Generated body of ReviewAffine.lean
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReviewAffine
structure State where
  z0 : ℝ
  z1 : ℝ
inductive Op where
  | a0
noncomputable def step : Op → State → State
  | .a0, x => ⟨(-1 : ℝ) * x.z0, (1 : ℝ) * x.z1⟩
def safe (x : State) := 0 ≤ (1 : ℝ) * x.z0
def test (x : State) :=
  0 ≤ (1 : ℝ) * x.z0 ∧
  0 ≤ (-1 : ℝ) * x.z0
theorem result (x : State) :
    (Paths.Always step safe x ↔ test x) ∧
    (Paths.Always step safe x ↔ Paths.Through step safe 1 x) := by
  apply Paths.exact_test
  · intro y h
    unfold test at h
    unfold safe
    rcases h with ⟨h0,h1⟩
    linarith only [h0]
  · intro a y h
    unfold test at h ⊢
    rcases h with ⟨h0,h1⟩
    cases a
    · simp only [step]
      refine ⟨?_ ,?_ ⟩
      linarith only [h1]
      linarith only [h0]
  · intro y h
    unfold test
    refine ⟨?_ ,?_ ⟩
    · have hs := h [] (by decide)
      simp only [safe,Paths.walk,List.foldl] at hs
      linarith only [hs]
    · have hs := h [.a0] (by decide)
      simp only [safe,Paths.walk,List.foldl,step] at hs
      linarith only [hs]
theorem sharp : ∃ x : State, x.z1 = 1 ∧ Paths.Through step safe 0 x ∧ ¬ Paths.Always step safe x := by
  refine ⟨⟨(1 : ℝ), (1 : ℝ)⟩, rfl, ?_, ?_⟩
  · intro w hw
    cases w with
    | nil => norm_num [Paths.walk, safe]
    | cons _ _ => simp at hw
  · intro h
    have z := h [.a0]
    norm_num [Paths.walk, step, safe] at z
end ReviewAffine
#print axioms ReviewAffine.result
#print axioms ReviewAffine.sharp


-- Generated body of ReviewZero.lean
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReviewZero
structure State where
  z0 : ℝ
inductive Op where
  | a0
noncomputable def step : Op → State → State
  | .a0, _ => ⟨(0 : ℝ)⟩
def safe (_x : State) := 0 ≤ (0 : ℝ)
def test (_x : State) := 0 ≤ (0 : ℝ)
theorem result (x : State) :
    (Paths.Always step safe x ↔ test x) ∧
    (Paths.Always step safe x ↔ Paths.Through step safe 0 x) := by
  have allw : Paths.Always step safe x := fun _ => le_refl _
  exact ⟨⟨fun _ => le_refl _, fun _ => allw⟩,
         ⟨fun _ w _ => allw w, fun _ => allw⟩⟩
end ReviewZero
#print axioms ReviewZero.result


namespace ReviewConstant

theorem affine_depth_zero (x : State) (hx : x.z1 = 1) :
    Paths.Always step safe x ↔ Paths.Through step safe 0 x := by
  constructor
  · exact fun h w _ => h w
  · intro h
    apply (result x).1.mpr
    exact ⟨h [] (by decide), by rw [hx]; norm_num⟩

theorem outside_slice :
    ∃ x : State, x.z1 ≠ 1 ∧ Paths.Through step safe 0 x ∧ ¬ Paths.Always step safe x := by
  refine ⟨⟨0,-1⟩, by norm_num, ?_, ?_⟩
  · intro w hw
    cases w with
    | nil => norm_num [Paths.walk, safe]
    | cons _ _ => simp at hw
  · intro h
    have h' := h [.a0]
    norm_num [Paths.walk, safe, step] at h'

#print axioms affine_depth_zero
#print axioms outside_slice

end ReviewConstant

namespace NegativeIndexAudit

def E (s p x y : ℝ) := y^2 - s*x*y + p*x^2

theorem energy (v : ℕ → ℝ) (s p : ℝ)
    (h : ∀ n, v (n+2) = s*v (n+1) - p*v n) (n : ℕ) :
    E s p (v n) (v (n+1)) = p^n * E s p (v 0) (v 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change E s p (v (n+1)) (v (n+2)) = _
    rw [pow_succ', mul_assoc, ← ih, h n]
    unfold E
    ring

/-- A strict bound guaranteeing an actual negative output at the given index. -/
theorem negative_at (v : ℕ → ℝ) (s p r l : ℝ)
    (h : ∀ n, v (n+2) = s*v (n+1) - p*v n) (n : ℕ)
    (hd : 0 < 4*p - s^2) (hl : 0 < l) (hr : r < 0)
    (hbound : 4 * p^n * E s p (v 0) (v 1) < (4*p - s^2)*(l^n*r)^2) :
    l^n*r + v n < 0 := by
  have h₁ : (4*p - s^2)*(v n)^2 ≤ 4 * E s p (v n) (v (n+1)) := by
    unfold E
    nlinarith only [sq_nonneg (2*v (n+1) - s*v n)]
  rw [energy v s p h n, ← mul_assoc] at h₁
  have h₂ := lt_of_mul_lt_mul_left (h₁.trans_lt hbound) hd.le
  have h₃ := mul_neg_of_pos_of_neg (pow_pos hl n) hr
  by_contra! he
  nlinarith only [h₂, he, h₃, mul_nonneg he (show 0 ≤ v n - l^n*r by linarith)]

#print axioms energy
#print axioms negative_at
end NegativeIndexAudit

-- Paper 3A
namespace SpinAudit

/-- The two scalar solutions of the dicyclic relations on the spin summand.
    The relation z*r*z⁻¹ = r⁻¹ is written without divisions. -/
theorem scalar_spin (r z : ℂ) :
    (r^5 = -1 ∧ z^2 = r^5 ∧ z*r*r = z) ↔
       (r = -1 ∧ (z = Complex.I ∨ z = -Complex.I)) := by
  constructor
  · rintro ⟨hr, hz, hc⟩
    have h : z^2 = -1 := hz.trans hr
    have hn : z ≠ 0 := by intro hh; rw [hh] at h; norm_num at h
    have hs : r^2 = 1 := by
      apply mul_left_cancel₀ hn
      rw [sq, ← mul_assoc, hc, mul_one]
    have he : r^5 = r := by calc
      _ = r*(r^2)^2 := by ring
      _ = r := by rw [hs]; ring
    exact ⟨he.symm.trans hr,
      sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans Complex.I_sq.symm)⟩
  · rintro ⟨rfl, h | h⟩ <;> subst z <;> norm_num [Complex.I_sq]

#print axioms scalar_spin
end SpinAudit

-- Paper 3B
namespace StrideAudit

/-- One-based weights are stored as w 1, w 2, ... . -/
theorem prefix_bound (w : ℕ → ℝ) (h₁ : w 1 = 1) (h₂ : w 2 = 0)
    (h : ∀ n : ℕ, 2 ≤ n → 1/((n:ℝ)+1) - 1/(n:ℝ) ≤ w (n+1))
    (m : ℕ) (hm : 1 ≤ m) :
    (1:ℝ)/2 ≤ ∑ i ∈ Finset.range m, w (i+1) := by
  have strong (n : ℕ) (hn : 2 ≤ n) :
      (1:ℝ)/2 + 1/(n:ℝ) ≤ ∑ i ∈ Finset.range n, w (i+1) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.sum_range_succ, h₁, h₂]
    | succ n hn ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [h n hn, ih]
  by_cases h₃ : m = 1
  · subst m; norm_num [h₁]
  · exact le_trans (le_add_of_nonneg_right (by positivity)) (strong m (by omega))

theorem tail_step (n : ℕ) (hn : 2 ≤ n) :
    1/((n:ℝ)+1) - 1/(n:ℝ) = -1/(((n:ℝ)+1)*n) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  field_simp
  ring

#print axioms prefix_bound
#print axioms tail_step
end StrideAudit

-- Paper 5
namespace HidingAudit

/-- Values of one valid inequality at two excluded points and their segment. -/
theorem incompatible (x y b a : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hx : b < x) (hy : b < y) : ¬ a*x + (1-a)*y ≤ b := by
  have hm := mul_nonneg ha.1 (sub_nonneg.mpr (min_le_left x y))
  have hn := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (min_le_right x y))
  linarith only [hm, hn, lt_min hx hy]

/-- An explicit integer witness to a gap greater than any prescribed overhead. -/
theorem gap (h : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ 3*(5*k^2 + 3*k + 5 + h) < 16*k^2 := by
  refine ⟨3*h+13, by omega, ?_⟩
  nlinarith

#print axioms incompatible
#print axioms gap
end HidingAudit

end
