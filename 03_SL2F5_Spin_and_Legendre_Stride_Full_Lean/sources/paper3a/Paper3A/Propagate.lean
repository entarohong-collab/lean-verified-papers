module

public import Paper3A.SymCert

@[expose] public section


/-!
# Propagation from a seed `X` to `Y_t = X + t V` (paper §3, "Propagation")

All statements are about class functions `G120 → ℂ`; the hypotheses `SeedHyp X V` collect the
finitely many facts that are checked by kernel computation for each concrete seed.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
open Finset

/-! ## Elementary identities for `Λ^j`, `Sym^j` of class functions -/

theorem extPow_zero (f : G120 → ℂ) (g : G120) : extPow 0 f g = 1 := lamSeq_zero _

theorem extPow_one (f : G120 → ℂ) (g : G120) : extPow 1 f g = f g := by
  rw [extPow, lamSeq_one]
  simp

theorem symPow_zero (f : G120 → ℂ) (g : G120) : symPow 0 f g = 1 := symSeq_zero _

theorem symPow_one (f : G120 → ℂ) (g : G120) : symPow 1 f g = f g := by
  rw [symPow, symSeq_one]
  simp

theorem extPow_add_antidiag (f h : G120 → ℂ) (j : ℕ) (g : G120) :
    extPow j (fun x => f x + h x) g = ∑ x ∈ antidiagonal j, extPow x.1 f g * extPow x.2 h g := by
  unfold extPow
  exact lamSeq_add (fun i => f (g ^ i)) (fun i => h (g ^ i)) j

theorem extPow_add (f h : G120 → ℂ) (j : ℕ) (g : G120) :
    extPow j (fun x => f x + h x) g = ∑ p ∈ range (j + 1), extPow p f g * extPow (j - p) h g := by
  rw [extPow_add_antidiag, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem symPow_add (f h : G120 → ℂ) (j : ℕ) (g : G120) :
    symPow j (fun x => f x + h x) g = ∑ p ∈ range (j + 1), symPow p f g * symPow (j - p) h g := by
  unfold symPow
  rw [show (fun i => (fun x => f x + h x) (g ^ i)) = (fun i => f (g ^ i)) + (fun i => h (g ^ i))
    from rfl, symSeq_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-! ## The family `Y_t = X + t V` -/

/-- `Y_t = X + t V` as a class function. -/
def Yt (X V : G120 → ℂ) (t : ℕ) : G120 → ℂ := fun g => X g + (t : ℂ) * V g

theorem Yt_zero (X V : G120 → ℂ) : Yt X V 0 = X := by
  funext g
  simp [Yt]

theorem Yt_succ (X V : G120 → ℂ) (t : ℕ) : Yt X V (t + 1) = fun g => Yt X V t g + V g := by
  funext g
  simp only [Yt]
  push_cast
  ring

/-- The finitely many facts about a seed `X` (and `V`) used by the propagation argument. -/
structure SeedHyp (X V : G120 → ℂ) : Prop where
  palX : ∀ g, IsPal (fun j => extPow j X g) 8
  palV : ∀ g, IsPal (fun j => extPow j V g) 6
  genV : IsGenuine V
  symX : ∀ j, 2 ≤ j → IsGenuine (symPow j X)
  symV : ∀ j, IsGenuine (symPow j V)
  xSymV : ∀ j, 1 ≤ j → IsGenuine (fun g => X g * symPow j V g)
  x2 : IsGenuine (fun g => X g * X g)
  x3 : IsGenuine (fun g => X g * X g * X g)
  xV : IsGenuine (fun g => X g * V g)
  xLamV : ∀ q, 1 ≤ q → q ≤ 5 → IsGenuine (fun g => X g * extPow q V g)
  lamV : ∀ q, q ≤ 6 → IsGenuine (extPow q V)
  lamX : ∀ j, 2 ≤ j → j ≤ 6 → IsGenuine (extPow j X)
  l2V2X : IsGenuine (fun g => extPow 2 X g * V g + 2 * X g)
  l2VX : IsGenuine (fun g => extPow 2 X g * V g + X g)

variable {X V : G120 → ℂ}

theorem SeedHyp.palY (H : SeedHyp X V) :
    ∀ t g, IsPal (fun j => extPow j (Yt X V t) g) (8 + 6 * t) := by
  intro t
  induction t with
  | zero =>
    intro g
    rw [Yt_zero]
    simpa using H.palX g
  | succ t ih =>
    intro g
    rw [Yt_succ]
    have hc := pal_conv _ _ _ _ (ih g) (H.palV g)
    have e : (fun j => extPow j (fun x => Yt X V t x + V x) g) =
        (fun n => ∑ x ∈ antidiagonal n, extPow x.1 (Yt X V t) g * extPow x.2 V g) :=
      funext (fun j => extPow_add_antidiag _ _ j g)
    rw [e, show 8 + 6 * (t + 1) = 8 + 6 * t + 6 by ring]
    exact hc

/-! ## Tensor powers -/

theorem SeedHyp.tens (H : SeedHyp X V) (t : ℕ) :
    ∀ j, 2 ≤ j → IsGenuine (tensPow j (Yt X V t)) := by
  have h2 : IsGenuine (fun g => Yt X V t g ^ 2) :=
    ((H.x2.add (H.xV.nsmul (2 * t))).add ((H.genV.mul H.genV).nsmul (t * t))).congr
      (fun g => by simp only [Yt]; push_cast; ring)
  have h3 : IsGenuine (fun g => Yt X V t g ^ 3) :=
    (((H.x3.add ((H.x2.mul H.genV).nsmul (3 * t))).add
      ((H.xV.mul H.genV).nsmul (3 * t * t))).add
      (((H.genV.mul H.genV).mul H.genV).nsmul (t * t * t))).congr
      (fun g => by simp only [Yt]; push_cast; ring)
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    unfold tensPow
    by_cases hj2 : j = 2
    · subst hj2; exact h2
    by_cases hj3 : j = 3
    · subst hj3; exact h3
    have hrec := ih (j - 2) (by omega) (by omega)
    unfold tensPow at hrec
    exact (hrec.mul h2).congr (fun g => by
      rw [← pow_add, show j - 2 + 2 = j by omega])

/-! ## Symmetric powers -/

theorem SeedHyp.sym (H : SeedHyp X V) (t : ℕ) :
    ∀ j, 2 ≤ j → IsGenuine (symPow j (Yt X V t)) := by
  induction t with
  | zero => rw [Yt_zero]; exact H.symX
  | succ t ih =>
    intro j hj
    rw [Yt_succ]
    have hs : IsGenuine (fun g => ∑ p ∈ range (j + 1), symPow p (Yt X V t) g * symPow (j - p) V g) := by
      apply IsGenuine.sum
      intro p hp
      have hpj : p ≤ j := by have := mem_range.mp hp; omega
      rcases Nat.lt_or_ge p 2 with hp2 | hp2
      · interval_cases p
        · exact (H.symV j).congr (fun g => by rw [symPow_zero, one_mul, Nat.sub_zero])
        · have h1 := H.xSymV (j - 1) (by omega)
          have h2 := (H.genV.mul (H.symV (j - 1))).nsmul t
          exact (h1.add h2).congr (fun g => by rw [symPow_one]; simp only [Yt]; ring)
      · exact (ih p hp2).mul (H.symV (j - p))
    exact hs.congr (fun g => (symPow_add _ _ j g).symm)

/-! ## Exterior powers -/

theorem SeedHyp.extV_big (H : SeedHyp X V) (g : G120) (q : ℕ) (hq : 6 < q) : extPow q V g = 0 :=
  (H.palV g).1 q hq

theorem SeedHyp.extV_six (H : SeedHyp X V) (g : G120) : extPow 6 V g = 1 := by
  have := (H.palV g).2 6 le_rfl
  simp only [Nat.sub_self] at this
  rw [← this, extPow_zero]

theorem SeedHyp.extV_five (H : SeedHyp X V) (g : G120) : extPow 5 V g = V g := by
  have := (H.palV g).2 5 (by norm_num)
  simp only at this
  rw [← this, show 6 - 5 = 1 by norm_num, extPow_one]

theorem SeedHyp.extX_seven (H : SeedHyp X V) (g : G120) : extPow 7 X g = X g := by
  have := (H.palX g).2 7 (by norm_num)
  simp only at this
  rw [← this, show 8 - 7 = 1 by norm_num, extPow_one]

/-- One step of the `Λ` induction. -/
theorem SeedHyp.lam_step (H : SeedHyp X V) (t : ℕ)
    (hL : ∀ j, 2 ≤ j → j + 2 ≤ 8 + 6 * t → IsGenuine (extPow j (Yt X V t)))
    (hP : IsGenuine (fun g => extPow 2 (Yt X V t) g * V g + Yt X V t g)) :
    (∀ j, 2 ≤ j → j + 2 ≤ 8 + 6 * (t + 1) → IsGenuine (extPow j (Yt X V (t + 1)))) ∧
    IsGenuine (fun g => extPow 2 (Yt X V (t + 1)) g * V g + Yt X V (t + 1) g) := by
  set Y := Yt X V t with hY
  -- the main estimate for `2 j ≤ M + 6`
  have hA : ∀ j, 2 ≤ j → 2 * j ≤ 8 + 6 * t + 6 →
      IsGenuine (fun g => ∑ p ∈ range (j + 1), extPow p Y g * extPow (j - p) V g) := by
    intro j hj2 hjM
    by_cases hj7 : j = 7
    · subst hj7
      have hmid : IsGenuine (fun g => extPow 3 Y g * extPow 4 V g + extPow 4 Y g * extPow 3 V g +
          extPow 5 Y g * extPow 2 V g + extPow 6 Y g * extPow 1 V g) :=
        ((((hL 3 (by norm_num) (by omega)).mul (H.lamV 4 (by norm_num))).add
          ((hL 4 (by norm_num) (by omega)).mul (H.lamV 3 (by norm_num)))).add
          ((hL 5 (by norm_num) (by omega)).mul (H.lamV 2 (by norm_num)))).add
          ((hL 6 (by norm_num) (by omega)).mul (H.lamV 1 (by norm_num)))
      have hend : IsGenuine (fun g => extPow 2 Y g * V g + Y g + extPow 7 Y g) := by
        rcases Nat.eq_zero_or_pos t with ht | ht
        · subst ht
          refine H.l2V2X.congr (fun g => ?_)
          rw [hY, Yt_zero, H.extX_seven g]
          ring
        · exact hP.add (hL 7 (by norm_num) (by omega))
      refine (hend.add hmid).congr (fun g => ?_)
      simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.reduceAdd, zero_add]
      rw [H.extV_big g 7 (by norm_num), H.extV_six g, H.extV_five g]
      simp only [extPow_zero, extPow_one]
      ring
    · apply IsGenuine.sum
      intro p hp
      have hpj : p ≤ j := by have := mem_range.mp hp; omega
      by_cases hq : 6 < j - p
      · exact IsGenuine.zero.congr (fun g => by rw [H.extV_big g _ hq, mul_zero])
      push Not at hq
      rcases Nat.lt_or_ge p 2 with hp2 | hp2
      · interval_cases p
        · exact (H.lamV j (by omega)).congr (fun g => by rw [extPow_zero, one_mul, Nat.sub_zero])
        · have h1 := H.xLamV (j - 1) (by omega) (by omega)
          have h2 := (H.genV.mul (H.lamV (j - 1) (by omega))).nsmul t
          exact (h1.add h2).congr (fun g => by rw [extPow_one, hY]; simp only [Yt]; ring)
      · exact (hL p hp2 (by omega)).mul (H.lamV (j - p) hq)
  constructor
  · intro j hj2 hjM
    rw [Yt_succ]
    have hpal := H.palY (t + 1)
    by_cases hsmall : 2 * j ≤ 8 + 6 * t + 6
    · exact (hA j hj2 hsmall).congr (fun g => (extPow_add _ _ j g).symm)
    · set j' := 8 + 6 * t + 6 - j with hj'
      have hA' := hA j' (by omega) (by omega)
      refine hA'.congr (fun g => ?_)
      rw [← extPow_add]
      have := (hpal g).2 j (by omega)
      rw [Yt_succ] at this
      simp only at this
      rw [show 8 + 6 * (t + 1) - j = j' by omega] at this
      exact this
  · have e2 : ∀ g, extPow 2 (fun x => Y x + V x) g = extPow 2 V g + Y g * V g + extPow 2 Y g := by
      intro g
      rw [extPow_add]
      simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.reduceAdd, zero_add]
      rw [extPow_zero, extPow_one, extPow_one, extPow_zero]
      ring
    have hG := ((((hP.add ((H.lamV 2 (by norm_num)).mul H.genV)).add (H.xV.mul H.genV)).add
      (((H.genV.mul H.genV).mul H.genV).nsmul t)).add H.genV)
    refine hG.congr (fun g => ?_)
    rw [Yt_succ]
    simp only
    rw [e2 g, hY]
    simp only [Yt]
    ring

theorem SeedHyp.lam (H : SeedHyp X V) (t : ℕ) :
    (∀ j, 2 ≤ j → j + 2 ≤ 8 + 6 * t → IsGenuine (extPow j (Yt X V t))) ∧
    IsGenuine (fun g => extPow 2 (Yt X V t) g * V g + Yt X V t g) := by
  induction t with
  | zero =>
    rw [Yt_zero]
    exact ⟨fun j hj2 hj => H.lamX j hj2 (by omega), H.l2VX⟩
  | succ t ih => exact H.lam_step t ih.1 ih.2

/-- Propagation: every `Y_t = X + t V` has all tensor and symmetric powers (`j ≥ 2`) and all
exterior powers `2 ≤ j ≤ deg - 2` genuine. -/
theorem SeedHyp.propagate (H : SeedHyp X V) (t : ℕ) :
    (∀ j, 2 ≤ j → IsGenuine (tensPow j (Yt X V t))) ∧
    (∀ j, 2 ≤ j → IsGenuine (symPow j (Yt X V t))) ∧
    (∀ j, 2 ≤ j → j + 2 ≤ 8 + 6 * t → IsGenuine (extPow j (Yt X V t))) :=
  ⟨H.tens t, H.sym t, (H.lam t).1⟩

end Paper3A
