module

public import Q3.EuclideanCheck
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section


/-!
# Paper 1B: Corollary 1.4, Proposition 3.1(iii), Theorem 1.3 in one statement,
# the line example, the period of S_par, and the scale constants of Section 2.1

`DS S R` is the manuscript's local segment-length envelope (1.2) in an arbitrary
real normed space:
`D_S(R) = sup {‖x-y‖ : [x,y] ⊆ S ∩ B̄(0,R)}` with `sSup ∅ = 0`.
-/

namespace Paper1B
open Filter Topology Recession
noncomputable section
set_option maxHeartbeats 2400000

section DSdef
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local segment-length envelope `D_S(R)` of (1.2). -/
def DS (S : Set E) (R : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : E, segment ℝ x y ⊆ S ∩ Metric.closedBall 0 R ∧ r = ‖x - y‖}

lemma DS_bdd (S : Set E) (R : ℝ) :
    BddAbove {r : ℝ | ∃ x y : E, segment ℝ x y ⊆ S ∩ Metric.closedBall 0 R ∧ r = ‖x - y‖} := by
  refine ⟨2 * R, ?_⟩
  rintro _ ⟨x, y, h, rfl⟩
  have hx := (h (left_mem_segment ℝ x y)).2
  have hy := (h (right_mem_segment ℝ x y)).2
  rw [mem_closedBall_zero_iff] at hx hy
  linarith [norm_sub_le x y]

lemma le_DS {S : Set E} {R : ℝ} {x y : E} (h : segment ℝ x y ⊆ S ∩ Metric.closedBall 0 R) :
    ‖x - y‖ ≤ DS S R :=
  le_csSup (DS_bdd S R) ⟨x, y, h, rfl⟩

lemma DS_nonneg (S : Set E) (R : ℝ) : 0 ≤ DS S R := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, y, _, rfl⟩
  exact norm_nonneg _

lemma DS_le {S : Set E} {R b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x y : E, segment ℝ x y ⊆ S ∩ Metric.closedBall 0 R → ‖x - y‖ ≤ b) :
    DS S R ≤ b := by
  apply Real.sSup_le _ hb
  rintro _ ⟨x, y, k, rfl⟩
  exact h x y k

/-- `D_S(R)` bounds the diameter of every convex subset of `S ∩ B̄(0,R)`. -/
lemma convex_le_DS {S U : Set E} {R : ℝ} (cv : Convex ℝ U)
    (sub : U ⊆ S ∩ Metric.closedBall 0 R) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖x - y‖ ≤ DS S R :=
  le_DS ((cv.segment_subset hx hy).trans sub)

/-- The hypothesis "`D_S(R) ≤ g(R)` for all sufficiently large `R`" is the
    frozen `Paper.diameters S g`, for every `g ≥ 0` on `(0,∞)`. -/
theorem diameters_iff_DS (S : Set E) (g : ℝ → ℝ) (pos : ∀ r : ℝ, 0 < r → 0 ≤ g r) :
    Paper.diameters S g ↔ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ g R := by
  constructor
  · rintro ⟨B, h⟩
    refine ⟨max B 1, fun R hR => ?_⟩
    have R1 : 1 ≤ R := le_trans (le_max_right _ _) hR
    apply DS_le (pos R (by linarith))
    intro x y k
    rw [← dist_eq_norm]
    exact h R (le_trans (le_max_left _ _) hR) _ (convex_segment x y) k x
      (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)
  · rintro ⟨R₀, h⟩
    refine ⟨R₀, fun r hr U cv sub x hx y hy => ?_⟩
    rw [dist_eq_norm]
    exact (convex_le_DS cv sub hx hy).trans (h r hr)

end DSdef

/-! ## liminf in `EReal` versus a vanishing sequence -/

/-- For `h ≥ 0` eventually, `liminf_{R→∞} h(R) = 0` (in `EReal`, so no junk value
    for unbounded `h`) iff some radii `r_n → ∞` have `h(r_n) → 0`. -/
theorem liminf_eq_zero_iff (h : ℝ → ℝ) (pos : ∀ᶠ R in atTop, 0 ≤ h R) :
    liminf (fun R => ((h R : ℝ) : EReal)) atTop = 0 ↔
      ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n => h (r n)) atTop (𝓝 0) := by
  constructor
  · intro e
    have freq (ε : ℝ) (hε : 0 < ε) : ∃ᶠ R in atTop, h R < ε := by
      have k : liminf (fun R => ((h R : ℝ) : EReal)) atTop < (ε : EReal) := by
        rw [e]; exact_mod_cast hε
      have := frequently_lt_of_liminf_lt (by isBoundedDefault) k
      exact this.mono fun R hR => by exact_mod_cast hR
    have pick (n : ℕ) : ∃ R : ℝ, (n:ℝ) + 1 ≤ R ∧ h R < 1 / ((n:ℝ) + 1) :=
      frequently_atTop.mp (freq _ (by positivity)) _
    choose r hr using pick
    have rt : Tendsto r atTop atTop :=
      tendsto_atTop_mono (fun n => (hr n).1)
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine ⟨r, rt, ?_⟩
    exact squeeze_zero' (rt.eventually pos) (Eventually.of_forall fun n => (hr n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rintro ⟨r, rt, hr⟩
    apply le_antisymm
    · have small (ε : ℝ) (hε : 0 < ε) :
          liminf (fun R => ((h R : ℝ) : EReal)) atTop ≤ (ε : EReal) := by
        apply liminf_le_of_frequently_le'
        rw [frequently_atTop]
        intro a
        obtain ⟨n, k1, k2⟩ := ((rt.eventually (eventually_ge_atTop a)).and
          (hr.eventually (eventually_lt_nhds hε))).exists
        exact ⟨r n, k1, by exact_mod_cast k2.le⟩
      by_contra bad
      push Not at bad
      obtain ⟨ε, hε1, hε2⟩ := EReal.lt_iff_exists_real_btwn.mp bad
      have εpos : (0:ℝ) < ε := by exact_mod_cast hε1
      exact absurd (small ε εpos) (not_le.mpr hε2)
    · apply le_liminf_of_le (by isBoundedDefault)
      exact pos.mono fun R hR => by exact_mod_cast hR

/-! ## Theorem 1.3 as one declaration, with the liminf form -/

/-- Theorem 1.3 (1): every finite-dimensional real normed space. -/
def Cond1 (g : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Set F), IsClosed S → Paper.representable S →
      (∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ g R) → Paper.conclusion S

/-- Theorem 1.3 (2) in `ℝ⁴` with the maximum norm, restricted to sets whose
    convex subsets are all bounded. -/
def Cond2max (g : ℝ → ℝ) : Prop :=
  ∀ S : Set (ℝ × ℝ × ℝ × ℝ), IsClosed S → Paper.representable S →
    (∀ U : Set (ℝ × ℝ × ℝ × ℝ), Convex ℝ U → U ⊆ S → Bornology.IsBounded U) →
      (∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ g R) → Paper.conclusion S

/-- Theorem 1.3 (2) in `ℝ⁴` with the Euclidean norm, same restriction. -/
def Cond2euc (g : ℝ → ℝ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 4)), IsClosed S → Paper.representable S →
    (∀ U : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ U → U ⊆ S → Bornology.IsBounded U) →
      (∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ g R) → Paper.conclusion S

/-- Theorem 1.3 (3), radii form. -/
def Cond3 (g : ℝ → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n => g (r n) / r n) atTop (𝓝 0)

/-- Theorem 1.3 (3), liminf form (in `EReal`). -/
def Cond3liminf (g : ℝ → ℝ) : Prop :=
  liminf (fun R => ((g R / R : ℝ) : EReal)) atTop = 0

/-- The radii version and the `EReal` liminf version of condition (3). -/
theorem condition_three_iff (g : ℝ → ℝ) (pos : ∀ r : ℝ, 0 < r → 0 ≤ g r) :
    Cond3liminf g ↔ Cond3 g :=
  liminf_eq_zero_iff (fun R => g R / R)
    ((eventually_gt_atTop 0).mono fun R hR => div_nonneg (pos R hR) hR.le)

/-- **Theorem 1.3** of Paper 1B in the manuscript's form:
    `D_S` as in (1.2), "finite-dimensional", the maximum and the Euclidean
    norm on `ℝ⁴` in (2), and both the radii form and the liminf form of (3). -/
theorem theorem_1_3 (g : ℝ → ℝ) (pos : ∀ r : ℝ, 0 < r → 0 ≤ g r) :
    (Cond1 g ↔ Cond3 g) ∧ (Cond2max g ↔ Cond3 g) ∧ (Cond2euc g ↔ Cond3 g) ∧
      (Cond3liminf g ↔ Cond3 g) := by
  have one : Cond1 g ↔ Cond3 g := by
    constructor
    · intro f
      apply (Paper.answer g pos).mp
      intro F _ _ _ S c m d
      have : FiniteDimensional ℝ F := FiniteDimensional.of_locallyCompactSpace ℝ
      exact f F S c m ((diameters_iff_DS S g pos).mp d)
    · intro h F _ _ _ S c m d
      have : ProperSpace F := FiniteDimensional.proper_real F
      exact (Paper.answer g pos).mpr h F S c m ((diameters_iff_DS S g pos).mpr d)
  refine ⟨one, ?_, ?_, condition_three_iff g pos⟩
  · constructor
    · intro f
      apply (classification g pos).mp
      apply (local_four_suffice g).mpr
      intro X c m e b
      exact f X c ((Paper.model_iff X).mpr m) b
        ((diameters_iff_DS X g pos).mp ((Paper.diameter_iff X g).mpr e))
    · intro h
      have k := (local_four_suffice g).mp ((classification g pos).mpr h)
      intro X c m b d
      exact k X c ((Paper.model_iff X).mp m)
        ((Paper.diameter_iff X g).mp ((diameters_iff_DS X g pos).mpr d)) b
  · constructor
    · intro f
      apply (dips_iff_sequence g pos).mp
      by_contra bad
      obtain ⟨X, c, m, d, b, n⟩ := MetricCheck.euclidean_failure bad
      exact n (f X c m b ((diameters_iff_DS X g pos).mp d))
    · intro h S c m _ d
      exact one.mpr h _ S c m d

/-! ## Corollary 1.4 -/

/-- **Corollary 1.4**, main sentence. -/
theorem corollary_1_4 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Set F) (hc : IsClosed S) (hr : Paper.representable S)
    (h : liminf (fun R => ((DS S R / R : ℝ) : EReal)) atTop = 0) : Paper.conclusion S := by
  have pos : ∀ r : ℝ, 0 < r → 0 ≤ DS S r := fun r _ => DS_nonneg S r
  have seq := (condition_three_iff (DS S) pos).mp h
  exact (theorem_1_3 (DS S) pos).1.mpr seq F S hc hr ⟨0, fun _ _ => le_rfl⟩

/-- A bound `D_S(R) ≤ C(1+R^α)` with `α < 1` for large `R` gives
    `liminf D_S(R)/R = 0` (any real `C`; the manuscript has `C > 0`, `0 < α < 1`). -/
theorem power_liminf {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set F)
    {C α : ℝ} (hα : α < 1) (hb : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ C * (1 + R ^ α)) :
    liminf (fun R => ((DS S R / R : ℝ) : EReal)) atTop = 0 := by
  obtain ⟨R₀, hb⟩ := hb
  have lim : Tendsto (fun R : ℝ => C * (1 + R ^ α) / R) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun R : ℝ => R ^ (α - 1)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)
      rwa [neg_sub] at this
    have h3 := (h1.add h2).const_mul C
    rw [add_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [Real.rpow_sub_one hR.ne']
    simp only [div_eq_mul_inv]
    ring
  have lim2 : Tendsto (fun R : ℝ => DS S R / R) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ lim
    · filter_upwards [eventually_gt_atTop 0] with R hR
      exact div_nonneg (DS_nonneg S R) hR.le
    · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R₀] with R hR hR₀
      rw [div_le_div_iff₀ hR hR]
      exact mul_le_mul_of_nonneg_right (hb R hR₀) hR.le
  refine (liminf_eq_zero_iff (fun R => DS S R / R)
    ((eventually_gt_atTop 0).mono fun R hR => div_nonneg (DS_nonneg S R) hR.le)).mpr
    ⟨fun n => n, tendsto_natCast_atTop_atTop, lim2.comp tendsto_natCast_atTop_atTop⟩

/-- **Corollary 1.4**, "in particular". -/
theorem corollary_1_4_power {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Set F) (hc : IsClosed S) (hr : Paper.representable S)
    {C α : ℝ} (hα : α < 1) (hb : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ C * (1 + R ^ α)) :
    Paper.conclusion S :=
  corollary_1_4 S hc hr (power_liminf S hα hb)

/-! ## Proposition 3.1 (iii): `D_{S_λ}(R) ≤ λR` -/

theorem DS_S_le {l : ℝ} (hl : 0 < l) {R : ℝ} (hR : 0 ≤ R) : DS (Examples.S l) R ≤ l * R := by
  apply DS_le (by positivity)
  intro x y k
  have hx : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (k (left_mem_segment ℝ x y)).2
  exact (Examples.local_bound hl _ (convex_segment x y) (fun z hz => (k hz).1) x
    (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)).trans
    (mul_le_mul_of_nonneg_left hx hl.le)

/-- **Proposition 3.1 (iii)** in the maximum norm, all three clauses. -/
theorem proposition_3_1_iii {l : ℝ} (hl : 0 < l) :
    (∀ U : Set Examples.Space, Convex ℝ U → U ⊆ Examples.S l → Bornology.IsBounded U) ∧
    (∀ p q : Examples.Space, segment ℝ p q ⊆ Examples.S l → ‖p - q‖ ≤ l * ‖p‖) ∧
    (∀ R : ℝ, 0 < R → DS (Examples.S l) R ≤ l * R) :=
  ⟨fun U cv sub => Examples.each_bounded hl U cv sub,
   fun p q k => Examples.local_bound hl _ (convex_segment p q) k p
     (left_mem_segment ℝ p q) q (right_mem_segment ℝ p q),
   fun _ hR => DS_S_le hl hR.le⟩

/-! ## The line through the origin, and the period of `S_par` -/

/-- Line example of Section 1: `D_S(R) = 2R`, yet `S` is closed, rational
    MICP-representable (`p = d = 0`) and `𝒟(S)` holds. -/
theorem line_example {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) (hv : v ≠ 0) :
    IsClosed (Set.range fun t : ℝ => t • v) ∧ Paper.representable (Set.range fun t : ℝ => t • v) ∧
    (∀ R : ℝ, 0 ≤ R → DS (Set.range fun t : ℝ => t • v) R = 2 * R) ∧
    Paper.conclusion (Set.range fun t : ℝ => t • v) := by
  set L := Set.range fun t : ℝ => t • v with hL
  have eqL : L = ((ℝ ∙ v : Submodule ℝ F) : Set F) := by
    rw [hL, Submodule.span_singleton_eq_range]
  have closed : IsClosed L := by
    rw [eqL]; exact Submodule.closed_of_finiteDimensional _
  have cvx : Convex ℝ L := by rw [eqL]; exact Submodule.convex _
  have per : ∀ x ∈ L, ∀ n : ℕ, x + (n:ℝ) • v ∈ L := by
    rintro _ ⟨t, rfl⟩ n
    exact ⟨t + n, by simp only [add_smul]⟩
  refine ⟨closed, ⟨0, 0, {p | p.1 ∈ L}, closed.preimage continuous_fst,
    fun p hp q hq a b ha hb hab => cvx hp hq ha hb hab, ?_, fun x => ?_⟩, ?_, ?_⟩
  · intro κ _ q
    exact Or.inl (Set.Finite.isBounded
      (Set.Subsingleton.image (fun a _ b _ => Subsingleton.elim a b) _).finite)
  · exact ⟨fun h => ⟨0, 0, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro R hR
    have nv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    apply le_antisymm
    · apply DS_le (by positivity)
      intro x y k
      have hx := mem_closedBall_zero_iff.mp (k (left_mem_segment ℝ x y)).2
      have hy := mem_closedBall_zero_iff.mp (k (right_mem_segment ℝ x y)).2
      linarith [norm_sub_le x y]
    · let a := R / ‖v‖
      have na : ‖a • v‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_mul_cancel₀ R nv.ne'
      have nb : ‖(-a) • v‖ = R := by rw [neg_smul, norm_neg, na]
      have k : segment ℝ (a • v) ((-a) • v) ⊆ L ∩ Metric.closedBall 0 R :=
        (cvx.inter (convex_closedBall 0 R)).segment_subset
          ⟨⟨a, rfl⟩, mem_closedBall_zero_iff.mpr na.le⟩
          ⟨⟨-a, rfl⟩, mem_closedBall_zero_iff.mpr nb.le⟩
      have e : ‖a • v - (-a) • v‖ = 2 * R := by
        rw [neg_smul, sub_neg_eq_add, ← two_smul ℝ (a • v), norm_smul, na]
        norm_num
      rw [← e]
      exact le_DS k
  · exact ⟨∅, {L}, Set.finite_empty, Set.finite_singleton L, by simp,
      by rintro U rfl; exact ⟨closed, v, hv, per⟩, by simp⟩

/-- `S_par` is periodic with period `(1,0)` (remark after Proposition 1.5),
    hence `𝒟(S_par)` with one periodic piece. -/
theorem steps_period :
    (∀ x ∈ Examples.Steps, ∀ n : ℕ, x + (n:ℝ) • ((1:ℝ), (0:ℝ)) ∈ Examples.Steps) ∧
    Paper.conclusion Examples.Steps := by
  have per : ∀ x ∈ Examples.Steps, ∀ n : ℕ, x + (n:ℝ) • ((1:ℝ), (0:ℝ)) ∈ Examples.Steps := by
    rintro x ⟨⟨m, hm⟩, h0, h1⟩ n
    refine ⟨⟨m + n, ?_⟩, ?_, ?_⟩
    · simp [hm]
    · simpa using h0
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  refine ⟨per, ∅, {Examples.Steps}, Set.finite_empty, Set.finite_singleton _, by simp,
    ?_, by simp⟩
  rintro U rfl
  exact ⟨Examples.step_closed, ((1:ℝ), (0:ℝ)), by simp, per⟩

/-! ## Section 2.1: the manuscript's scale constants -/

section Scales
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 2.1** in the manuscript's form (`D_S(R) ≤ g(R)` for `R ≥ R_*`). -/
theorem lemma_2_1 {S : Set E} {g : ℝ → ℝ} {Rs : ℝ}
    (hD : ∀ R : ℝ, Rs ≤ R → DS S R ≤ g R) {R : ℝ} (hR : Rs ≤ R) (hg : g R < R / 2)
    {x y : E} (hseg : segment ℝ x y ⊆ S) (hx : ‖x‖ ≤ R / 2) : ‖x - y‖ ≤ g R := by
  have Rpos : 0 < R := by
    have := DS_nonneg S R
    linarith [hD R hR]
  apply clipped_bound (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    (by positivity) hg hx
  intro z hz hzn
  have hz' : ‖z‖ ≤ R := by linarith
  have sub : segment ℝ x z ⊆ S ∩ Metric.closedBall 0 R := by
    apply Set.subset_inter
    · exact ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz).trans hseg
    · exact (convex_closedBall 0 R).segment_subset
        (mem_closedBall_zero_iff.mpr (by linarith)) (mem_closedBall_zero_iff.mpr hz')
  exact (le_DS sub).trans (hD R hR)

/-- The chain (2.2)/(2.3) with the manuscript's constants `k = ⌊R/(2M)⌋`,
    `R/2 ≥ M(M+1)`, `g(R) ≤ R/(4M²)`. -/
theorem tex_scale {S : Set E} {g : ℝ → ℝ} {Rs : ℝ}
    (hD : ∀ R : ℝ, Rs ≤ R → DS S R ≤ g R) {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : Rs ≤ R)
    (hbig : (M:ℝ) * (M + 1) ≤ R / 2) (hg : g R ≤ R / (4 * (M:ℝ)^2)) :
    (M:ℝ) + 1 ≤ ⌊R / (2 * M)⌋₊ ∧
    (M:ℝ) * ⌊R / (2 * M)⌋₊ ≤ R / 2 ∧ R / 2 < (M:ℝ) * (⌊R / (2 * M)⌋₊ + 1) ∧
    (M:ℝ) * (⌊R / (2 * M)⌋₊ + 1) < 2 * M * ⌊R / (2 * M)⌋₊ ∧
    g R < R / 2 ∧
    ∀ x y : E, segment ℝ x y ⊆ S → ‖x‖ ≤ (M:ℝ) * ⌊R / (2 * M)⌋₊ →
      M * ‖x - y‖ ≤ M * g R ∧ M * g R ≤ R / (4 * M) ∧
      R / (4 * M) < ((⌊R / (2 * M)⌋₊:ℝ) + 1) / 2 ∧
      ((⌊R / (2 * M)⌋₊:ℝ) + 1) / 2 < ⌊R / (2 * M)⌋₊ := by
  set k := ⌊R / (2 * M)⌋₊ with hk
  have Mpos : (0:ℝ) < M := by exact_mod_cast hM
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have Rpos : 0 < R := by nlinarith
  have q : (M:ℝ) + 1 ≤ R / (2 * M) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have k1 : (M:ℝ) + 1 ≤ k := by
    have : M + 1 ≤ k := Nat.le_floor (by exact_mod_cast q)
    exact_mod_cast this
  have low : (k:ℝ) ≤ R / (2 * M) := Nat.floor_le (by positivity)
  have high : R / (2 * M) < k + 1 := Nat.lt_floor_add_one _
  have low' : (M:ℝ) * k ≤ R / 2 := by
    rw [le_div_iff₀ (by positivity)] at low; nlinarith
  have high' : R / 2 < (M:ℝ) * (k + 1) := by
    rw [div_lt_iff₀ (by positivity)] at high; nlinarith
  have kk : (M:ℝ) * (k + 1) < 2 * M * k := by
    nlinarith [mul_lt_mul_of_pos_left (show (1:ℝ) < k by linarith) Mpos]
  have g2 : g R < R / 2 := by
    refine hg.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (M:ℝ)^2 by nlinarith) Rpos.le]
  refine ⟨k1, low', high', kk, g2, fun x y hseg hx => ?_⟩
  have b := lemma_2_1 hD hR g2 hseg (hx.trans low')
  refine ⟨mul_le_mul_of_nonneg_left b Mpos.le, ?_, ?_, ?_⟩
  · calc (M:ℝ) * g R ≤ M * (R / (4 * (M:ℝ)^2)) := mul_le_mul_of_nonneg_left hg Mpos.le
      _ = R / (4 * M) := by field_simp
  · have : R / (4 * M) = (R / (2 * M)) / 2 := by field_simp; ring
    rw [this]; linarith
  · linarith

/-- The manuscript's scales `k_i = ⌊R^{(i)}/(2(i+1))⌋` form a `Good` sequence,
    so the frozen sparse-cover argument runs with the manuscript's constants. -/
theorem tex_good {S : Set E} {g : ℝ → ℝ} {Rs : ℝ} (hD : ∀ R : ℝ, Rs ≤ R → DS S R ≤ g R)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hgr : Tendsto (fun n => g (r n) / r n) atTop (𝓝 0)) :
    ∃ Rk : ℕ → ℝ, (∀ i : ℕ, Rs ≤ Rk i ∧ ((i:ℝ) + 1) * ((i:ℝ) + 2) ≤ Rk i / 2 ∧
        g (Rk i) ≤ Rk i / (4 * ((i:ℝ) + 1)^2)) ∧
      Good S (fun i => ⌊Rk i / (2 * ((i:ℝ) + 1))⌋₊) := by
  have pick (i : ℕ) : ∃ R : ℝ, Rs ≤ R ∧ ((i:ℝ) + 1) * ((i:ℝ) + 2) ≤ R / 2 ∧
      g R ≤ R / (4 * ((i:ℝ) + 1)^2) := by
    have c : (0:ℝ) < 1 / (4 * ((i:ℝ) + 1)^2) := by positivity
    obtain ⟨n, a, b, d⟩ := ((hr.eventually (eventually_ge_atTop (max Rs 1))).and
      ((hr.eventually (eventually_ge_atTop (2 * (((i:ℝ) + 1) * ((i:ℝ) + 2))))).and
      (hgr.eventually (eventually_lt_nhds c)))).exists
    have rpos : 0 < r n := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) a)
    refine ⟨r n, le_trans (le_max_left _ _) a, by linarith, ?_⟩
    rw [div_lt_iff₀ rpos] at d
    rw [le_div_iff₀ (by positivity)]
    have := d.le
    calc g (r n) * (4 * ((i:ℝ) + 1)^2) = (4 * ((i:ℝ) + 1)^2) * g (r n) := by ring
      _ ≤ (4 * ((i:ℝ) + 1)^2) * (1 / (4 * ((i:ℝ) + 1)^2) * r n) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = r n := by field_simp
  choose Rk hRk using pick
  refine ⟨Rk, hRk, ?_⟩
  have sc (i : ℕ) := tex_scale hD (M := i + 1) (by omega) (hRk i).1
    (by push_cast; nlinarith [(hRk i).2.1]) (by push_cast; exact (hRk i).2.2)
  have kge (i : ℕ) : (i:ℝ) + 2 ≤ ⌊Rk i / (2 * ((i:ℝ) + 1))⌋₊ := by
    have := (sc i).1
    push_cast at this
    linarith
  have gr : Tendsto (fun i : ℕ => (i:ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have gr1 : Tendsto (fun i : ℕ => (i:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine ⟨fun i => le_trans (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]) (kge i),
    tendsto_atTop_mono kge gr, ?_⟩
  intro M0 ε hε
  filter_upwards [gr1.eventually (eventually_ge_atTop M0),
    gr1.eventually (eventually_gt_atTop (1 / ε))] with i a b
  intro U cv sub x hx y hy hxn
  set k := ⌊Rk i / (2 * ((i:ℝ) + 1))⌋₊ with hk
  have kpos : (0:ℝ) < k := by linarith [kge i]
  have seg : segment ℝ x y ⊆ S := (cv.segment_subset hx hy).trans sub
  have hx' : ‖x‖ ≤ (((i + 1 : ℕ)):ℝ) * ⌊Rk i / (2 * (((i + 1 : ℕ)):ℝ))⌋₊ := by
    push_cast
    rw [← hk]
    have : M0 * (k:ℝ) ≤ ((i:ℝ) + 1) * k :=
      mul_le_mul_of_nonneg_right (by linarith) kpos.le
    linarith
  obtain ⟨c1, c2, c3, c4⟩ := (sc i).2.2.2.2.2 x y seg hx'
  push_cast at c1 c2 c3 c4
  rw [← hk] at c3 c4
  have m : ((i:ℝ) + 1) * ‖x - y‖ < k := by linarith
  have e2 : 1 < ((i:ℝ) + 1) * ε := by rw [div_lt_iff₀ hε] at b; exact b
  nlinarith [mul_lt_mul_of_pos_left m hε, mul_nonneg (sub_nonneg.2 e2.le) (norm_nonneg (x - y))]

/-- Consequence (a) of Section 2.1 with the manuscript's scales:
    every convex subset of `S` is bounded. -/
theorem tex_bounded {S : Set E} {g : ℝ → ℝ} {Rs : ℝ} (hD : ∀ R : ℝ, Rs ≤ R → DS S R ≤ g R)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hgr : Tendsto (fun n => g (r n) / r n) atTop (𝓝 0))
    (U : Set E) (cv : Convex ℝ U) (sub : U ⊆ S) : Bornology.IsBounded U := by
  obtain ⟨_, _, hk⟩ := tex_good hD hr hgr
  exact hk.bounded cv sub

/-- Positive direction (3) ⇒ (1) of Theorem 1.3 rerun with the manuscript's
    scale constants (`tex_good` in place of the frozen `good_scales`). -/
theorem tex_decomposition [ProperSpace E] {S : Set E} {g : ℝ → ℝ} (cs : IsClosed S)
    (rep : RationalMICP S) {Rs : ℝ} (hD : ∀ R : ℝ, Rs ≤ R → DS S R ≤ g R)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hgr : Tendsto (fun n => g (r n) / r n) atTop (𝓝 0)) : Decomposition S := by
  obtain ⟨_, _, hk⟩ := tex_good hD hr hgr
  obtain ⟨_, _, _, _, cv, rat, eq⟩ := rep
  exact split_iff.mp (sparse_split cs hk (joint_fibers cv) rat eq)

end Scales

end
end Paper1B

#print axioms Paper1B.DS_bdd
#print axioms Paper1B.le_DS
#print axioms Paper1B.DS_nonneg
#print axioms Paper1B.DS_le
#print axioms Paper1B.convex_le_DS
#print axioms Paper1B.diameters_iff_DS
#print axioms Paper1B.liminf_eq_zero_iff
#print axioms Paper1B.condition_three_iff
#print axioms Paper1B.theorem_1_3
#print axioms Paper1B.corollary_1_4
#print axioms Paper1B.power_liminf
#print axioms Paper1B.corollary_1_4_power
#print axioms Paper1B.DS_S_le
#print axioms Paper1B.proposition_3_1_iii
#print axioms Paper1B.line_example
#print axioms Paper1B.steps_period
#print axioms Paper1B.lemma_2_1
#print axioms Paper1B.tex_scale
#print axioms Paper1B.tex_good
#print axioms Paper1B.tex_bounded
#print axioms Paper1B.tex_decomposition
