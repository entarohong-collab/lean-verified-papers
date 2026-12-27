module

public import Q3.Paper1BClaims

@[expose] public section


/-!
# Paper 1B, Proposition 3.1 (iii) in the Euclidean norm, and the direct
# Euclidean witness of (2) ⇒ (3) with `T = id` (lines 361 and 393)

`SE l` is the manuscript's `S_λ` read in the standard Euclidean `ℝ⁴`
(`EuclideanSpace ℝ (Fin 4)`, coordinates `p 0, p 1, p 2, p 3` = `x, y, w, t`).
-/

namespace Paper1B
open Filter Topology Recession
noncomputable section

/-- The identity on coordinates, `ℝ⁴` Euclidean → `ℝ⁴` maximum norm. -/
def coord : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] Examples.Space where
  toFun p := (p 0, p 1, p 2, p 3)
  invFun x := WithLp.toLp 2 ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv x := rfl

def coordL : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Examples.Space := coord.toContinuousLinearEquiv

lemma coordL_apply (p : EuclideanSpace ℝ (Fin 4)) : coordL p = (p 0, p 1, p 2, p 3) := rfl

/-- `S_λ` with the same coordinates in the Euclidean `ℝ⁴`. -/
def SE (l : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) := coordL ⁻¹' Examples.S l

lemma abs_coord_le (p : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : |p i| ≤ ‖p‖ := by
  have := PiLp.norm_apply_le p i
  simpa using this

/-- Line 361: `‖p - p'‖₂ = |t - t'| ≤ λ w ≤ λ ‖p‖₂` for every segment in `S_λ`. -/
theorem SE_segment {l : ℝ} (hl : 0 < l) (p q : EuclideanSpace ℝ (Fin 4))
    (h : segment ℝ p q ⊆ SE l) : ‖p - q‖ ≤ l * ‖p‖ := by
  have img : segment ℝ (coordL p) (coordL q) ⊆ Examples.S l := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have m : a • p + b • q ∈ SE l := h ⟨a, b, ha, hb, hab, rfl⟩
    have e : coordL (a • p + b • q) = a • coordL p + b • coordL q := by
      rw [map_add, map_smul, map_smul]
    rw [← e]; exact m
  have hp := left_mem_segment ℝ (coordL p) (coordL q)
  have hq := right_mem_segment ℝ (coordL p) (coordL q)
  have cv : Convex ℝ (segment ℝ (coordL p) (coordL q)) := convex_segment _ _
  have e0 := Examples.coord_const cv Prod.fst (fun _ _ _ _ => rfl)
    (fun _ k => (img k).1) hp hq
  have e1 := Examples.coord_const cv (fun u => u.2.1) (fun _ _ _ _ => rfl)
    (fun _ k => (img k).2.1) hp hq
  have e2 := Examples.coord_const cv (fun u => u.2.2.1) (fun _ _ _ _ => rfl)
    (fun _ k => (img k).2.2.1) hp hq
  simp only [coordL_apply] at e0 e1 e2
  obtain ⟨_, _, _, _, p0, p1, _⟩ := img hp
  obtain ⟨_, _, _, _, q0, q1, _⟩ := img hq
  simp only [coordL_apply] at p0 p1 q0 q1
  have h4 : ∑ i, ‖(p - q).ofLp i‖ ^ 2 = (p 3 - q 3)^2 := by
    rw [Fin.sum_univ_four]; simp [e0, e1, e2]
  have nrm : ‖p - q‖ = |p 3 - q 3| := by
    rw [EuclideanSpace.norm_eq, h4, Real.sqrt_sq_eq_abs]
  have w : p 2 ≤ ‖p‖ := (le_abs_self _).trans (abs_coord_le p 2)
  rw [nrm, abs_le]
  rw [← e2] at q1
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left w hl.le]

/-- Line 388: for `T = id : (ℝ⁴,‖·‖₂) → (ℝ⁴,‖·‖∞)`, `‖T‖ ≤ A = 1` and `‖T⁻¹‖ ≤ B = 2`. -/
theorem id_constants (p : EuclideanSpace ℝ (Fin 4)) :
    ‖coordL p‖ ≤ 1 * ‖p‖ ∧ ‖p‖ ≤ 2 * ‖coordL p‖ := by
  have b0 : |p 0| ≤ ‖coordL p‖ := by
    simp only [coordL_apply, Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have b1 : |p 1| ≤ ‖coordL p‖ := by
    simp only [coordL_apply, Prod.norm_def, Real.norm_eq_abs]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have b2 : |p 2| ≤ ‖coordL p‖ := by
    simp only [coordL_apply, Prod.norm_def, Real.norm_eq_abs]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b3 : |p 3| ≤ ‖coordL p‖ := by
    simp only [coordL_apply, Prod.norm_def, Real.norm_eq_abs]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  constructor
  · rw [one_mul]
    simp only [coordL_apply, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (abs_coord_le p 0) (max_le (abs_coord_le p 1)
      (max_le (abs_coord_le p 2) (abs_coord_le p 3)))
  · have m0 : 0 ≤ ‖coordL p‖ := norm_nonneg _
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs]
    calc Real.sqrt (|p 0|^2 + |p 1|^2 + |p 2|^2 + |p 3|^2)
        ≤ Real.sqrt ((2 * ‖coordL p‖)^2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [mul_le_mul b0 b0 (abs_nonneg _) m0, mul_le_mul b1 b1 (abs_nonneg _) m0,
            mul_le_mul b2 b2 (abs_nonneg _) m0, mul_le_mul b3 b3 (abs_nonneg _) m0]
      _ = 2 * ‖coordL p‖ := Real.sqrt_sq (by positivity)

/-- Proposition 3.1 (iii) in the Euclidean norm, with `D_S` of (1.2). -/
theorem DS_SE_le {l : ℝ} (hl : 0 < l) {R : ℝ} (hR : 0 ≤ R) : DS (SE l) R ≤ l * R := by
  apply DS_le (by positivity)
  intro x y k
  have hx : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (k (left_mem_segment ℝ x y)).2
  exact (SE_segment hl x y (fun z hz => (k hz).1)).trans (mul_le_mul_of_nonneg_left hx hl.le)

/-- `S_λ` itself, in the Euclidean norm (`T = id`), is a witness: closed,
    rational MICP-representable, all convex subsets bounded,
    `‖p-p'‖₂ ≤ λ‖p‖₂` on segments, `D(R) ≤ λR`, and `𝒟` fails. -/
theorem euclid_direct {l : ℝ} (hl : 0 < l) :
    IsClosed (SE l) ∧ Paper.representable (SE l) ∧
    (∀ U : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ U → U ⊆ SE l → Bornology.IsBounded U) ∧
    (∀ p q, segment ℝ p q ⊆ SE l → ‖p - q‖ ≤ l * ‖p‖) ∧
    (∀ R : ℝ, 0 < R → DS (SE l) R ≤ l * R) ∧ ¬ Paper.conclusion (SE l) := by
  refine ⟨(Examples.closed_S l).preimage coordL.continuous,
    MetricCheck.model coordL ((Paper.model_iff _).mpr (Examples.sharp_rep hl)), ?_,
    SE_segment hl, fun R hR => DS_SE_le hl hR.le, ?_⟩
  · intro U cv sub
    rcases U.eq_empty_or_nonempty with e | ⟨p, hp⟩
    · rw [e]; exact Bornology.isBounded_empty
    rw [Metric.isBounded_iff_subset_closedBall p]
    refine ⟨l * ‖p‖, fun q hq => ?_⟩
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact SE_segment hl p q ((cv.segment_subset hp hq).trans sub)
  · intro t
    have k := MetricCheck.pullback coordL.symm ((Paper.conclusion_iff _).mp t)
    have eq : coordL.symm ⁻¹' (coordL ⁻¹' Examples.S l) = Examples.S l := by
      ext x; simp
    rw [SE, eq] at k
    exact Examples.no_decomposition hl k

/-- Completion of (2) ⇒ (3) in the Euclidean norm with `T = id`:
    if (3) fails, `S_λ` itself (in Euclidean coordinates) violates (2). -/
theorem euclid_failure_direct {g : ℝ → ℝ} (bad : ¬ Dips g) :
    ∃ l : ℝ, 0 < l ∧ IsClosed (SE l) ∧ Paper.representable (SE l) ∧
      (∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS (SE l) R ≤ g R) ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ U → U ⊆ SE l → Bornology.IsBounded U) ∧
      ¬ Paper.conclusion (SE l) := by
  unfold Dips at bad
  push Not at bad
  obtain ⟨l, hl, B, b⟩ := bad
  obtain ⟨c, r, bd, _, ds, n⟩ := euclid_direct hl
  refine ⟨l, hl, c, r, ⟨max B 1, fun R hR => ?_⟩, bd, n⟩
  have R1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  exact (ds R (by linarith)).trans (b R (le_trans (le_max_left _ _) hR)).le

end
end Paper1B

#print axioms Paper1B.coordL_apply
#print axioms Paper1B.abs_coord_le
#print axioms Paper1B.id_constants
#print axioms Paper1B.SE_segment
#print axioms Paper1B.DS_SE_le
#print axioms Paper1B.euclid_direct
#print axioms Paper1B.euclid_failure_direct
