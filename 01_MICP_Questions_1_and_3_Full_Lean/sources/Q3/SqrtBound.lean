module

public import Q3.StrictGrowth

@[expose] public section


/-!
# Explicit sqrt(R) bound and epsilon-step bound (Paper 1B, Proposition 1.5)
S = {(m,t) in Z x R : 0 <= t, t^2 <= m} (= Examples.Steps), maximum norm on R x R.
D_S(R) = sup{||x-y|| : [x,y] subset S cap B_bar(0,R)} (0 if empty).
-/

namespace Examples
noncomputable section

/-- Local segment-length envelope D_S(R) on closed ball B_bar(0,R). -/
def DS (S : Set Plane) (R : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : Plane, segment ℝ x y ⊆ S ∩ Metric.closedBall 0 R ∧ r = ‖x - y‖}

/-- Points on a segment in S share the first coordinate and satisfy 0 <= t, t^2 <= ||x||. -/
lemma steps_seg_aux {x y p : Plane} (h : segment ℝ x y ⊆ Steps) (hp : p ∈ segment ℝ x y) :
    p.1 = x.1 ∧ 0 ≤ p.2 ∧ p.2 ^ 2 ≤ ‖p‖ := by
  have hx : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  have e : p.1 = x.1 := coord_const (convex_segment x y) Prod.fst (fun _ _ _ _ => rfl)
    (fun _ q => (h q).1) hp hx
  refine ⟨e, (h hp).2.1, ?_⟩
  refine (h hp).2.2.trans ?_
  rw [Prod.norm_def]; exact (le_abs_self _).trans (le_max_left _ _)

theorem steps_segment_sqrt (R : ℝ) {x y : Plane}
    (h : segment ℝ x y ⊆ Steps ∩ Metric.closedBall 0 R) : ‖x - y‖ ≤ Real.sqrt R := by
  have h0 : segment ℝ x y ⊆ Steps := fun p hp => (h hp).1
  have hx : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  have hy : y ∈ segment ℝ x y := right_mem_segment ℝ x y
  have aux : ∀ p : Plane, p ∈ segment ℝ x y → 0 ≤ p.2 ∧ p.2 ≤ Real.sqrt R := by
    intro p hp
    obtain ⟨_, n, a⟩ := steps_seg_aux h0 hp
    have h2 : ‖p‖ ≤ R := by simpa using (h hp).2
    exact ⟨n, (le_abs_self _).trans (Real.abs_le_sqrt (a.trans h2))⟩
  have eq : x.1 = y.1 := (steps_seg_aux h0 hy).1.symm
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, eq, sub_self, norm_zero, Real.norm_eq_abs,
    max_eq_right (abs_nonneg (x.2 - y.2))]
  rw [abs_le]
  constructor <;> linarith [aux x hx, aux y hy]

/-- Proposition 1.5: in the maximum norm, D_S(R) <= sqrt(R) for all R >= 0. -/
theorem steps_DS_le_sqrt (R : ℝ) (_hR : 0 ≤ R) : DS Steps R ≤ Real.sqrt R := by
  apply Real.sSup_le _ (Real.sqrt_nonneg R)
  rintro r ⟨x, y, h, rfl⟩
  exact steps_segment_sqrt R h

/-- Vanishing-ratio step bound: for [x,y] subset S and eps > 0, ||x-y|| <= eps*||x|| + 1/(4*eps). -/
theorem steps_segment_step_bound {ε : ℝ} (he : 0 < ε) {x y : Plane}
    (h : segment ℝ x y ⊆ Steps) : ‖x - y‖ ≤ ε * ‖x‖ + 1 / (4 * ε) := by
  have hx : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  have hy : y ∈ segment ℝ x y := right_mem_segment ℝ x y
  have eq : x.1 = y.1 := (steps_seg_aux h hy).1.symm
  have aux : ∀ p : Plane, p ∈ segment ℝ x y → 0 ≤ p.2 ∧ p.2 ≤ ε * ‖x‖ + 1 / (4 * ε) := by
    intro p hp
    obtain ⟨e, n, a⟩ := steps_seg_aux h hp
    have a' : p.2 ^ 2 ≤ ‖x‖ := by
      refine (h hp).2.2.trans ?_
      rw [e, Prod.norm_def]; exact (le_abs_self _).trans (le_max_left _ _)
    have b : p.2 ≤ ε * p.2 ^ 2 + 1 / (4 * ε) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (2 * ε * p.2 - 1)]
    exact ⟨n, b.trans (add_le_add_left (mul_le_mul_of_nonneg_left a' he.le) _)⟩
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, eq, sub_self, norm_zero, Real.norm_eq_abs,
    max_eq_right (abs_nonneg (x.2 - y.2))]
  rw [abs_le]
  constructor <;> linarith [aux x hx, aux y hy]

end
end Examples

#print axioms Examples.steps_segment_sqrt
#print axioms Examples.steps_DS_le_sqrt
#print axioms Examples.steps_segment_step_bound
