module

public import Q3.PaperCheck
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section


/-!
# Exact criterion in Euclidean spaces
Transport the obstruction along a linear homeomorphism and rescale its coefficient.
The statement uses only EuclideanSpace over the reals with its usual norm.
-/

namespace MetricCheck
open Recession Filter Topology
noncomputable section
set_option maxHeartbeats 2400000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma model (e : F ≃L[ℝ] E) {S : Set E} (h : Paper.representable S) :
    Paper.representable (e ⁻¹' S) := by
  obtain ⟨p,d,M,c,v,t,b⟩ := h
  let f := fun a : F × Paper.R p × Paper.R d => (e a.1,a.2)
  have eq : {z | ∃ x y, (x,y,z) ∈ f ⁻¹' M} = {z | ∃ x y, (x,y,z) ∈ M} := by
    ext z
    constructor
    · rintro ⟨x,y,u⟩; exact ⟨e x,y,u⟩
    · rintro ⟨x,y,u⟩
      exact ⟨e.symm x,y,by change (e (e.symm x),y,z) ∈ M; rwa [e.apply_symm_apply]⟩
  refine ⟨p,d,f ⁻¹' M,c.preimage (e.continuous.comp continuous_fst |>.prodMk continuous_snd),
    ?_,by rw [eq]; exact t,fun x => b (e x)⟩
  intro x hx y hy a b ha hb w
  have g := v (show f x ∈ M from hx) (show f y ∈ M from hy) ha hb w
  change f (a • x+b • y) ∈ M
  have r : f (a • x+b • y)=a • f x+b • f y := by
    apply Prod.ext
    · change e (a • x.1+b • y.1)=a • e x.1+b • e y.1
      rw [map_add,map_smul,map_smul]
    · rfl
  rwa [r]

lemma pullback (e : F ≃L[ℝ] E) {S : Set E} (h : Decomposition S) :
    Decomposition (e ⁻¹' S) := by
  obtain ⟨C,fin,ok,k⟩ := split_iff.mpr h
  apply split_iff.mp
  refine ⟨(fun U => e ⁻¹' U) '' C,fin.image _,?_,?_⟩
  · rintro _ ⟨U,m,rfl⟩
    obtain ⟨s,t⟩ := ok U m
    refine ⟨fun _ a => s a,?_⟩
    rcases t with ⟨c,b⟩|⟨c,d,ne,g⟩
    · exact .inl ⟨e.toHomeomorph.isCompact_preimage.mpr c,b.linear_preimage e.toLinearEquiv.toLinearMap⟩
    · refine .inr ⟨c.preimage e.continuous,e.symm d,?_,?_⟩
      · exact fun z => ne (e.symm.injective (z.trans (map_zero e.symm).symm))
      · intro x hx n
        change e (x+(n:ℝ) • e.symm d) ∈ U
        rw [map_add,map_smul,e.apply_symm_apply]
        exact g _ hx n
  · intro x hx
    obtain ⟨U,m,a⟩ := k _ hx
    exact ⟨_,⟨U,m,rfl⟩,a⟩

lemma bound (e : F ≃L[ℝ] E) : ∃ A : ℝ, 0 < A ∧ ∀ x : F, ‖e x‖ ≤ A*‖x‖ := by
  let T := e.toContinuousLinearMap
  exact ⟨‖T‖+1,by positivity,fun x => (T.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma equiv_four : Nonempty (Euclid 4 ≃L[ℝ] Examples.Space) := by
  apply FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
  simp [Euclid,Examples.Space,Module.finrank_prod]

/-- A Euclidean counterexample at each prescribed linear coefficient. -/
theorem euclidean_sharp (l : ℝ) (hl : 0 < l) :
    ∃ S : Set (Euclid 4), IsClosed S ∧ Paper.representable S ∧
      (∀ U : Set (Euclid 4), Convex ℝ U → U ⊆ S → Bornology.IsBounded U ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ l*‖x‖) ∧ ¬ Paper.conclusion S := by
  obtain ⟨e⟩ := equiv_four
  obtain ⟨A,pa,a⟩ := bound e
  obtain ⟨B,pb,b⟩ := bound e.symm
  let m := l/(B*A)
  have pm : 0 < m := by unfold m; positivity
  obtain ⟨S,c,r,g,h⟩ := Paper.sharp m pm
  refine ⟨e ⁻¹' S,c.preimage e.continuous,model e r,?_,?_⟩
  · intro U cv sub
    obtain ⟨d,t⟩ := g (e '' U) (cv.linear_image e.toLinearEquiv.toLinearMap)
      (by rintro _ ⟨x,hx,rfl⟩; exact sub hx)
    have q : U ⊆ e.symm '' (e '' U) :=
      fun x hx => ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩
    refine ⟨(e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image d).subset q,?_⟩
    intro x hx y hy
    have k := t _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have v := b (e x-e y)
    rw [map_sub,e.symm_apply_apply,e.symm_apply_apply] at v
    have eq : m*(B*A) = l := div_mul_cancel₀ l (by positivity)
    calc
      ‖x-y‖ ≤ B*‖e x-e y‖ := v
      _ ≤ B*(m*‖e x‖) := mul_le_mul_of_nonneg_left k pb.le
      _ ≤ B*(m*(A*‖x‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (a x) pm.le) pb.le
      _ = l*‖x‖ := by rw [← eq]; ring
  · intro t
    have k := pullback e.symm ((Paper.conclusion_iff _).mp t)
    have eq : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
    rw [eq] at k
    exact h ((Paper.conclusion_iff _).mpr k)

theorem euclidean_failure {g : ℝ → ℝ} (bad : ¬ Dips g) :
    ∃ S : Set (Euclid 4), IsClosed S ∧ Paper.representable S ∧ Paper.diameters S g ∧
      (∀ U : Set (Euclid 4), Convex ℝ U → U ⊆ S → Bornology.IsBounded U) ∧
      ¬ Paper.conclusion S := by
  unfold Dips at bad
  push Not at bad
  obtain ⟨l,hl,B,b⟩ := bad
  obtain ⟨X,c,r,t,d⟩ := euclidean_sharp l hl
  refine ⟨X,c,r,(Paper.diameter_iff _ _).mpr ?_,fun U cv sub => (t U cv sub).1,d⟩
  refine ⟨B,?_⟩
  intro R hr U cv sub x hx y hy z _
  exact ((t U cv sub).2 x hx y hy).trans
    ((mul_le_mul_of_nonneg_left z hl.le).trans (b R hr).le)

/-- The exact classification using only ordinary Euclidean spaces,
    the paper's coordinate order, and the usual distance in metric balls. -/
theorem euclidean_answer (g : ℝ → ℝ) (pos : ∀ r : ℝ, 0 < r → 0 ≤ g r) :
    (∀ (n : ℕ) (S : Set (Euclid n)), IsClosed S → Paper.representable S →
      Paper.diameters S g → Paper.conclusion S) ↔
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      Tendsto (fun n => g (r n)/r n) atTop (𝓝 0) := by
  constructor
  · intro f
    apply (dips_iff_sequence g pos).mp
    by_contra bad
    obtain ⟨X,c,r,e,_,d⟩ := euclidean_failure bad
    exact d (f 4 X c r e)
  · intro h n
    exact (Paper.answer g pos).mpr h (Euclid n)

end
end MetricCheck

#print axioms MetricCheck.model
#print axioms MetricCheck.pullback
#print axioms MetricCheck.bound
#print axioms MetricCheck.equiv_four
#print axioms MetricCheck.euclidean_sharp
#print axioms MetricCheck.euclidean_failure
#print axioms MetricCheck.euclidean_answer
