module

public import Q3.Standalone

@[expose] public section


/-!
# Statement check for the question in Section 7
Uses the paper's ordering of variables, matrix images, metric boundedness,
clipped balls, explicit period and finite-union conditions.
-/

namespace Paper
open Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d p : ℕ}

abbrev R (d : ℕ) := Fin d → ℝ

/-- The linear image test for rational unboundedness. Translations
    do not change either boundedness or a direction of recession. -/
def indexTest (I : Set (R d)) : Prop :=
  ∀ (κ : Type) [Fintype κ] (q : κ → Fin d → ℚ),
    let J := (fun z : R d => fun j => ∑ i, (q j i:ℝ)*z i) '' I
    Bornology.IsBounded J ∨ ∃ u : κ → ℤ, u ≠ 0 ∧
      ∀ z ∈ J, ∀ t : ℝ, 0 ≤ t → (fun j => z j + t*(u j:ℝ)) ∈ J

/-- Coordinates are (x,y,z) in the order of the paper. -/
def representable (S : Set E) : Prop :=
  ∃ p d : ℕ, ∃ M : Set (E × R p × R d), IsClosed M ∧ Convex ℝ M ∧
    indexTest {z | ∃ x y, (x,y,z) ∈ M} ∧
    ∀ x, x ∈ S ↔ ∃ y : R p, ∃ z : Fin d → ℤ, (x,y,fun i => (z i:ℝ)) ∈ M

def conclusion (S : Set E) : Prop :=
  ∃ C P : Set (Set E), C.Finite ∧ P.Finite ∧
    (∀ U ∈ C, IsCompact U ∧ Convex ℝ U) ∧
    (∀ U ∈ P, IsClosed U ∧ ∃ v : E, v ≠ 0 ∧
      ∀ x ∈ U, ∀ n : ℕ, x+(n:ℝ) • v ∈ U) ∧ S=(⋃₀ C) ∪ (⋃₀ P)

def diameters (S : Set E) (g : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ r : ℝ, B ≤ r → ∀ U : Set E, Convex ℝ U →
    U ⊆ S ∩ Metric.closedBall 0 r → ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ g r

theorem bounded_iff {κ : Type} [Fintype κ] (I : Set (κ → ℝ)) :
    Bornology.IsBounded I ↔ Recession.BoxBound I := by
  rw [Metric.isBounded_iff_subset_closedBall (0:κ → ℝ)]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,?_⟩
    intro z hz i
    have k := h hz
    rw [Metric.mem_closedBall,dist_zero_right] at k
    simpa using (norm_le_pi_norm z i).trans k
  · rintro ⟨b,h⟩
    refine ⟨max b 0,?_⟩
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_right b 0)]
    intro i
    simpa using (h z hz i).trans (le_max_left b 0)

theorem index_iff (I : Set (R d)) :
    indexTest I ↔ Recession.RationallyUnbounded I := by
  rw [← Recession.linear_test_iff]
  constructor
  · intro h κ _ f t zero
    obtain ⟨q,e⟩ := t
    have a : f = fun z : R d => fun j => ∑ i, (q j i:ℝ)*z i := by
      funext z j; rw [e,zero]; simp
    rw [a]
    exact (h κ q).imp (bounded_iff _).mp id
  · intro h κ _ q
    let f := fun z : R d => fun j => ∑ i, (q j i:ℝ)*z i
    have zero : f 0 = 0 := by funext j; simp [f]
    have t : Recession.RationalMatrix f := ⟨q,fun z j => by rw [zero]; simp [f]⟩
    exact (h κ f t zero).imp (bounded_iff _).mpr id

theorem model_iff (S : Set E) : representable S ↔ Recession.RationalMICP S := by
  constructor
  · rintro ⟨p,d,M,c,v,t,b⟩
    let f := fun a : (E × R d) × R p => (a.1.1,a.2,a.1.2)
    refine ⟨d,p,f ⁻¹' M,c.preimage (show Continuous f by unfold f; fun_prop),?_,
      (index_iff _).mp t,?_⟩
    · intro x hx y hy a b ha hb e
      exact v (show f x ∈ M from hx) (show f y ∈ M from hy) ha hb e
    · ext x
      rw [b]; exact exists_comm
  · rintro ⟨d,p,K,c,v,t,b⟩
    let f := fun a : E × R p × R d => ((a.1,a.2.2),a.2.1)
    refine ⟨p,d,f ⁻¹' K,c.preimage (show Continuous f by unfold f; fun_prop),?_,
      (index_iff _).mpr t,?_⟩
    · intro x hx y hy a b ha hb e
      exact v (show f x ∈ K from hx) (show f y ∈ K from hy) ha hb e
    · intro x
      rw [b]; exact exists_comm

theorem conclusion_iff (S : Set E) : conclusion S ↔ Recession.Decomposition S := Iff.rfl

theorem diameter_iff (S : Set E) (g : ℝ → ℝ) :
    diameters S g ↔ Recession.LocalEnvelope S g := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨B,?_⟩
    intro r hr U cv sub x hx y hy a b
    rw [← dist_eq_norm]
    have vc : Convex ℝ (Metric.closedBall (0:E) r) := by
      intro v hv w hw j k hj hk e
      simp only [Metric.mem_closedBall,dist_zero_right] at hv hw ⊢
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hj,
        abs_of_nonneg hk]
      exact (add_le_add (mul_le_mul_of_nonneg_left hv hj) (mul_le_mul_of_nonneg_left hw hk)).trans
        (by rw [← add_mul,e,one_mul])
    exact h r hr _ (cv.inter vc)
      (fun _ m => ⟨sub m.1,m.2⟩) x ⟨hx,by simpa using a⟩ y ⟨hy,by simpa using b⟩
  · rintro ⟨B,h⟩
    refine ⟨B,?_⟩
    intro r hr U cv sub x hx y hy
    rw [dist_eq_norm]
    exact h r hr U cv (fun _ m => (sub m).1) x hx y hy
      (by simpa using (sub hx).2) (by simpa using (sub hy).2)

/-- End-to-end statement in the original coordinate order, with
    actual metric balls and one-sided periodicity. -/
theorem answer (g : ℝ → ℝ) (pos : ∀ r : ℝ, 0 < r → 0 ≤ g r) :
    (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
      (S : Set F), IsClosed S → representable S → diameters S g → conclusion S) ↔
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      Tendsto (fun n => g (r n)/r n) atTop (𝓝 0) := by
  rw [← Recession.classification g pos]
  constructor
  · intro f F _ _ _ S c m h
    exact (conclusion_iff S).mp
      (f F S c ((model_iff S).mpr m) ((diameter_iff S g).mpr h))
  · intro f F _ _ _ S c m h
    exact (conclusion_iff S).mpr
      (f F S c ((model_iff S).mp m) ((diameter_iff S g).mp h))

theorem strict : ∃ S : Set (ℝ × ℝ), IsClosed S ∧ representable S ∧
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ U : Set (ℝ × ℝ), Convex ℝ U → U ⊆ S →
      ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ ε*‖x‖+B) ∧
    ¬ (∃ B : ℝ, ∀ U : Set (ℝ × ℝ), Convex ℝ U → U ⊆ S →
      ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ B) ∧ conclusion S := by
  obtain ⟨S,c,m,h,n,k⟩ := Examples.strict_relaxation
  exact ⟨S,c,(model_iff _).mpr m,h,n,(conclusion_iff _).mpr k⟩

theorem sharp (l : ℝ) (hl : 0 < l) :
    ∃ S : Set (ℝ × ℝ × ℝ × ℝ), IsClosed S ∧ representable S ∧
      (∀ U : Set (ℝ × ℝ × ℝ × ℝ), Convex ℝ U → U ⊆ S → Bornology.IsBounded U ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ l*‖x‖) ∧ ¬ conclusion S := by
  obtain ⟨S,c,m,h,k⟩ := Examples.sharpness l hl
  exact ⟨S,c,(model_iff _).mpr m,h,fun a => k ((conclusion_iff _).mp a)⟩

end
end Paper

#print axioms Paper.bounded_iff
#print axioms Paper.index_iff
#print axioms Paper.model_iff
#print axioms Paper.conclusion_iff
#print axioms Paper.diameter_iff
#print axioms Paper.answer
#print axioms Paper.strict
#print axioms Paper.sharp
