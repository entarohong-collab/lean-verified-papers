module

public import Q1.ConvexRanks

@[expose] public section


namespace Lift
open PellLoss
set_option maxHeartbeats 2000000
variable {E : Type} [AddCommGroup E] [Module ℝ E] {I : Type} {b : ℕ}

/-- The polytope is generated entirely by lifted accepted inputs.
For the two coordinate maps all these points have integral entries. -/
def Poly (f : I → E) (D P : I → Prop) (b : ℕ) : Prop :=
  ∃ S : Set (E × Code b), S.Finite ∧
    (∀ x ∈ S, ∃ i z, D i ∧ P i ∧ x=(f i,embed z)) ∧
    ∀ i, D i → (P i ↔ ∃ z : Witness b, (f i,embed z) ∈ convexHull ℝ S)

theorem poly_equiv (f : I → E) (D P : I → Prop) (b : ℕ)
    (fin : Finite {i // D i ∧ P i}) : Model f D P b ↔ Poly f D P b := by
  classical
  constructor
  · rintro ⟨K,c,h⟩
    let A := {i // D i ∧ P i}
    have : Finite A := fin
    have ex (a : A) : ∃ z : Witness b, (f a.val,embed z) ∈ K :=
      (h a.val a.property.1).mp a.property.2
    choose z hz using ex
    let g : A → E × Code b := fun a => (f a.val,embed (z a))
    have sk : Set.range g ⊆ K := by
      rintro _ ⟨a,rfl⟩
      exact hz a
    refine ⟨Set.range g,Set.finite_range _,?_,?_⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨a.val,z a,a.property.1,a.property.2,rfl⟩
    · intro i d
      constructor
      · intro p
        let a : A := ⟨i,d,p⟩
        exact ⟨z a,subset_convexHull ℝ _ ⟨a,rfl⟩⟩
      · rintro ⟨w,hw⟩
        exact (h i d).mpr ⟨w,convexHull_min sk c hw⟩
  · rintro ⟨S,_,_,h⟩
    exact ⟨convexHull ℝ S,convex_convexHull _ _,h⟩

theorem budget_poly (D b : ℕ) :
    BModel D b ↔ Poly xy (within D) okay b := by
  apply poly_equiv
  let A := {i // within D i ∧ okay i}
  have bound (x : A) : 0 < x.val.1 ∧ 0 < x.val.2 ∧ x.val.1 ≤ D ∧ x.val.2 ≤ D := by
    obtain ⟨⟨r,H⟩,⟨p,k⟩⟩ := x
    obtain ⟨s,c,d,v,w⟩ := k
    have y := (bridge _ _ _ _ p.1).mp v
    simp only [within,dim,Admissible] at p w y
    change 0 < r ∧ 0 < H ∧ r ≤ D ∧ H ≤ D
    omega
  let f : A → Fin (D+1) × Fin (D+1) := fun x =>
    (⟨x.val.1.toNat,by have := bound x; omega⟩,⟨x.val.2.toNat,by have := bound x; omega⟩)
  apply Finite.of_injective f
  intro x y e
  have g : x.val.1.toNat = y.val.1.toNat := congrArg (fun t => t.1.val) e
  have u : x.val.2.toNat = y.val.2.toNat := congrArg (fun t => t.2.val) e
  have a := bound x
  have t := bound y
  apply Subtype.ext
  exact Prod.ext (by omega) (by omega)

theorem coeff_poly (D b : ℕ) :
    CModel D b ↔ Poly pt (Window D) Accept b := by
  apply poly_equiv
  let A := {i // Window D i ∧ Accept i}
  let f : A → Fin (D+1) × Fin (D+1) × Fin (D+1) := fun x =>
    (⟨x.val.1.toNat,by have h := x.property.1; unfold Window at h; omega⟩,
     ⟨x.val.2.1.toNat,by have h := x.property.1; unfold Window at h; omega⟩,
     ⟨x.val.2.2.toNat,by have h := x.property.1; unfold Window at h; omega⟩)
  apply Finite.of_injective f
  intro x y e
  have g : x.val.1.toNat = y.val.1.toNat := congrArg (fun t => t.1.val) e
  have u : x.val.2.1.toNat = y.val.2.1.toNat := congrArg (fun t => t.2.1.val) e
  have m : x.val.2.2.toNat = y.val.2.2.toNat := congrArg (fun t => t.2.2.val) e
  have l := x.property.1
  have t := y.property.1
  unfold Window at l t
  apply Subtype.ext
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem budget_no_union {A : Type} [Finite A] (b : ℕ)
    (K : A → Set ((ℝ × ℝ) × Code b)) (c : ∀ j, Convex ℝ (K j)) :
    ¬ (∀ r H : ℤ, 0 < r → 0 < H → (Affordable r H ↔
      ∃ j, ∃ z : Witness b, (xy (r,H),embed z) ∈ K j)) := by
  intro h
  have e (i : ℕ) : ∃ j, ∃ z : Witness b, (xy (special i),embed z) ∈ K j := by
    obtain ⟨p,q,_⟩ := (orbit_exact _ _).mp (seq_mem i)
    exact (h _ _ p (show 0 < cost i by unfold cost; omega)).mp (seq_budget i)
  choose a z hz using e
  obtain ⟨i,j,n,s⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => (a i,parity (z i)))
  have q : a i = a j := congrArg Prod.fst s
  have v : parity (z i)=parity (z j) := congrArg Prod.snd s
  obtain ⟨r,N,l,g,u,t,w⟩ := midpoint_forbidden i j n
  have f : 2*(r:ℝ) = ((seq i).1:ℝ)+((seq j).1:ℝ) := by exact_mod_cast u
  have k : 2*(N:ℝ) = (5*((seq i).2:ℝ)+4)+(5*((seq j).2:ℝ)+4) := by exact_mod_cast t
  have p := hz i
  rw [q] at p
  apply w
  apply (h _ _ l g).mpr
  refine ⟨a j,mid (c _) p (hz j) v ?_⟩
  ext <;> simp [xy,special,cost] <;> linarith

end Lift

namespace Lift
open PellLoss
set_option maxHeartbeats 2500000

/-- Integer multipliers restricted to nonnegative values. Base points and
periods themselves may be arbitrary signed integer pairs. -/
def Semi : Prop :=
  ∃ m b : ℕ, ∃ a : Fin m → Input, ∃ p : Fin m → Fin b → Input,
    ∀ r H : ℤ, 0 < r → 0 < H → (Affordable r H ↔
      ∃ j, ∃ z : Witness b, (∀ k, 0 ≤ z k) ∧
        r=(a j).1+∑ k,z k*(p j k).1 ∧ H=(a j).2+∑ k,z k*(p j k).2)

lemma mean_sum {b : ℕ} (p : Fin b → ℤ) (z w t : Witness b) (h : ∀ k, 2*t k = z k + w k) :
    2*(∑ k,t k*p k)=(∑ k,z k*p k)+(∑ k,w k*p k) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,h,add_mul]

theorem not_semilinear : ¬ Semi := by
  rintro ⟨m,b,a,p,h⟩
  have e (i : ℕ) : ∃ j, ∃ z : Witness b, (∀ k, 0 ≤ z k) ∧
      (seq i).1=(a j).1+∑ k,z k*(p j k).1 ∧ cost i=(a j).2+∑ k,z k*(p j k).2 := by
    obtain ⟨l,g,_⟩ := (orbit_exact _ _).mp (seq_mem i)
    exact (h _ _ l (show 0 < cost i by unfold cost; omega)).mp (seq_budget i)
  choose a' z hz using e
  obtain ⟨i,j,n,s⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => (a' i,parity (z i)))
  have q : a' i = a' j := congrArg Prod.fst s
  have v : parity (z i)=parity (z j) := congrArg Prod.snd s
  obtain ⟨r,N,l,g,u,t,w⟩ := midpoint_forbidden i j n
  change 2*N=cost i+cost j at t
  have y := hz i
  rw [q] at y
  have y' := hz j
  let z' : Witness b := fun k => (z i k+z j k)/2
  have h2 (k : Fin b) : 2*z' k=z i k+z j k := by
    have o : z i k % 2=0 ↔ z j k % 2=0 := by
      simpa [parity] using congrArg (fun a : Bool => a=true) (congrFun v k)
    unfold z'; omega
  apply w
  apply (h _ _ l g).mpr
  refine ⟨a' j,z',?_,?_,?_⟩
  · intro k
    have l1 := y.1 k
    have l2 := y'.1 k
    have l3 := h2 k
    omega
  · have x := mean_sum (fun k => (p (a' j) k).1) (z i) (z j) z' h2
    omega
  · have x := mean_sum (fun k => (p (a' j) k).2) (z i) (z j) z' h2
    omega

/-- Stability under any further tests that keep the entire d ≥ r slice
at zero triplet surplus. This specifies exactly the separate Schur input. -/
def Keeps (F : ℤ → ℤ → ℤ → ℤ → Prop) :=
  ∀ r c d, 0 < r → 0 ≤ c → r ≤ d → F r 0 c d

theorem same_budget {F : ℤ → ℤ → ℤ → ℤ → Prop} (keep : Keeps F)
    {r H : ℤ} (h : 0 < r) :
    Affordable r H ↔ (∃ s c d, Pass 0 r s c d ∧ F r s c d ∧ dim s c d ≤ H) := by
  constructor
  · rintro ⟨s,c,d,p,m⟩
    obtain ⟨k,q⟩ := exists_root r h
    have right : r < k := by
      by_contra! a
      nlinarith only [pow_le_pow_left₀ q.1.le a 2,q.2.2,pow_pos h 2]
    obtain ⟨z,e⟩ := attain r k h q
    have l := (optimal _ _ _ _ _ h q p).1
    refine ⟨0,correction r k,k-correction r k,z,keep _ _ _ h ?_ ?_,e.le.trans (l.trans m)⟩
    all_goals unfold correction; split <;> omega
  · rintro ⟨s,c,d,p,_,m⟩
    exact ⟨s,c,d,p,m⟩

theorem same_coeff {F : ℤ → ℤ → ℤ → ℤ → Prop} (keep : Keeps F)
    {D : ℕ} {i : Triple} (h : Window D i) :
    Accept i ↔ Accept i ∧ F i.1 0 i.2.1 i.2.2 :=
  ⟨fun p => ⟨p,keep _ _ _ h.1 h.2.1 h.2.2.1⟩,And.left⟩

/-- A uniform upper limit on the number of integer auxiliaries cannot
represent even the budget slice with one convex set in any larger real space. -/
theorem budget_continuous {F : Type} [AddCommGroup F] [Module ℝ F]
    (b : ℕ) {K : Set (((ℝ × ℝ) × Code b) × F)} (c : Convex ℝ K) :
    ¬(∀ r H : ℤ, 0 < r → 0 < H → (Affordable r H ↔
       ∃ z : Witness b, ∃ y, ((xy (r,H),embed z),y) ∈ K)) := by
  intro e
  apply global_budget b
  intro D
  exact project c (fun i h => e i.1 i.2 h.1 h.2.1)

theorem coeff_continuous {F : Type} [AddCommGroup F] [Module ℝ F]
    (b : ℕ) {K : Set ((V3 × Code b) × F)} (c : Convex ℝ K) :
    ¬(∀ r a d : ℤ, 0 < r → 0 ≤ a → r ≤ d → (Pass 0 r 0 a d ↔
       ∃ z : Witness b, ∃ y, ((pt (r,a,d),embed z),y) ∈ K)) := by
  intro e
  apply global_coeff b
  intro D
  exact project c (fun i h => e i.1 i.2.1 i.2.2 h.1 h.2.1 h.2.2.1)
end Lift

#print axioms Lift.poly_equiv
#print axioms Lift.budget_poly
#print axioms Lift.coeff_poly
#print axioms Lift.budget_no_union
#print axioms Lift.mean_sum
#print axioms Lift.not_semilinear
#print axioms Lift.same_budget
#print axioms Lift.same_coeff
#print axioms Lift.budget_continuous
#print axioms Lift.coeff_continuous
