module

public import Q3.SharpDiameter

@[expose] public section


/-!
# Exact growth-envelope classification
For an arbitrary nonnegative bound g on segments in balls, the decomposition
is forced universally iff g(R)/R tends to zero along some radii tending to infinity.
Four dimensions suffice to detect every failure. See classification.
-/

namespace Recession
open Filter Topology
noncomputable section
set_option maxHeartbeats 2400000
variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An arbitrary upper envelope for segment lengths, at all sufficiently
    large radii. Only the first endpoint has to be in the ball. -/
def Envelope (S : Set E) (g : ℝ → ℝ) : Prop :=
  ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ U : Set E, Convex ℝ U → U ⊆ S →
    ∀ x ∈ U, ∀ y ∈ U, ‖x‖ ≤ R → ‖x-y‖ ≤ g R

/-- For nonnegative g this says liminf g(R)/R = 0. -/
def Dips (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ R : ℝ, B ≤ R ∧ g R ≤ ε*R

structure Good (S : Set E) (k : ℕ → ℕ) : Prop where
  ge : ∀ n, (1:ℝ) ≤ k n
  large : Tendsto (fun n => (k n:ℝ)) atTop atTop
  short : ∀ M ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ U : Set E, Convex ℝ U → U ⊆ S → ∀ x ∈ U, ∀ y ∈ U,
      ‖x‖ ≤ M*(k i:ℝ) → ‖x-y‖ < ε*(k i:ℝ)

lemma choose_scale {S : Set E} {g : ℝ → ℝ} (h : Envelope S g) (dip : Dips g)
    {M : ℝ} (hm : 1 ≤ M) :
    ∃ k : ℕ, M ≤ (k:ℝ) ∧ ∀ U : Set E, Convex ℝ U → U ⊆ S →
      ∀ x ∈ U, ∀ y ∈ U, ‖x‖ ≤ M*(k:ℝ) → M*‖x-y‖ ≤ (k:ℝ) := by
  obtain ⟨R₀,b⟩ := h
  have pm : 0 < M := by linarith
  obtain ⟨R,c,d⟩ := dip (1/(2*M^2)) (by positivity) (max R₀ ((M+1)*M))
  obtain ⟨r,s⟩ := max_le_iff.mp c
  have pos : 0 ≤ R := le_trans (by positivity) s
  let k := ⌊R/M⌋₊
  have low : (k:ℝ)*M ≤ R := (le_div_iff₀ pm).mp (Nat.floor_le (by positivity))
  have high : R < ((k:ℝ)+1)*M :=
    (div_lt_iff₀ pm).mp (Nat.lt_floor_add_one _)
  have mk : M ≤ (k:ℝ) := by
    have u := lt_of_le_of_lt s high
    have v := lt_of_mul_lt_mul_right u pm.le
    linarith
  refine ⟨k,mk,?_⟩
  intro U cv sub x hx y hy z
  have a := (b R r U cv sub x hx y hy (z.trans (by rwa [mul_comm]))).trans d
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at a
  have t : R ≤ 2*(k:ℝ)*M := by
    exact high.le.trans (mul_le_mul_of_nonneg_right (by linarith) pm.le)
  apply le_of_mul_le_mul_right _ (show 0 < 2*M by positivity)
  linarith only [a,t]

lemma good_scales {S : Set E} {g : ℝ → ℝ} (h : Envelope S g) (dip : Dips g) :
    ∃ k, Good S k := by
  choose k hk using fun i : ℕ => choose_scale h dip (show 1 ≤ (i:ℝ)+1 by simp)
  have gr : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine ⟨k,fun i => (show 1 ≤ (i:ℝ)+1 by simp).trans (hk i).1,
    tendsto_atTop_mono (fun i => (hk i).1) gr,?_⟩
  intro M ε ep
  filter_upwards [gr.eventually (eventually_ge_atTop M),
    gr.eventually (eventually_gt_atTop (1/ε))] with i a b
  intro U cv sub x hx y hy lt
  have pos : 0 < (i:ℝ)+1 := by positivity
  have pk := pos.trans_le (hk i).1
  have e := (hk i).2 U cv sub x hx y hy
    (lt.trans (mul_le_mul_of_nonneg_right a pk.le))
  have j := (div_lt_iff₀ ep).mp b
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [e,mul_lt_mul_of_pos_right j pk]

lemma Good.comp {S : Set E} {k φ : ℕ → ℕ} (h : Good S k) (p : Tendsto φ atTop atTop) :
    Good S (k ∘ φ) :=
  ⟨fun i => h.ge (φ i),h.large.comp p,fun M ε ep => p.eventually (h.short M ε ep)⟩

lemma Good.bounded {S U : Set E} {k : ℕ → ℕ} (h : Good S k)
    (c : Convex ℝ U) (sub : U ⊆ S) : Bornology.IsBounded U := by
  rcases U.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e]; simp
  obtain ⟨i,a,b⟩ := ((h.short 1 1 one_pos).and
    (h.large.eventually (eventually_ge_atTop ‖x‖))).exists
  rw [Metric.isBounded_iff_subset_closedBall x]
  refine ⟨1*(k i:ℝ),?_⟩
  intro y hy
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  exact (a U c sub x hx y hy (by rwa [one_mul])).le

lemma Good.transfer {S : Set E} {k : ℕ → ℕ} (h : Good S k) {a : ℕ → ℝ}
    (unit : ∀ i, a i * (k i:ℝ) = 1) (pa : ∀ i, 0 < a i) {x y : ℕ → E} {v : E}
    (lim : Tendsto (fun i => (2*a i) • x i) atTop (𝓝 v))
    (inside : ∀ i, ∃ U : Set E, Convex ℝ U ∧ U ⊆ S ∧ x i ∈ U ∧ y i ∈ U) :
    Tendsto (fun i => (2*a i) • y i) atTop (𝓝 v) := by
  have close : Tendsto (fun i => (2*a i) • x i - (2*a i) • y i) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ p
    filter_upwards [lim.norm.eventually_lt_const (show ‖v‖ < ‖v‖+1 by linarith),
      h.short (‖v‖+1) (δ/2) (by positivity)] with i e b
    obtain ⟨U,c,s,r,t⟩ := inside i
    have pos : 0 < 2*a i := by have := pa i; positivity
    change ‖(2*a i) • x i‖ < ‖v‖+1 at e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos] at e
    have m : ‖x i‖ ≤ (‖v‖+1)*(k i:ℝ) := by
      apply le_of_mul_le_mul_left _ (pa i)
      linarith only [e,congrArg (fun z => (‖v‖+1)*z) (unit i),
        mul_nonneg (pa i).le (norm_nonneg (x i))]
    have z := mul_lt_mul_of_pos_left (b U c s _ r _ t m) pos
    rw [dist_zero_right,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    linarith only [z,congrArg (fun z => δ*z) (unit i)]
  simpa using lim.sub close

lemma sparse_velocity [ProperSpace E] {A : Family ι E} {r z : Z ι} {S : Set E}
    (cv : Joint A) (sub : represented A ⊆ S) {m : ℕ → ℕ} (thin : Good S m) (recn : Moves (base A) r)
    {x : E} (hx : x ∈ A (emb z)) :
    ∃ v k a f, Good S k ∧ Velocity A r z v k a f := by
  let t (n : ℕ) : ℝ := (m n:ℝ)⁻¹
  have pm (n : ℕ) : 0 < (m n:ℝ) := one_pos.trans_le (thin.ge n)
  have pos (n : ℕ) : 0 < t n := inv_pos.mpr (pm n)
  have le (n : ℕ) : t n ≤ 1 := inv_le_one_of_one_le₀ (thin.ge n)
  have unit (n : ℕ) : t n * (m n:ℝ) = 1 := inv_mul_cancel₀ (pm n).ne'
  choose f hf using fun n : ℕ => reach recn hx (m n)
  let g (n : ℕ) := (1-t n) • x + t n • f n
  have mem (n : ℕ) : g n ∈ closure (A (emb (z+r))) := by
    apply subset_closure
    have q := cv _ _ _ _ hx (hf n) (1-t n) (t n) (sub_nonneg.mpr (le n))
      (pos n).le (by ring)
    rw [travel (by ring) (unit n),← emb_add] at q
    exact q
  have b := thin.bounded (cv.fiber (emb (z+r))) (fun _ hy => sub ⟨_,hy⟩)
  obtain ⟨y,_,φ,hφ,L⟩ := b.isCompact_closure.tendsto_subseq mem
  have h0 : Tendsto (fun i => t (φ i)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp thin.large).comp hφ.tendsto_atTop
  refine ⟨y-x,m ∘ φ,fun i => t (φ i),fun i => f (φ i),thin.comp hφ.tendsto_atTop,
    fun i => pos _,fun i => le _,fun i => unit _,h0,fun i => hf _,?_⟩
  have aux : Tendsto (fun i => (1-t (φ i)) • x) atTop (𝓝 x) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub h0).smul (tendsto_const_nhds (x:=x))
  simpa [Function.comp_def,g] using L.sub aux

lemma Velocity.sparse_transfer {A : Family ι E} {r z u : Z ι} {S : Set E} {v : E}
    {k : ℕ → ℕ} {a : ℕ → ℝ} {f : ℕ → E} (g : Velocity A r z v k a f)
    (cv : Joint A) (half : HalfSafe A S) (thin : Good S k) (recn : Moves (base A) r)
    {x y : E} (hx : x ∈ A (emb z)) (hy : y ∈ A (emb u)) :
    ∃ t, Velocity A r u v k a t := by
  choose t ht using fun i => reach recn hy (k i)
  let L (i : ℕ) := (1/2:ℝ) • f i + (1/2:ℝ) • y
  let R (i : ℕ) := (1/2:ℝ) • x + (1/2:ℝ) • t i
  have hL : Tendsto (fun i => (2*a i) • L i) atTop (𝓝 v) := by
    simp only [L,twice_half]
    simpa using g.lim.add (g.zero.smul (tendsto_const_nhds (x:=y)))
  have common : ∀ i, ∃ U : Set E, Convex ℝ U ∧ U ⊆ S ∧ L i ∈ U ∧ R i ∈ U := by
    intro i
    let w : Z ι := fun j => z j+u j+(k i:ℤ)*r j
    refine ⟨_,cv.fiber _,half w,?_,?_⟩
    · have e : (1/2:ℝ) • emb w = (1/2:ℝ) • (emb z+(k i:ℝ) • emb r)
          + (1/2:ℝ) • emb u := by
        ext j; simp [w,emb]; ring
      rw [e]
      exact cv _ _ _ _ (g.mem i) hy _ _ (by norm_num) (by norm_num) (by norm_num)
    · have e : (1/2:ℝ) • emb w = (1/2:ℝ) • emb z
          + (1/2:ℝ) • (emb u+(k i:ℝ) • emb r) := by
        ext j; simp [w,emb]; ring
      rw [e]
      exact cv _ _ _ _ hx (ht i) _ _ (by norm_num) (by norm_num) (by norm_num)
  have hR := thin.transfer g.unit g.pos hL common
  simp only [R,twice_half] at hR
  refine ⟨t,g.pos,g.small,g.unit,g.zero,ht,?_⟩
  simpa using hR.sub (g.zero.smul (tendsto_const_nhds (x:=x)))



lemma sparse_alternative [ProperSpace E] {A : Family ι E} {r : Z ι} {S : Set E}
    (cs : IsClosed S) {m : ℕ → ℕ} (thin : Good S m) (cv : Joint A) (half : HalfSafe A S)
    (recn : Moves (base A) r) : Cover S (represented A) ∨ SafeLine A r S := by
  rcases (represented A).eq_empty_or_nonempty with h|⟨x,z,hx⟩
  · left; rw [h]; exact ⟨∅,Set.finite_empty,by simp,by simp⟩
  obtain ⟨v,k,a,f,hk,g⟩ := sparse_velocity cv half.sub thin recn hx
  by_cases e : v = 0
  · right
    subst v
    rintro _ u t rfl y hy
    let j := ⌈t⌉
    let w : Z ι := fun i => u i+j*r i
    have p : 0 ≤ (j:ℝ)-t := sub_nonneg.mpr (Int.le_ceil t)
    have q : (emb u + t • emb r) + ((j:ℝ)-t) • emb r = emb w := by
      ext i; simp [emb,w]; ring
    have hw := recn _ ⟨y,hy⟩ _ p
    rw [q] at hw
    obtain ⟨b,hb⟩ := hw
    obtain ⟨f',g'⟩ := g.sparse_transfer cv half hk recn hx hb
    exact closure_minimal half.sub cs (g'.back cv hy p q)
  · left
    apply periodic_closure cs half.sub e
    rintro y ⟨u,hy⟩
    obtain ⟨f',g'⟩ := g.sparse_transfer cv half hk recn hx hy
    exact g'.advance cv hy

lemma sparse_bounded_cover [Fintype ι] [ProperSpace E] {A : Family ι E} {S : Set E}
    (cs : IsClosed S) {m : ℕ → ℕ} (h : Good S m) (cv : Joint A) (sub : represented A ⊆ S)
    (b : BoxBound (base A)) : Cover S (represented A) := by
  let I := {z : Z ι | (A (emb z)).Nonempty}
  let : Finite I := Set.finite_coe_iff.mpr (finite_indices b)
  apply combine (fun z : I => A (emb z.val))
  · intro z
    have c := cv.fiber (emb z.val)
    have e : A (emb z.val) ⊆ S := fun _ hy => sub ⟨_,hy⟩
    exact single ⟨closure_minimal e cs,.inl ⟨(h.bounded c e).isCompact_closure,c.closure⟩⟩
      subset_closure
  · rintro x ⟨z,hz⟩
    exact ⟨⟨z,x,hz⟩,hz⟩

lemma sparse_reduce [Fintype ι] [ProperSpace E] {A : Family ι E} {r : Z ι}
    {S : Set E} (cs : IsClosed S) {m : ℕ → ℕ} (thin : Good S m) (cv : Joint A)
    (rat : RationallyUnbounded (base A)) (half : HalfSafe A S)
    (nr : r ≠ 0) (recn : Moves (base A) r)
    (ih : ∀ (κ : Type) [Fintype κ], Fintype.card κ < Fintype.card ι →
      ∀ B : Family κ E, Joint B → RationallyUnbounded (base B) →
      represented B ⊆ S → Cover S (represented B)) : Cover S (represented A) := by
  classical
  rcases sparse_alternative cs thin cv half recn with g|safe
  · exact g
  obtain ⟨i,nz⟩ := Function.ne_iff.mp nr
  change r i ≠ 0 at nz
  have smaller : Fintype.card (Other i) < Fintype.card ι :=
    Fintype.card_subtype_lt (x:=i) (by simp)
  refine combine (fun b : Fin (r i).natAbs => represented (push A (dropLine r i (b.val:ℤ))))
    (fun b => ih _ smaller _ (cv.push (qa_drop nz _)) (rat.push (qa_drop nz _))
      (projected_sub nz _ safe)) (fun _ hx => residue_cover nz hx)

theorem sparse_cover [ProperSpace E] {S : Set E} (cs : IsClosed S) {m : ℕ → ℕ} (thin : Good S m)
    (n : ℕ) (ι : Type) [Fintype ι] (dim : Fintype.card ι = n)
    (A : Family ι E) (cv : Joint A) (rat : RationallyUnbounded (base A))
    (sub : represented A ⊆ S) : Cover S (represented A) := by
  classical
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    have rr : BoxBound (base A) ∨ ∃ r : Z ι, r ≠ 0 ∧ Moves (base A) r := by
      simpa only [Set.image_id] using rat ι id qa_id
    rcases rr with b|⟨r,nr,recn⟩
    · exact sparse_bounded_cover cs thin cv sub b
    refine combine (fun u : ι → Fin 2 => represented (push A
      (halve fun j => ((u j).val:ℤ)))) ?_ (fun _ hx => halves hx)
    intro u
    let a : Z ι := fun j => (u j).val
    refine sparse_reduce cs thin (cv.push (qa_halve a)) (rat.push (qa_halve a))
      (half_safe sub a) nr (moves_half recn a) ?_
    intro κ inst e B c t s
    exact ih _ (e.trans_eq dim) κ rfl B c t s

/-- The analytic core applies even to a convex graph that need not be closed. -/
theorem sparse_split [ProperSpace E] [Fintype ι] {A : Family ι E} {S : Set E}
    (cs : IsClosed S) {m : ℕ → ℕ} (h : Good S m) (cv : Joint A) (rat : RationallyUnbounded (base A))
    (eq : S = represented A) : Split S := by
  have k := sparse_cover cs h _ ι rfl A cv rat eq.ge
  rwa [← eq] at k

/-- Positive direction of the exact growth-envelope criterion. -/
theorem envelope_decomposition [ProperSpace E] {S : Set E} {g : ℝ → ℝ} (cs : IsClosed S)
    (rep : RationalMICP S) (h : Envelope S g) (dip : Dips g) : Decomposition S := by
  obtain ⟨k,hk⟩ := good_scales h dip
  obtain ⟨_,_,_,_,cv,rat,eq⟩ := rep
  exact split_iff.mp (sparse_split cs hk (joint_fibers cv) rat eq)

/-- Quantify over every ambient proper real normed space. -/
def Forces (g : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (X : Set F), IsClosed X → RationalMICP X → Envelope X g → Decomposition X

/-- A counterexample already exists in four dimensions whenever g fails
    the lower-limit criterion. No monotonicity or regularity is assumed. -/
theorem failure_in_four {g : ℝ → ℝ} (h : ¬ Dips g) :
    ∃ X : Set Examples.Space, IsClosed X ∧ RationalMICP X ∧ Envelope X g ∧
      (∀ U : Set Examples.Space, Convex ℝ U → U ⊆ X → Bornology.IsBounded U) ∧
      ¬ Decomposition X := by
  unfold Dips at h
  push Not at h
  obtain ⟨l,hl,B,b⟩ := h
  obtain ⟨X,c,r,t,d⟩ := Examples.sharpness l hl
  refine ⟨X,c,r,⟨B,?_⟩,fun U cv sub => (t U cv sub).1,d⟩
  intro R hr U cv sub x hx y hy z
  exact ((t U cv sub).2 x hx y hy).trans
    ((mul_le_mul_of_nonneg_left z hl.le).trans (b R hr).le)

/-- Exact universal characterization in raw quantifiers. For nonnegative
    envelopes the criterion is precisely liminf g(R)/R = 0. -/
theorem exact_threshold (g : ℝ → ℝ) : Forces g ↔ Dips g := by
  constructor
  · intro f
    by_contra bad
    obtain ⟨X,c,r,e,_,d⟩ := failure_in_four bad
    exact d (f _ X c r e)
  · intro dip F _ _ _ X c r e
    exact envelope_decomposition c r e dip

theorem four_dimensions_suffice (g : ℝ → ℝ) :
    Forces g ↔ (∀ X : Set Examples.Space, IsClosed X → RationalMICP X →
      Envelope X g → Decomposition X) := by
  refine ⟨fun h => h _ ,?_⟩
  intro f
  apply (exact_threshold g).mpr
  by_contra bad
  obtain ⟨X,c,r,e,_,d⟩ := failure_in_four bad
  exact d (f X c r e)

end
end Recession

namespace Recession
open Filter Topology
noncomputable section
set_option maxHeartbeats 2400000
variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The customary local version bounds only segments with BOTH endpoints
    in the ball, equivalently every convex subset of the clipped set. -/
def LocalEnvelope (S : Set E) (g : ℝ → ℝ) : Prop :=
  ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ U : Set E, Convex ℝ U → U ⊆ S →
    ∀ x ∈ U, ∀ y ∈ U, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x-y‖ ≤ g R

lemma Envelope.local {S : Set E} {g : ℝ → ℝ} (e : Envelope S g) : LocalEnvelope S g := by
  obtain ⟨R,h⟩ := e
  exact ⟨R,fun r hr U c s x hx y hy g _ => h r hr U c s x hx y hy g⟩

lemma clipped_bound {U : Set E} {x y : E} {R B : ℝ} (cv : Convex ℝ U) (hx : x ∈ U)
    (hy : y ∈ U) (r : 0 < R) (short : B < R) (small : ‖x‖ ≤ R)
    (bound : ∀ z ∈ U, ‖z‖ ≤ 2*R → ‖x-z‖ ≤ B) : ‖x-y‖ ≤ B := by
  have aux (z : E) (h : ‖x-z‖ ≤ R) : ‖z‖ ≤ 2*R := by
    have t := norm_sub_le x (x-z)
    rw [sub_sub_cancel] at t
    linarith
  by_cases h : ‖x-y‖ ≤ R
  · exact bound y hy (aux y h)
  have p : 0 < ‖x-y‖ := r.trans (lt_of_not_ge h)
  let b := R/‖x-y‖
  have bp : 0 ≤ b := (div_pos r p).le
  have le : b ≤ 1 := (div_le_one p).mpr (le_of_not_ge h)
  let z := (1-b) • x + b • y
  have hz := cv hx hy (sub_nonneg.mpr le) bp (by ring)
  have eq : ‖x-z‖=R := by
    have id : x-z=b • (x-y) := by
      unfold z; rw [sub_smul,one_smul,smul_sub]; abel
    rw [id,norm_smul,Real.norm_eq_abs,abs_of_nonneg bp]
    exact div_mul_cancel₀ R p.ne'
  exact False.elim (short.not_ge (eq ▸ bound z hz (aux z eq.le)))

lemma LocalEnvelope.upgrade {S : Set E} {g : ℝ → ℝ} (e : LocalEnvelope S g) (d : Dips g) :
    ∃ f : ℝ → ℝ, Envelope S f ∧ Dips f := by
  obtain ⟨R₀,h⟩ := e
  have always (r : ℝ) : ∃ u : ℝ, max (max R₀ 1) (2*r) ≤ u ∧ g u ≤ (1/4)*u :=
    d _ (by norm_num) _
  choose u hu using always
  let H (r : ℝ) := R₀ ≤ 2*r ∧ 0 < r ∧ g (2*r) < r
  let f : ℝ → ℝ := fun r => if H r then g (2*r) else g (u r)
  refine ⟨f,⟨0,?_⟩,?_⟩
  · intro r _ U cv sub x hx y hy small
    have t (q : ℝ) (a : R₀ ≤ q) (b : 0 < q) (c : r ≤ q/2) (j : g q < q/2) :
        ‖x-y‖ ≤ g q := by
      apply clipped_bound cv hx hy (by positivity) j (small.trans c)
      intro z hz l
      exact h q a U cv sub x hx z hz (by linarith) (by linarith)
    dsimp [f]
    split
    · next z => exact t _ z.1 (by linarith [z.2.1]) (by linarith) (by linarith [z.2.2])
    · obtain ⟨v,w⟩ := hu r
      obtain ⟨z,p⟩ := max_le_iff.mp v
      obtain ⟨a,b⟩ := max_le_iff.mp z
      exact t _ a (by linarith) (by linarith) (by linarith)
  · intro ε p B
    obtain ⟨R,m,j⟩ := d (min (1/4) (ε/2)) (by positivity) (max (max R₀ 1) (2*B))
    obtain ⟨z,b⟩ := max_le_iff.mp m
    obtain ⟨a,k⟩ := max_le_iff.mp z
    have pr : 0 < R := by linarith
    have l := j.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) pr.le)
    have y := j.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) pr.le)
    have eq : 2*(R/2)=R := by ring
    have v : H (R/2) := by
      unfold H; rw [eq]; exact ⟨a,by positivity,by linarith⟩
    refine ⟨R/2,by linarith,?_⟩
    unfold f; rw [ite_eq_left v,eq]; linarith

def LocallyForces (g : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (X : Set F), IsClosed X → RationalMICP X → LocalEnvelope X g → Decomposition X

/-- Main classification for both-endpoint radius bounds. -/
theorem exact_local_threshold (g : ℝ → ℝ) : LocallyForces g ↔ Dips g := by
  constructor
  · intro h
    exact (exact_threshold g).mp (fun F _ _ _ X c r e => h F X c r e.local)
  · intro d F _ _ _ X c r e
    obtain ⟨f,a,b⟩ := e.upgrade d
    exact envelope_decomposition c r a b

theorem local_four_suffice (g : ℝ → ℝ) : LocallyForces g ↔
    (∀ X : Set Examples.Space, IsClosed X → RationalMICP X → LocalEnvelope X g →
      (∀ U : Set Examples.Space, Convex ℝ U → U ⊆ X → Bornology.IsBounded U) →
        Decomposition X) := by
  refine ⟨fun h X c r e _ => h _ X c r e,?_⟩
  intro f
  apply (exact_local_threshold g).mpr
  by_contra bad
  obtain ⟨X,c,r,e,b,d⟩ := failure_in_four bad
  exact d (f X c r e.local b)

/-- A direct sequence formulation avoids any convention about unbounded
    liminf in conditionally complete orders. -/
theorem dips_iff_sequence (g : ℝ → ℝ) (pos : ∀ R : ℝ, 0 < R → 0 ≤ g R) :
    Dips g ↔ ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      Tendsto (fun n => g (u n)/u n) atTop (𝓝 0) := by
  constructor
  · intro d
    choose u h using fun n : ℕ => d (1/((n:ℝ)+1)) (by positivity) ((n:ℝ)+1)
    have p (n : ℕ) : 0 < u n := lt_of_lt_of_le (by positivity) (h n).1
    refine ⟨u,tendsto_atTop_mono (fun n => (h n).1)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),?_⟩
    exact squeeze_zero (fun n => div_nonneg (pos _ (p n)) (p n).le)
      (fun n => (div_le_iff₀ (p n)).mpr (h n).2) tendsto_one_div_add_atTop_nhds_zero_nat
  · rintro ⟨u,hu,k⟩ ε p B
    obtain ⟨n,a,b⟩ := ((hu.eventually (eventually_gt_atTop (max B 0))).and
      (k.eventually_lt_const p)).exists
    obtain ⟨j,l⟩ := max_lt_iff.mp a
    exact ⟨u n,j.le,((div_lt_iff₀ l).mp b).le⟩

theorem classification (g : ℝ → ℝ) (pos : ∀ R : ℝ, 0 < R → 0 ≤ g R) :
    LocallyForces g ↔ ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      Tendsto (fun n => g (u n)/u n) atTop (𝓝 0) :=
  (exact_local_threshold g).trans (dips_iff_sequence g pos)

end
end Recession

#print axioms Recession.choose_scale
#print axioms Recession.good_scales
#print axioms Recession.Good.comp
#print axioms Recession.Good.bounded
#print axioms Recession.Good.transfer
#print axioms Recession.sparse_velocity
#print axioms Recession.Velocity.sparse_transfer
#print axioms Recession.sparse_alternative
#print axioms Recession.sparse_bounded_cover
#print axioms Recession.sparse_reduce
#print axioms Recession.sparse_cover
#print axioms Recession.sparse_split
#print axioms Recession.envelope_decomposition
#print axioms Recession.failure_in_four
#print axioms Recession.exact_threshold
#print axioms Recession.four_dimensions_suffice
#print axioms Recession.Envelope.local
#print axioms Recession.clipped_bound
#print axioms Recession.LocalEnvelope.upgrade
#print axioms Recession.exact_local_threshold
#print axioms Recession.local_four_suffice
#print axioms Recession.dips_iff_sequence
#print axioms Recession.classification
