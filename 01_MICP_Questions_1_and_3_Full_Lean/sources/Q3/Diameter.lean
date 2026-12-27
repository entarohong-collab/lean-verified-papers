module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.Instances.Rat

@[expose] public section


/-!
# Sublinear segment growth and periodic decomposition
A positive answer to Question 3 in Section 7 of Lubin, Vielma and Zadik,
Mixed-Integer Convex Representability, arXiv:1706.05135v3.
The key steps are parity classes, limiting velocities and rational projections.
See sublinear_decomposition and question_three_positive.
-/

namespace Recession
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000

abbrev V (ι : Type) := ι → ℝ
abbrev Z (ι : Type) := ι → ℤ
variable {ι κ τ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def emb (z : Z ι) : V ι := fun i => z i

lemma emb_add (u v : Z ι) : emb (u+v) = emb u + emb v := by
  ext i; simp [emb]

/-- Affine with rational linear part, by clearing denominators on each lattice vector.
    Arbitrary real translations are harmless in the recession test. -/
structure QA (f : V ι → V κ) : Prop where
  shift : ∀ x y (a : ℝ), f (x+a • y) = f x + a • (f y - f 0)
  rat : ∀ u : Z ι, ∃ n : ℤ, 0 < n ∧ ∃ v : Z κ, (n:ℝ) • (f (emb u)-f 0) = emb v

lemma QA.plus {f : V ι → V κ} (q : QA f) (x y : V ι) : f (x+y)=f x+(f y-f 0) := by
  simpa only [one_smul] using q.shift x y 1

lemma QA.scale {f : V ι → V κ} (q : QA f) (x : V ι) (a : ℝ) :
    f (a • x) - f 0 = a • (f x-f 0) := by
  simpa using congrArg (· - f 0) (q.shift 0 x a)

lemma QA.diff {f : V ι → V κ} (q : QA f) (x y : V ι) :
    f (x-y) - f 0 = f x - f y := by
  have h := q.plus (x-y) y
  rw [sub_add_cancel] at h
  rw [h]; abel

lemma QA.mix {f : V ι → V κ} (q : QA f) (x y : V ι) {a b : ℝ} (e : a+b=1) :
    f (a • x + b • y) = a • f x + b • f y := by
  rw [show a • x + b • y = x+b • (y-x) by
    rw [smul_sub,show a=1-b by linarith,sub_smul,one_smul];abel,q.shift,q.diff]
  rw [smul_sub,show a=1-b by linarith,sub_smul,one_smul];abel

lemma QA.comp {f : V ι → V κ} {g : V κ → V τ} (hg : QA g) (hf : QA f) :
    QA (g ∘ f) := by
  constructor
  · intro x y a
    simp only [Function.comp_apply,hf.shift,hg.shift,hg.diff]
  · intro u
    obtain ⟨m,hm,v,e⟩ := hf.rat u
    obtain ⟨n,hn,w,t⟩ := hg.rat v
    refine ⟨n*m,mul_pos hn hm,w,?_⟩
    simp only [Function.comp_apply, Int.cast_mul,mul_smul]
    rw [← hg.diff,← hg.scale,e,t]

lemma qa_id : QA (id : V ι → V ι) := by
  constructor
  · intros; simp
  · intro u; exact ⟨1,by decide,u,by simp⟩

def Moves (I : Set (V ι)) (r : Z ι) : Prop :=
  ∀ z ∈ I, ∀ t : ℝ, 0 ≤ t → z + t • emb r ∈ I

def BoxBound (I : Set (V ι)) : Prop :=
  ∃ C : ℝ, ∀ z ∈ I, ∀ i, |z i| ≤ C

def RationallyUnbounded (I : Set (V ι)) : Prop :=
  ∀ (κ : Type) [Fintype κ] (f : V ι → V κ), QA f →
    BoxBound (f '' I) ∨ ∃ r : Z κ, r ≠ 0 ∧ Moves (f '' I) r

abbrev Family (ι E : Type) := V ι → Set E

def Joint (A : Family ι E) : Prop :=
  ∀ z w x y, x ∈ A z → y ∈ A w → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    a • x+b • y ∈ A (a • z+b • w)
def base (A : Family ι E) : Set (V ι) := {z | (A z).Nonempty}
def represented (A : Family ι E) : Set E := {x | ∃ z : Z ι, x ∈ A (emb z)}
def push (A : Family ι E) (f : V ι → V κ) : Family κ E :=
  fun w => {x | ∃ z, x ∈ A z ∧ f z=w}

lemma Joint.fiber {A : Family ι E} (h : Joint A) (z : V ι) : Convex ℝ (A z) := by
  intro x hx y hy a b ha hb e
  simpa only [← add_smul,e,one_smul] using h z z x y hx hy a b ha hb e

lemma Joint.push {A : Family ι E} {f : V ι → V κ} (h : Joint A) (q : QA f) :
    Joint (Recession.push A f) := by
  rintro _ _ x y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ a b ha hb e
  exact ⟨_,h u v x y hu hv a b ha hb e,q.mix _ _ e⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma base_push (A : Family ι E) (f : V ι → V κ) :
    base (push A f) = f '' (base A) := by
  ext z
  constructor
  · rintro ⟨x,u,h,rfl⟩; exact ⟨u,⟨x,h⟩,rfl⟩
  · rintro ⟨u,⟨x,h⟩,rfl⟩; exact ⟨x,u,h,rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma RationallyUnbounded.push {A : Family ι E} {f : V ι → V κ}
    (h : RationallyUnbounded (base A)) (q : QA f) :
    RationallyUnbounded (base (Recession.push A f)) := by
  intro τ _ g hg
  rw [base_push,Set.image_image]
  exact h τ (g ∘ f) (hg.comp q)

/-- Uniform sublinear growth of the lengths of segments from their first endpoints. -/
def Thin (S : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ U : Set E, Convex ℝ U → U ⊆ S →
    ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ ε*‖x‖+B

def Uniform (S : Set E) : Prop :=
  ∃ B : ℝ, ∀ U : Set E, Convex ℝ U → U ⊆ S → ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ B

lemma Uniform.thin {S : Set E} (h : Uniform S) : Thin S := by
  obtain ⟨B,k⟩ := h
  intro ε p
  refine ⟨B,?_⟩
  intro U c t x hx y hy
  exact (k U c t x hx y hy).trans (le_add_of_nonneg_left (by positivity))

lemma Thin.bounded {S U : Set E} (h : Thin S) (c : Convex ℝ U) (sub : U ⊆ S) :
    Bornology.IsBounded U := by
  obtain ⟨B,k⟩ := h 1 one_pos
  rcases U.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e]; simp
  rw [Metric.isBounded_iff_subset_closedBall x]
  refine ⟨1*‖x‖+B,?_⟩
  intro y hy
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  exact k U c sub x hx y hy

lemma Thin.transfer {S : Set E} (h : Thin S) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (pa : ∀ n, 0 < a n) {x y : ℕ → E} {v : E}
    (lim : Tendsto (fun i => a i • x i) atTop (𝓝 v))
    (inside : ∀ i, ∃ U : Set E, Convex ℝ U ∧ U ⊆ S ∧ x i ∈ U ∧ y i ∈ U) :
    Tendsto (fun i => a i • y i) atTop (𝓝 v) := by
  have close : Tendsto (fun i => a i • x i - a i • y i) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ p
    let ε := δ / (‖v‖+1)
    have ep : 0 < ε := by unfold ε; positivity
    obtain ⟨B,k⟩ := h ε ep
    have lt : ε*‖v‖ + 0*B < δ := by
      have u : ε*(‖v‖+1) = δ := div_mul_cancel₀ _ (by positivity)
      nlinarith
    have ev := ((lim.norm.const_mul ε).add (ha.mul_const B)).eventually_lt_const lt
    filter_upwards [ev] with i hi
    obtain ⟨U,c,s,r,t⟩ := inside i
    have b := mul_le_mul_of_nonneg_left (k U c s _ r _ t) (pa i).le
    rw [dist_zero_right,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (pa i)]
    change ε * ‖a i • x i‖ + a i * B < δ at hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pa i)] at hi
    linarith
  simpa using lim.sub close

def Periodic (U : Set E) : Prop :=
  ∃ v : E, v ≠ 0 ∧ ∀ x ∈ U, ∀ n : ℕ, x + (n:ℝ) • v ∈ U

def Piece (S U : Set E) : Prop :=
  U ⊆ S ∧ ((IsCompact U ∧ Convex ℝ U) ∨ (IsClosed U ∧ Periodic U))

def Cover (S X : Set E) : Prop :=
  ∃ c : Set (Set E), c.Finite ∧ (∀ U ∈ c, Piece S U) ∧ ∀ x ∈ X, ∃ U ∈ c, x ∈ U

def Split (S : Set E) : Prop := Cover S S

lemma single {S U X : Set E} (g : Piece S U) (h : X ⊆ U) : Cover S X :=
  ⟨{U},Set.finite_singleton U,by simpa using g,fun x hx => ⟨U,rfl,h hx⟩⟩

lemma combine {I : Type} [Finite I] {S X : Set E} (Y : I → Set E)
    (all : ∀ i, Cover S (Y i)) (h : ∀ x ∈ X, ∃ i, x ∈ Y i) : Cover S X := by
  choose c fin good hit using all
  refine ⟨⋃ i, c i,Set.finite_iUnion fin,?_,?_⟩
  · intro U hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    exact good i U hi
  · intro x hx
    obtain ⟨i,hi⟩ := h x hx
    obtain ⟨U,u,v⟩ := hit i x hi
    exact ⟨U,Set.mem_iUnion.mpr ⟨i,u⟩,v⟩

lemma periodic_closure {S X : Set E} (cs : IsClosed S) (sub : X ⊆ S)
    {v : E} (nv : v ≠ 0) (move : ∀ x ∈ X, x+v ∈ closure X) : Cover S X := by
  have advance : ∀ x ∈ closure X, x+v ∈ closure X := by
    have g : X ⊆ (fun x => x+v) ⁻¹' closure X := move
    exact fun _ hx => closure_minimal g (isClosed_closure.preimage
      (continuous_id.add continuous_const)) hx
  apply single (U:=closure X) _ subset_closure
  refine ⟨closure_minimal sub cs,.inr ⟨isClosed_closure,v,nv,?_⟩⟩
  intro x hx n
  induction n with
  | zero => simpa
  | succ n ih => simpa [Nat.cast_succ,add_smul,add_assoc] using advance _ ih

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma finite_indices [Fintype ι] {A : Family ι E} (h : BoxBound (base A)) :
    {z : Z ι | (A (emb z)).Nonempty}.Finite := by
  obtain ⟨C,k⟩ := h
  obtain ⟨N,e⟩ := exists_nat_gt C
  apply (Set.Finite.pi' (fun _ : ι => Set.finite_Icc (-(N:ℤ)) N)).subset
  intro z hz i
  have a : |(z i:ℝ)| ≤ N := (k _ hz i).trans e.le
  have b : |z i| ≤ (N:ℤ) := by exact_mod_cast a
  exact abs_le.mp b

lemma bounded_cover [Fintype ι] [ProperSpace E] {A : Family ι E} {S : Set E}
    (cs : IsClosed S) (h : Thin S) (cv : Joint A) (sub : represented A ⊆ S)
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

/-- After separating the parity classes of the lattice, every half-integral
    index has its entire fiber in the original represented set. -/
def HalfSafe (A : Family ι E) (S : Set E) : Prop :=
  ∀ z : Z ι, A ((1/2:ℝ) • emb z) ⊆ S

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma HalfSafe.sub {S : Set E} {A : Family ι E} (g : HalfSafe A S) :
    represented A ⊆ S := by
  rintro x ⟨z,hz⟩
  apply g (z+z)
  rwa [emb_add,← two_smul ℝ,smul_smul,show (1:ℝ)/2*2=1 by norm_num,one_smul]

def halve (u : Z ι) (z : V ι) : V ι := (1/2:ℝ) • (z-emb u)

lemma qa_halve (u : Z ι) : QA (halve u) := by
  constructor
  · intro x y a
    funext i; simp [halve]; ring
  · intro v
    refine ⟨2,by decide,v,?_⟩
    funext i; simp [halve]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma half_safe {A : Family ι E} {S : Set E} (h : represented A ⊆ S) (u : Z ι) :
    HalfSafe (push A (halve u)) S := by
  rintro z x ⟨w,e,k⟩
  have eq : w = emb (z+u) := by
    rw [emb_add]
    ext i
    have t := congrFun k i
    simp only [halve,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at t
    simp only [Pi.add_apply]; linarith
  exact h ⟨z+u,eq ▸ e⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma halves {A : Family ι E} {x : E} (h : x ∈ represented A) :
    ∃ a : ι → Fin 2, x ∈ represented (push A (halve fun i => ((a i).val:ℤ))) := by
  obtain ⟨z,e⟩ := h
  refine ⟨fun i => ⟨(z i%2).toNat,by omega⟩,fun i => z i / 2,emb z,e,?_⟩
  funext i
  have t : z i - ((z i%2).toNat:ℤ) = 2 * (z i/2) := by omega
  have t' : (z i:ℝ)-((z i%2).toNat:ℝ) = 2*((z i/2:ℤ):ℝ) := by exact_mod_cast t
  simp only [halve,emb,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Int.cast_natCast]
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma moves_half {A : Family ι E} {r : Z ι} (h : Moves (base A) r) (u : Z ι) :
    Moves (base (push A (halve u))) r := by
  rw [base_push]
  rintro _ ⟨z,hz,rfl⟩ t ht
  refine ⟨_,h _ hz (2*t) (by positivity),?_⟩
  ext i; simp [halve]; ring

/-- A limiting velocity along a lattice ray. The common subsequence of
    step counts is retained for transfer to a different origin. -/
structure Velocity (A : Family ι E) (r z : Z ι) (v : E)
    (k : ℕ → ℕ) (a : ℕ → ℝ) (x : ℕ → E) : Prop where
  pos : ∀ i, 0 < a i
  small : ∀ i, a i ≤ 1
  unit : ∀ i, a i * (k i:ℝ) = 1
  zero : Tendsto a atTop (𝓝 0)
  mem : ∀ i, x i ∈ A (emb z + (k i:ℝ) • emb r)
  lim : Tendsto (fun i => a i • x i) atTop (𝓝 v)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma reach {A : Family ι E} {r z : Z ι} (recn : Moves (base A) r) {x : E}
    (hx : x ∈ A (emb z)) (k : ℕ) : ∃ y, y ∈ A (emb z + (k:ℝ) • emb r) :=
  recn _ ⟨x,hx⟩ _ (by positivity)

lemma travel {u r : V ι} {a b t : ℝ} (e : a+b=1) (g : b*t=1) :
    a • u + b • (u + t • r) = u + r := by
  rw [smul_add,← add_assoc,← add_smul,e,one_smul,smul_smul,g,one_smul]

lemma velocity_exists [ProperSpace E] {A : Family ι E} {r z : Z ι} {S : Set E}
    (cv : Joint A) (sub : represented A ⊆ S) (thin : Thin S) (recn : Moves (base A) r)
    {x : E} (hx : x ∈ A (emb z)) :
    ∃ v k a f, Velocity A r z v k a f := by
  let t (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0 < t n := by unfold t; positivity
  have le (n : ℕ) : t n ≤ 1 := by
    unfold t; rw [div_le_iff₀ (by positivity)]; simp
  have unit (n : ℕ) : t n * ((n+1:ℕ):ℝ) = 1 := by
    unfold t; rw [Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity)]
  choose f hf using fun n : ℕ => reach recn hx (n+1)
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
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨y-x,fun i => φ i+1,fun i => t (φ i),fun i => f (φ i),
    fun i => pos _,fun i => le _,fun i => unit _,h0,fun i => hf _,?_⟩
  have aux : Tendsto (fun i => (1-t (φ i)) • x) atTop (𝓝 x) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub h0).smul (tendsto_const_nhds (x:=x))
  simpa [Function.comp_def,g] using L.sub aux

lemma twice_half (x y : E) (a : ℝ) :
    (2*a) • ((1/2:ℝ) • x + (1/2:ℝ) • y) = a • x + a • y := by
  rw [smul_add,smul_smul,smul_smul,show 2*a*(1/2)=a by ring]

/-- Compare two rays at a shared half-lattice index. No assumption of an
    interior lattice point, a rational affine hull or a flatness bound is needed. -/
lemma Velocity.transfer {A : Family ι E} {r z u : Z ι} {S : Set E} {v : E}
    {k : ℕ → ℕ} {a : ℕ → ℝ} {f : ℕ → E} (g : Velocity A r z v k a f)
    (cv : Joint A) (half : HalfSafe A S) (thin : Thin S) (recn : Moves (base A) r)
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
  have hR := thin.transfer (by simpa using g.zero.const_mul 2 : Tendsto
      (fun i => 2 * a i) atTop (𝓝 0)) (fun i => mul_pos (by norm_num) (g.pos i)) hL common
  simp only [R,twice_half] at hR
  refine ⟨t,g.pos,g.small,g.unit,g.zero,ht,?_⟩
  simpa using hR.sub (g.zero.smul (tendsto_const_nhds (x:=x)))

lemma Velocity.advance {A : Family ι E} {r z : Z ι} {v : E}
    {k : ℕ → ℕ} {a : ℕ → ℝ} {f : ℕ → E} (g : Velocity A r z v k a f)
    (cv : Joint A) {x : E} (hx : x ∈ A (emb z)) :
    x+v ∈ closure (represented A) := by
  have L : Tendsto (fun i => (1-a i) • x+a i • f i) atTop (𝓝 (x+v)) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub g.zero).smul
      (tendsto_const_nhds (x:=x))).add g.lim
  apply mem_closure_of_tendsto L
  apply Filter.Eventually.of_forall
  intro i
  have h := cv _ _ _ _ hx (g.mem i) (1-a i) (a i)
    (sub_nonneg.mpr (g.small i)) (g.pos i).le (by ring)
  rw [travel (by ring) (g.unit i),← emb_add] at h
  exact ⟨_,h⟩

lemma Velocity.back {A : Family ι E} {r z : Z ι}
    {k : ℕ → ℕ} {a : ℕ → ℝ} {f : ℕ → E} (g : Velocity A r z 0 k a f)
    (cv : Joint A) {u : V ι} {x : E} (hx : x ∈ A u)
    {c : ℝ} (hc : 0 ≤ c) (eq : u+c • emb r = emb z) :
    x ∈ closure (represented A) := by
  let b (i : ℕ) := 1/(1+c*a i)
  have L : Tendsto b atTop (𝓝 1) := by
    simpa [b,Pi.div_def] using (tendsto_const_nhds (x:=(1:ℝ))).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add (g.zero.const_mul c)) (by simp)
  have lim : Tendsto (fun i => b i • x + (b i*c) • (a i • f i)) atTop (𝓝 x) := by
    simpa using (L.smul (tendsto_const_nhds (x:=x))).add ((L.mul_const c).smul g.lim)
  apply mem_closure_of_tendsto lim
  apply Filter.Eventually.of_forall
  intro i
  have p := g.pos i
  have pos : 0 < b i := by unfold b; positivity
  have e : b i+b i*c*a i=1 := by
    have r : 0 < 1+c*a i := by positivity
    rw [show b i+b i*c*a i=b i*(1+c*a i) by ring]
    exact div_mul_cancel₀ _ r.ne'
  have t := cv _ _ _ _ hx (g.mem i) (b i) (b i*c*a i) pos.le (by positivity) e
  have h : b i • u + (b i*c*a i) • (emb z + (k i:ℝ) • emb r) = emb z := by
    rw [smul_add,smul_smul, mul_assoc (b i*c) (a i),g.unit i,mul_one]
    rw [show u = emb z - c • emb r from eq_sub_iff_add_eq.mpr eq,smul_sub,smul_smul]
    rw [← add_assoc,sub_add_eq_add_sub,sub_add_cancel,← add_smul,e,one_smul]
  rw [h] at t
  rw [smul_smul]
  exact ⟨z,t⟩

/-- One alternative is periodic. In the other, relaxing the selected integer
    line introduces no points outside the closed target. -/
def SafeLine (A : Family ι E) (r : Z ι) (S : Set E) : Prop :=
  ∀ u : V ι, ∀ z : Z ι, ∀ t : ℝ, u=emb z + t • emb r → A u ⊆ S

lemma alternative [ProperSpace E] {A : Family ι E} {r : Z ι} {S : Set E}
    (cs : IsClosed S) (thin : Thin S) (cv : Joint A) (half : HalfSafe A S)
    (recn : Moves (base A) r) : Cover S (represented A) ∨ SafeLine A r S := by
  rcases (represented A).eq_empty_or_nonempty with h|⟨x,z,hx⟩
  · left; rw [h]; exact ⟨∅,Set.finite_empty,by simp,by simp⟩
  obtain ⟨v,k,a,f,g⟩ := velocity_exists cv half.sub thin recn hx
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
    obtain ⟨f',g'⟩ := g.transfer cv half thin recn hx hb
    exact closure_minimal half.sub cs (g'.back cv hy p q)
  · left
    apply periodic_closure cs half.sub e
    rintro y ⟨u,hy⟩
    obtain ⟨f',g'⟩ := g.transfer cv half thin recn hx hy
    exact g'.advance cv hy

end
end Recession

namespace Recession
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Other {ι : Type} (i : ι) := {j : ι // j ≠ i}

def dropLine (r : Z ι) (i : ι) (b : ℤ) (z : V ι) : V (Other i) :=
  fun j => z j.val - ((z i - b)/(r i:ℝ)) * (r j.val:ℝ)

lemma qa_drop {r : Z ι} {i : ι} (nz : r i ≠ 0) (b : ℤ) : QA (dropLine r i b) := by
  have ne : (r i:ℝ) ≠ 0 := by exact_mod_cast nz
  constructor
  · intro x y a
    funext j
    simp only [dropLine,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul]
    field_simp; ring
  · intro u
    refine ⟨(r i)^2,sq_pos_of_ne_zero nz,
      fun j => (r i)^2*u j.val-r i*u i*r j.val,?_⟩
    funext j
    simp only [emb,dropLine,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul]
    push_cast
    field_simp; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma projected_sub {r : Z ι} {i : ι} (nz : r i ≠ 0) (b : ℤ)
    {A : Family ι E} {S : Set E} (safe : SafeLine A r S) :
    represented (push A (dropLine r i b)) ⊆ S := by
  classical
  rintro x ⟨z,u,hx,h⟩
  let w : Z ι := fun j => if hj : j ≠ i then z ⟨j,hj⟩ else b
  refine safe u w ((u i - b)/(r i:ℝ)) ?_ hx
  funext j
  by_cases e : j=i
  · subst j
    have ne : (r i:ℝ) ≠ 0 := by exact_mod_cast nz
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,emb,w,ne_eq,not_true_eq_false,
      ↓reduceDIte,div_mul_cancel₀ _ ne]
    ring
  · have t := congrFun h ⟨j,e⟩
    simp only [emb,dropLine] at t
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,emb,w,dite_eq_left e]
    linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma residue_cover {r : Z ι} {i : ι} (nz : r i ≠ 0)
    {A : Family ι E} {x : E} (h : x ∈ represented A) :
    ∃ b : Fin (r i).natAbs, x ∈ represented (push A (dropLine r i (b.val:ℤ))) := by
  obtain ⟨z,hz⟩ := h
  have n := Int.emod_nonneg (z i) nz
  have k := Int.emod_lt (z i) nz
  let b : Fin (r i).natAbs := ⟨(z i%r i).toNat,by omega⟩
  have e : (z i:ℝ) - (b.val:ℝ) = (r i:ℝ) * ((z i/r i:ℤ):ℝ) := by
    have f : z i - (b.val:ℤ) = r i*(z i/r i) := by
      have u := Int.emod_add_mul_ediv (z i) (r i)
      dsimp [b]; omega
    exact_mod_cast f
  refine ⟨b,fun j => z j.val - z i/r i * r j.val,emb z,hz,?_⟩
  funext j
  have ne : (r i:ℝ) ≠ 0 := by exact_mod_cast nz
  simp only [dropLine,emb,Int.cast_natCast,Int.cast_sub,Int.cast_mul]
  rw [e,mul_div_cancel_left₀ _ ne]

lemma reduce_one [Fintype ι] [ProperSpace E] {A : Family ι E} {r : Z ι}
    {S : Set E} (cs : IsClosed S) (thin : Thin S) (cv : Joint A)
    (rat : RationallyUnbounded (base A)) (half : HalfSafe A S)
    (nr : r ≠ 0) (recn : Moves (base A) r)
    (ih : ∀ (κ : Type) [Fintype κ], Fintype.card κ < Fintype.card ι →
      ∀ B : Family κ E, Joint B → RationallyUnbounded (base B) →
      represented B ⊆ S → Cover S (represented B)) : Cover S (represented A) := by
  classical
  rcases alternative cs thin cv half recn with g|safe
  · exact g
  obtain ⟨i,nz⟩ := Function.ne_iff.mp nr
  change r i ≠ 0 at nz
  have smaller : Fintype.card (Other i) < Fintype.card ι :=
    Fintype.card_subtype_lt (x:=i) (by simp)
  refine combine (fun b : Fin (r i).natAbs => represented (push A (dropLine r i (b.val:ℤ))))
    (fun b => ih _ smaller _ (cv.push (qa_drop nz _)) (rat.push (qa_drop nz _))
      (projected_sub nz _ safe)) (fun _ hx => residue_cover nz hx)

theorem sublinear_cover [ProperSpace E] {S : Set E} (cs : IsClosed S) (thin : Thin S)
    (n : ℕ) (ι : Type) [Fintype ι] (dim : Fintype.card ι = n)
    (A : Family ι E) (cv : Joint A) (rat : RationallyUnbounded (base A))
    (sub : represented A ⊆ S) : Cover S (represented A) := by
  classical
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    have rr : BoxBound (base A) ∨ ∃ r : Z ι, r ≠ 0 ∧ Moves (base A) r := by
      simpa only [Set.image_id] using rat ι id qa_id
    rcases rr with b|⟨r,nr,recn⟩
    · exact bounded_cover cs thin cv sub b
    refine combine (fun u : ι → Fin 2 => represented (push A
      (halve fun j => ((u j).val:ℤ)))) ?_ (fun _ hx => halves hx)
    intro u
    let a : Z ι := fun j => (u j).val
    refine reduce_one cs thin (cv.push (qa_halve a)) (rat.push (qa_halve a))
      (half_safe sub a) nr (moves_half recn a) ?_
    intro κ inst e B c t s
    exact ih _ (e.trans_eq dim) κ rfl B c t s

/-- The analytic core applies even to a convex graph that need not be closed. -/
theorem sublinear_split [ProperSpace E] [Fintype ι] {A : Family ι E} {S : Set E}
    (cs : IsClosed S) (h : Thin S) (cv : Joint A) (rat : RationallyUnbounded (base A))
    (eq : S = represented A) : Split S := by
  have k := sublinear_cover cs h _ ι rfl A cv rat eq.ge
  rwa [← eq] at k

def fibers {p d : ℕ} (K : Set ((E × V (Fin d)) × V (Fin p))) : Family (Fin d) E :=
  fun z => {x | ∃ y, ((x,z),y) ∈ K}

/-- Definitions 1.1 and 5.2 of Lubin, Vielma and Zadik with the two blocks
    of auxiliary variables interchanged. -/
def RationalMICP (S : Set E) : Prop :=
  ∃ d p : ℕ, ∃ K : Set ((E × V (Fin d)) × V (Fin p)),
    IsClosed K ∧ Convex ℝ K ∧ RationallyUnbounded (base (fibers K)) ∧
      S = represented (fibers K)

lemma joint_fibers {d p : ℕ} {K : Set ((E × V (Fin d)) × V (Fin p))}
    (cv : Convex ℝ K) : Joint (fibers K) := by
  rintro z w x y ⟨t,ht⟩ ⟨s,hs⟩ a b ha hb e
  exact ⟨a • t+b • s,cv ht hs ha hb e⟩

def Decomposition (S : Set E) : Prop :=
  ∃ C P : Set (Set E), C.Finite ∧ P.Finite ∧
    (∀ U ∈ C, IsCompact U ∧ Convex ℝ U) ∧
    (∀ U ∈ P, IsClosed U ∧ Periodic U) ∧ S = (⋃₀ C) ∪ (⋃₀ P)

lemma split_iff {S : Set E} : Split S ↔ Decomposition S := by
  constructor
  · rintro ⟨D,fin,ok,h⟩
    refine ⟨{U ∈ D | IsCompact U ∧ Convex ℝ U},{U ∈ D | IsClosed U ∧ Periodic U},
      fin.subset (fun _ h => h.1),fin.subset (fun _ h => h.1),
      fun _ u => u.2,fun _ u => u.2,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨U,hU,hu⟩ := h x hx
      rcases (ok _ hU).2 with c|p
      · exact .inl ⟨U,⟨hU,c⟩,hu⟩
      · exact .inr ⟨U,⟨hU,p⟩,hu⟩
    · rintro (⟨U,⟨hU,_⟩,hu⟩|⟨U,⟨hU,_⟩,hu⟩) <;> exact (ok U hU).1 hu
  · rintro ⟨C,P,c,p,h,k,rfl⟩
    refine ⟨C ∪ P,c.union p,?_,?_⟩
    · rintro U (u|u)
      · exact ⟨fun x hx => .inl ⟨U,u,hx⟩,.inl (h U u)⟩
      · exact ⟨fun x hx => .inr ⟨U,u,hx⟩,.inr (k U u)⟩
    · rintro x (⟨U,u,hx⟩|⟨U,u,hx⟩)
      · exact ⟨U,.inl u,hx⟩
      · exact ⟨U,.inr u,hx⟩

theorem sublinear_decomposition [ProperSpace E] {S : Set E} (cs : IsClosed S)
    (rep : RationalMICP S) (h : Thin S) : Decomposition S := by
  obtain ⟨_,_,_,_,cv,rat,eq⟩ := rep
  exact split_iff.mp (sublinear_split cs h (joint_fibers cv) rat eq)

theorem uniform_decomposition [ProperSpace E] {S : Set E} (cs : IsClosed S)
    (rep : RationalMICP S) (h : Uniform S) : Decomposition S :=
  sublinear_decomposition cs rep h.thin

/-- An explicit matrix form for the arithmetic condition in Definition 5.1. -/
def RationalMatrix [Fintype ι] (f : V ι → V κ) : Prop :=
  ∃ q : κ → ι → ℚ, ∀ x k, f x k = f 0 k + ∑ i, (q k i:ℝ) * x i

lemma QA.columns [Fintype ι] {f : V ι → V κ} (h : QA f) : RationalMatrix f := by
  classical
  let e (i : ι) : Z ι := fun j => if j=i then 1 else 0
  choose n p w eq using fun i => h.rat (e i)
  refine ⟨fun k i => (w i k:ℚ)/(n i:ℚ),?_⟩
  intro x k
  have coeff (i : ι) : (w i k:ℝ) / (n i:ℝ) = f (emb (e i)) k - f 0 k := by
    have hne : (n i:ℝ) ≠ 0 := by exact_mod_cast (p i).ne'
    have a := congrFun (eq i) k
    change (n i:ℝ)*(f (emb (e i)) k - f 0 k) = (w i k:ℝ) at a
    rw [div_eq_iff hne,mul_comm,a]
  have sum (s : Finset ι) : f (∑ i ∈ s, x i • emb (e i)) k =
      f 0 k + ∑ i ∈ s, ((w i k:ℝ)/(n i:ℝ)) * x i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (x i • _),h.shift]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,ih,coeff i]
      ring
  have ix : (∑ i, x i • emb (e i)) = x := by
    funext j
    simp [Finset.sum_apply,e,emb]
  have hh := sum Finset.univ
  rw [ix] at hh
  simpa only [Rat.cast_div,Rat.cast_intCast] using hh

lemma clear_vector [Fintype κ] (v : κ → ℚ) :
    ∃ n : ℤ, 0 < n ∧ ∃ w : Z κ, ∀ k, (n:ℝ)*(v k:ℝ) = (w k:ℝ) := by
  let N := ∏ k, (v k).den
  have pos : 0 < N := Finset.prod_pos fun k _ => (v k).den_pos
  have h (k : κ) : ∃ b : ℕ, N = (v k).den * b :=
    Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ k)
  choose b hb using h
  refine ⟨(N:ℤ),by exact_mod_cast pos,fun k => (b k:ℤ)*(v k).num,?_⟩
  intro k
  rw [hb k, Rat.cast_def]
  have nz : ((v k).den:ℝ) ≠ 0 := by exact_mod_cast (v k).den_pos.ne'
  push_cast
  field_simp

lemma RationalMatrix.qa [Fintype ι] [Fintype κ] {f : V ι → V κ} (h : RationalMatrix f) :
    QA f := by
  obtain ⟨q,hq⟩ := h
  constructor
  · intro x y a
    funext k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    rw [hq (x+a • y),hq x,hq y]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
      add_sub_cancel_left,Finset.mul_sum,add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intros; ring
  · intro u
    obtain ⟨n,p,w,e⟩ := clear_vector (fun k => ∑ i, q k i*(u i:ℚ))
    refine ⟨n,p,w,?_⟩
    funext k
    change (n:ℝ)*(f (emb u) k-f 0 k)=(w k:ℝ)
    rw [hq,add_sub_cancel_left]
    simpa [emb] using e k

theorem rational_matrix_iff [Fintype ι] [Fintype κ] (f : V ι → V κ) :
    QA f ↔ RationalMatrix f := ⟨QA.columns,RationalMatrix.qa⟩

end
end Recession

namespace Recession
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Testing the recession alternative on rational linear images suffices. -/
def LinearTest [Fintype ι] (I : Set (V ι)) : Prop :=
  ∀ (κ : Type) [Fintype κ] (f : V ι → V κ), RationalMatrix f → f 0 = 0 →
    BoxBound (f '' I) ∨ ∃ r : Z κ, r ≠ 0 ∧ Moves (f '' I) r

lemma linear_test_iff [Fintype ι] (I : Set (V ι)) :
    LinearTest I ↔ RationallyUnbounded I := by
  constructor
  · intro h κ inst f q
    let g : V ι → V κ := fun x => f x - f 0
    have norm : RationalMatrix g := by
      obtain ⟨m,hm⟩ := q.columns
      refine ⟨m,?_⟩
      intro x k
      simp only [g,Pi.sub_apply,sub_self,zero_add]
      rw [hm x,add_sub_cancel_left]
    rcases h κ g norm (by simp [g]) with ⟨C,hC⟩|⟨r,nz,m⟩
    · refine .inl ⟨C+‖f 0‖,?_⟩
      rintro _ ⟨u,hu,rfl⟩ k
      have a := hC _ ⟨u,hu,rfl⟩ k
      have b : |f 0 k| ≤ ‖f 0‖ := by simpa using norm_le_pi_norm (f 0) k
      exact le_trans (by rw [show g u k+f 0 k=f u k by simp [g]] :
        |f u k| ≤ |g u k+f 0 k|) ((abs_add_le _ _).trans (add_le_add a b))
    · refine .inr ⟨r,nz,?_⟩
      rintro _ ⟨u,hu,rfl⟩ a ha
      obtain ⟨w,hw,e⟩ := m _ ⟨u,hu,rfl⟩ _ ha
      refine ⟨w,hw,?_⟩
      dsimp [g] at e
      rw [eq_add_of_sub_eq e]; abel
  · intro h κ inst f q _
    exact h κ f q.qa

/-- Theorem 5.1 with its uniform diameter hypothesis replaced by sublinear
    segment growth, stated directly using the rational-linear image test. -/
theorem question_three_positive [ProperSpace E] {S : Set E} (cs : IsClosed S)
    (h : Thin S) {p d : ℕ} (K : Set ((E × V (Fin d)) × V (Fin p))) (ck : IsClosed K)
    (cv : Convex ℝ K) (rat : LinearTest (base (fibers K)))
    (model : ∀ x, x ∈ S ↔ ∃ z : Z (Fin d), ∃ y : V (Fin p), ((x,emb z),y) ∈ K) :
    Decomposition S :=
  sublinear_decomposition cs ⟨d,p,K,ck,cv,(linear_test_iff _).mp rat,Set.ext model⟩ h

end
end Recession

#print axioms Recession.emb_add
#print axioms Recession.QA.plus
#print axioms Recession.QA.scale
#print axioms Recession.QA.diff
#print axioms Recession.QA.mix
#print axioms Recession.QA.comp
#print axioms Recession.qa_id
#print axioms Recession.Joint.fiber
#print axioms Recession.Joint.push
#print axioms Recession.base_push
#print axioms Recession.RationallyUnbounded.push
#print axioms Recession.Uniform.thin
#print axioms Recession.Thin.bounded
#print axioms Recession.Thin.transfer
#print axioms Recession.single
#print axioms Recession.combine
#print axioms Recession.periodic_closure
#print axioms Recession.finite_indices
#print axioms Recession.bounded_cover
#print axioms Recession.HalfSafe.sub
#print axioms Recession.qa_halve
#print axioms Recession.half_safe
#print axioms Recession.halves
#print axioms Recession.moves_half
#print axioms Recession.reach
#print axioms Recession.travel
#print axioms Recession.velocity_exists
#print axioms Recession.twice_half
#print axioms Recession.Velocity.transfer
#print axioms Recession.Velocity.advance
#print axioms Recession.Velocity.back
#print axioms Recession.alternative
#print axioms Recession.qa_drop
#print axioms Recession.projected_sub
#print axioms Recession.residue_cover
#print axioms Recession.reduce_one
#print axioms Recession.sublinear_cover
#print axioms Recession.sublinear_split
#print axioms Recession.joint_fibers
#print axioms Recession.split_iff
#print axioms Recession.sublinear_decomposition
#print axioms Recession.uniform_decomposition
#print axioms Recession.QA.columns
#print axioms Recession.clear_vector
#print axioms Recession.RationalMatrix.qa
#print axioms Recession.rational_matrix_iff
#print axioms Recession.linear_test_iff
#print axioms Recession.question_three_positive
