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

/-!
# Strictness of the growth relaxation
A closed rational mixed-integer convex set with unbounded lengths of vertical
segments but sublinear growth. The original uniform hypothesis fails.
-/

namespace Examples
open Recession
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lattice : Set ℝ := Set.range (Int.cast : ℤ → ℝ)

lemma coord_const {U : Set E} (cv : Convex ℝ U) (g : E → ℝ)
    (aff : ∀ (x y : E) (a b : ℝ), g (a • x+b • y) = a*g x+b*g y)
    (intg : ∀ x ∈ U, g x ∈ lattice) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    g x = g y := by
  have bad : ∀ x ∈ U, ∀ y ∈ U, g x < g y → False := by
    intro u hu v hv lt
    obtain ⟨i,e⟩ := intg u hu
    obtain ⟨j,h⟩ := intg v hv
    have lt' : i < j := by exact_mod_cast (show (i:ℝ) < j by rwa [e,h])
    have s : g u + 1 ≤ g v := by
      rw [← e,← h]
      exact_mod_cast (show i+1 ≤ j by omega)
    let b := 1/(2*(g v-g u))
    have d : 0 < 2*(g v-g u) := by linarith
    have p : 0 ≤ b := (div_pos one_pos d).le
    have l : b ≤ 1 := by unfold b; rw [div_le_iff₀ d]; linarith
    obtain ⟨m,w⟩ := intg _ (cv hu hv (sub_nonneg.mpr l) p (by ring))
    rw [aff] at w
    have eb : b * (2*(g v-g u)) = 1 := div_mul_cancel₀ _ d.ne'
    have r : 2*(m:ℝ) = 2*(i:ℝ)+1 := by rw [e]; nlinarith
    have a : 2*m=2*i+1 := by exact_mod_cast r
    omega
  exact le_antisymm (le_of_not_gt (bad y hy x hx)) (le_of_not_gt (bad x hx y hy))

lemma jensen {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (e : a+b=1)
    {x y u v : ℝ} (h : x^2 ≤ u) (k : y^2 ≤ v) :
    (a*x+b*y)^2 ≤ a*u+b*v := by
  have r : a*x^2+b*y^2-(a*x+b*y)^2 = a*b*(x-y)^2 := by
    rw [show b=1-a by linarith]; ring
  have z : 0 ≤ a*b*(x-y)^2 := by positivity
  linarith only [r,z,mul_le_mul_of_nonneg_left h p,mul_le_mul_of_nonneg_left k q]

lemma image_move {f : V ι → V κ} {I : Set (V ι)} (q : QA f)
    (u : Z ι) (ne : f (emb u) ≠ f 0)
    (step : ∀ z ∈ I, ∀ a : ℝ, 0 ≤ a → ∃ w ∈ I, f w = f (z+a • emb u)) :
    ∃ r : Z κ, r ≠ 0 ∧ Moves (f '' I) r := by
  obtain ⟨n,p,r,e⟩ := q.rat u
  have g : 0 < (n:ℝ) := by exact_mod_cast p
  refine ⟨r,?_,?_⟩
  · intro rz
    have z : emb r = 0 := by rw [rz]; ext i; simp [emb]
    exact (smul_ne_zero g.ne' (sub_ne_zero.mpr ne)) (e.trans z)
  · rintro _ ⟨z,hz,rfl⟩ a ha
    obtain ⟨w,hw,t⟩ := step z hz (a*n) (by positivity)
    refine ⟨w,hw,?_⟩
    rw [t,q.shift,← e,smul_smul]

lemma image_box [Fintype κ] {f : V ι → V κ} (I : Set (V ι))
    (h : ∀ x, f x = f 0) : BoxBound (f '' I) := by
  refine ⟨‖f 0‖,?_⟩
  rintro _ ⟨z,_,rfl⟩ k
  rw [h z]
  simpa using norm_le_pi_norm (f 0) k

lemma shift_zero {f : V ι → V κ} (h : QA f) {z : Z ι} (eq : f (emb z) = f 0)
    (x : V ι) (a : ℝ) : f (x+a • emb z) = f x := by rw [h.shift,eq,sub_self,smul_zero,add_zero]

def unit : Z (Fin 1) := fun _ => 1
def ray : Set (V (Fin 1)) := {z | 0 ≤ z 0}

lemma ray_rat : RationallyUnbounded ray := by
  intro κ _ f q
  by_cases e : f (emb unit) = f 0
  · apply Or.inl
    apply image_box
    intro x
    have g : (0:V (Fin 1))+x 0 • emb unit=x := by
      ext j; have h : j=0 := by omega
      simp [h,emb,unit]
    exact g ▸ shift_zero q e 0 (x 0)
  · apply Or.inr
    apply image_move q unit e
    intro z hz a ha
    refine ⟨_,?_,rfl⟩
    change 0 ≤ z 0 at hz
    change 0 ≤ z 0+a*((unit 0):ℝ)
    simpa [unit] using add_nonneg hz ha

abbrev Plane := ℝ × ℝ
def Steps : Set Plane := {x | x.1 ∈ lattice ∧ 0 ≤ x.2 ∧ x.2^2 ≤ x.1}
def StepK : Set ((Plane × V (Fin 1)) × V (Fin 0)) :=
  {p | p.1.1.1 = p.1.2 0 ∧ 0 ≤ p.1.1.2 ∧ p.1.1.2^2 ≤ p.1.1.1}

lemma step_closed : IsClosed Steps := by
  exact (Real.isClosed_range_intCast.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_snd.pow 2) continuous_fst))

lemma step_rep : RationalMICP Steps := by
  refine ⟨1,0,StepK,?_,?_,?_,?_⟩
  · let U := (Plane × V (Fin 1)) × V (Fin 0)
    have x : Continuous (fun p : U => p.1.1.1) := by unfold U; fun_prop
    have y : Continuous (fun p : U => p.1.1.2) := by unfold U; fun_prop
    have z : Continuous (fun p : U => p.1.2 0) := by unfold U; fun_prop
    exact (isClosed_eq x z).inter ((isClosed_le continuous_const y).inter
      (isClosed_le (y.pow 2) x))
  · rintro p ⟨m,n,o⟩ q ⟨r,s,t⟩ a b ha hb e
    exact ⟨by change a*p.1.1.1+b*q.1.1.1 = a*p.1.2 0+b*q.1.2 0; rw [m,r],
      add_nonneg (mul_nonneg ha n) (mul_nonneg hb s),jensen ha hb e o t⟩
  · have eq : base (fibers StepK) = ray := by
      ext z
      constructor
      · rintro ⟨x,y,h,_,t⟩
        exact le_trans (sq_nonneg _) (t.trans h.le)
      · intro hz
        exact ⟨(z 0,0),0,rfl,le_rfl,by simpa using (show 0 ≤ z 0 from hz)⟩
    rw [eq]; exact ray_rat
  · ext x
    constructor
    · rintro ⟨⟨i,e⟩,u,v⟩
      exact ⟨fun _ => i,0,e.symm,u,v⟩
    · rintro ⟨z,y,u,v,r⟩
      exact ⟨⟨z 0,u.symm⟩,v,r⟩

lemma step_thin : Thin Steps := by
  intro ε he
  refine ⟨1/(4*ε),?_⟩
  intro U cv sub x hx y hy
  have eq : x.1 = y.1 := coord_const cv Prod.fst (fun _ _ _ _ => rfl)
    (fun _ h => (sub h).1) hx hy
  have aux : ∀ p : Plane, p ∈ U → p.2 ≤ ε*‖x‖+1/(4*ε) := by
    intro p hp
    have e : p.1 = x.1 := coord_const cv Prod.fst (fun _ _ _ _ => rfl)
      (fun _ h => (sub h).1) hp hx
    have a : p.2^2 ≤ ‖x‖ := by
      apply (sub hp).2.2.trans
      rw [e,Prod.norm_def]
      exact (le_abs_self _).trans (le_max_left _ _)
    have b : p.2 ≤ ε * p.2^2 + 1/(4 * ε) := by
      rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (2*ε*p.2-1)]
    exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left a he.le) _)
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,eq,sub_self,norm_zero,Real.norm_eq_abs,
    max_eq_right (abs_nonneg (x.2-y.2))]
  rw [abs_le]
  constructor <;> linarith [aux _ hx,aux _ hy,(sub hx).2.1,(sub hy).2.1]

lemma step_long (n : ℕ) : ∃ U : Set Plane, Convex ℝ U ∧ U ⊆ Steps ∧
    ∃ x ∈ U, ∃ y ∈ U, ‖x-y‖ = (n:ℝ) := by
  let U : Set Plane := {x | x.1 = (n:ℝ)^2 ∧ 0 ≤ x.2 ∧ x.2 ≤ n}
  have cv : Convex ℝ U := by
    rintro x ⟨u,v,r⟩ y ⟨w,t,h⟩ a b ha hb e
    change a*x.1+b*y.1=(n:ℝ)^2 ∧ 0 ≤ a*x.2+b*y.2 ∧ a*x.2+b*y.2 ≤ n
    rw [u,w,← add_mul,e,one_mul]
    refine ⟨rfl,by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left r ha,mul_le_mul_of_nonneg_left h hb,
      congrArg (· * (n:ℝ)) e]
  have sub : U ⊆ Steps := by
    rintro p ⟨u,v,r⟩
    exact ⟨⟨(n:ℤ)^2,by simp [u]⟩,v,(pow_le_pow_left₀ v r 2).trans u.ge⟩
  refine ⟨U,cv,sub,((n:ℝ)^2,n),⟨rfl,by positivity,le_rfl⟩,
    ((n:ℝ)^2,0),⟨rfl,le_rfl,by positivity⟩,?_⟩
  simp [Prod.norm_def, Real.norm_eq_abs]

theorem strict_relaxation : ∃ S : Set (ℝ × ℝ),
    IsClosed S ∧ RationalMICP S ∧ Thin S ∧ ¬ Uniform S ∧ Decomposition S := by
  refine ⟨Steps,step_closed,step_rep,step_thin,?_,sublinear_decomposition
    step_closed step_rep step_thin⟩
  rintro ⟨B,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt B
  obtain ⟨U,c,s,x,hx,y,hy,e⟩ := step_long n
  exact hn.not_ge (e ▸ h U c s x hx y hy)

end
end Examples

#print axioms Examples.coord_const
#print axioms Examples.jensen
#print axioms Examples.image_move
#print axioms Examples.image_box
#print axioms Examples.shift_zero
#print axioms Examples.ray_rat
#print axioms Examples.step_closed
#print axioms Examples.step_rep
#print axioms Examples.step_thin
#print axioms Examples.step_long
#print axioms Examples.strict_relaxation

/-!
# Sharpness at every positive linear rate
The explicit four-dimensional closed rational MICP set has a finite LMI lift.
No finite union of bounded and periodic subsets covers it.
-/

namespace Examples
open Recession
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Space := ℝ × ℝ × ℝ × ℝ
abbrev Three := V (Fin 3)
abbrev Aux := V (Fin 1)
abbrev Total := (Space × Three) × Aux

def ep (x y w : ℝ) : Prop := 1 ≤ x ∧ x^2 ≤ y ∧ y^2 ≤ w
def I : Set Three := {z | ep (z 0) (z 1) (z 2)}
def axis (i : Fin 3) : Z (Fin 3) := fun j => if j=i then 1 else 0

lemma decompose (x : Three) :
    (0:Three)+x 0 • emb (axis 0)+x 1 • emb (axis 1)+x 2 • emb (axis 2) = x := by
  funext j
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num [emb,axis]

/-- A rational image either sees the last coordinate, sees the second
    but kills the last, sees only the first, or is constant. -/
theorem index_rational : RationallyUnbounded I := by
  intro κ _ f q
  by_cases e₂ : f (emb (axis 2)) = f 0
  · by_cases e₁ : f (emb (axis 1)) = f 0
    · by_cases e₀ : f (emb (axis 0)) = f 0
      · apply Or.inl
        apply image_box
        intro z
        have t := congrArg f (decompose z)
        rw [shift_zero q e₂,shift_zero q e₁,shift_zero q e₀] at t
        exact t.symm
      · apply Or.inr
        apply image_move q (axis 0) e₀
        rintro z ⟨x,y,w⟩ a ha
        let v := (z 0+a)^2
        refine ⟨z+a • emb (axis 0)+(v-z 1) • emb (axis 1)+
          (v^2-z 2) • emb (axis 2),?_,by rw [shift_zero q e₂,shift_zero q e₁]⟩
        change ep _ _ _
        norm_num [ep,emb,axis,v]; linarith
    · apply Or.inr
      apply image_move q (axis 1) e₁
      rintro z ⟨x,y,w⟩ a ha
      refine ⟨z+a • emb (axis 1)+((z 1+a)^2-z 2) • emb (axis 2),?_,
        by rw [shift_zero q e₂]⟩
      norm_num [I,ep,emb,axis]; constructor <;> linarith
  · apply Or.inr
    apply image_move q (axis 2) e₂
    rintro z ⟨x,y,w⟩ a ha
    refine ⟨_,?_,rfl⟩
    norm_num [I,ep,emb,axis]; exact ⟨x,y,by linarith⟩

/-- Positive semidefiniteness of the symmetric matrix with rows
    (1,x,t), (x,y,l*w), (t,l*w,s), expressed by its quadratic form. -/
def PSD (l x y w t s : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a^2+2*x*a*b+y*b^2+2*t*a*c+2*l*w*b*c+s*c^2

lemma shape {l x y w t : ℝ} (g : x^2 ≤ y) :
    (∃ s, PSD l x y w t s) ↔ (y=x^2 → x*t=l*w) := by
  constructor
  · rintro ⟨s,h⟩ rfl
    have k : ∀ b : ℝ, 0 ≤ s-t^2+2*(l*w-x*t)*b := by
      intro b
      nlinarith only [h (-x*b-t) b 1]
    by_contra u
    have nz : 2*(l*w-x*t) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm u))
    have r := k ((t^2-s-1)/(2*(l*w-x*t)))
    rw [mul_div_cancel₀ _ nz] at r
    linarith
  · intro e
    have a : ∃ q, l*w-x*t=(y-x^2)*q := by
      rcases g.eq_or_lt with h|h
      · exact ⟨0,by rw [e h.symm]; ring⟩
      · exact ⟨(l*w-x*t)/(y-x^2),(mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')).symm⟩
    obtain ⟨q,hq⟩ := a
    refine ⟨t^2+(y-x^2)*q^2,?_⟩
    intro a b c
    have pos := mul_nonneg (sub_nonneg.mpr g) (sq_nonneg (b+q*c))
    nlinarith only [sq_nonneg (a+x*b+t*c),pos,congrArg (fun z => 2*z*b*c) hq]

def rule (l : ℝ) (p : Space) : Prop :=
  ep p.1 p.2.1 p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ l*p.2.2.1 ∧
    (p.2.1=p.1^2 → p.1*p.2.2.2=l*p.2.2.1)

def S (l : ℝ) : Set Space := {p | p.1 ∈ lattice ∧ p.2.1 ∈ lattice ∧
    p.2.2.1 ∈ lattice ∧ rule l p}

def K (l : ℝ) : Set Total := {p |
  p.1.1.1 = p.1.2 0 ∧ p.1.1.2.1 = p.1.2 1 ∧ p.1.1.2.2.1 = p.1.2 2 ∧
  ep p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 ∧
  0 ≤ p.1.1.2.2.2 ∧ p.1.1.2.2.2 ≤ l*p.1.1.2.2.1 ∧
  PSD l p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 (p.2 0)}

lemma indicator (l : ℝ) (p : Space) (z : Three) :
    p ∈ fibers (K l) z ↔ p.1=z 0 ∧ p.2.1=z 1 ∧ p.2.2.1=z 2 ∧ rule l p := by
  constructor
  · rintro ⟨a,x,y,w,r,u,v,h⟩
    exact ⟨x,y,w,r,u,v,(shape r.2.1).mp ⟨_,h⟩⟩
  · rintro ⟨x,y,w,r,u,v,h⟩
    obtain ⟨s,ps⟩ := (shape r.2.1).mpr h
    exact ⟨fun _ => s,x,y,w,r,u,v,ps⟩

lemma index_eq {l : ℝ} (pos : 0 < l) : base (fibers (K l))=I := by
  ext z
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨x,y,w,r⟩ := (indicator _ _ _).mp h
    change ep _ _ _
    rw [← x,← y,← w]; exact r.1
  · rintro ⟨x,y,w⟩
    have a : 0 < z 0 := by linarith
    have b : 0 ≤ z 2 := (sq_nonneg _).trans w
    refine ⟨(z 0,z 1,z 2,l*z 2/z 0),(indicator _ _ _).mpr
      ⟨rfl,rfl,rfl,⟨x,y,w⟩,?_,?_,?_⟩⟩
    · change 0 ≤ l*z 2/z 0; positivity
    · exact div_le_self (mul_nonneg pos.le b) x
    · exact fun _ => mul_div_cancel₀ _ a.ne'

lemma exact_projection (l : ℝ) : S l = represented (fibers (K l)) := by
  ext p
  constructor
  · rintro ⟨⟨x,h⟩,⟨y,g⟩,⟨w,u⟩,r⟩
    let z : Z (Fin 3) := fun i => if i=0 then x else if i=1 then y else w
    exact ⟨z,(indicator _ _ _).mpr ⟨by norm_num [z,emb,h],by norm_num [z,emb,g],
      by norm_num [z,emb,u],r⟩⟩
  · rintro ⟨z,h⟩
    obtain ⟨u,v,w,r⟩ := (indicator _ _ _).mp h
    exact ⟨⟨z 0,u.symm⟩,⟨z 1,v.symm⟩,⟨z 2,w.symm⟩,r⟩

lemma closed_K (l : ℝ) : IsClosed (K l) := by
  have x : Continuous (fun p : Total => p.1.1.1) := by fun_prop
  have y : Continuous (fun p : Total => p.1.1.2.1) := by fun_prop
  have w : Continuous (fun p : Total => p.1.1.2.2.1) := by fun_prop
  have t : Continuous (fun p : Total => p.1.1.2.2.2) := by fun_prop
  have z (i : Fin 3) : Continuous (fun p : Total => p.1.2 i) := by fun_prop
  have m : IsClosed {p : Total |
      PSD l p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 (p.2 0)} := by
    simp only [PSD, Set.ofPred_forall]
    apply isClosed_iInter; intro a
    apply isClosed_iInter; intro b
    apply isClosed_iInter; intro c
    apply isClosed_le continuous_const
    fun_prop
  exact (isClosed_eq x (z 0)).inter ((isClosed_eq y (z 1)).inter
    ((isClosed_eq w (z 2)).inter (((isClosed_le continuous_const x).inter
      ((isClosed_le (x.pow 2) y).inter (isClosed_le (y.pow 2) w))).inter
    ((isClosed_le continuous_const t).inter ((isClosed_le t (continuous_const.mul w)).inter m)))))

lemma cv_K (l : ℝ) : Convex ℝ (K l) := by
  rintro p ⟨e₁,e₂,e₃,⟨e₄,e₅,e₆⟩,g,h,r⟩ q ⟨f₁,f₂,f₃,⟨f₄,f₅,f₆⟩,j,k,s⟩ a b ha hb e
  refine ⟨?_,?_,?_,⟨?_,jensen ha hb e e₅ f₅,jensen ha hb e e₆ f₆⟩,
    add_nonneg (mul_nonneg ha g) (mul_nonneg hb j),?_,?_⟩
  · change a*p.1.1.1+b*q.1.1.1=a*p.1.2 0+b*q.1.2 0; rw [e₁,f₁]
  · change a*p.1.1.2.1+b*q.1.1.2.1=a*p.1.2 1+b*q.1.2 1; rw [e₂,f₂]
  · change a*p.1.1.2.2.1+b*q.1.1.2.2.1=a*p.1.2 2+b*q.1.2 2; rw [e₃,f₃]
  · change 1 ≤ a*p.1.1.1+b*q.1.1.1
    linarith only [e,mul_le_mul_of_nonneg_left e₄ ha,mul_le_mul_of_nonneg_left f₄ hb]
  · change a*p.1.1.2.2.2+b*q.1.1.2.2.2 ≤ l*(a*p.1.1.2.2.1+b*q.1.1.2.2.1)
    linarith only [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left k hb]
  · intro u v w
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    linarith only [mul_nonneg ha (r u v w),mul_nonneg hb (s u v w),
      congrArg (fun z => z*u^2) e]

theorem sharp_rep {l : ℝ} (pos : 0 < l) : RationalMICP (S l) := by
  refine ⟨3,1,K l,closed_K l,cv_K l,?_,exact_projection l⟩
  rw [index_eq pos]
  exact index_rational

lemma gap {x y t w l : ℝ} (hx : x ∈ lattice) (hy : y ∈ lattice) (h : x^2 ≤ y) :
    (y=x^2 → x*t=l*w) ↔ x^2+1 ≤ y ∨ x*t=l*w := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  constructor
  · intro f
    by_cases e : (n:ℝ)=(m:ℝ)^2
    · exact .inr (f e)
    · left
      have lt : m^2 < n := by exact_mod_cast (lt_of_le_of_ne h (Ne.symm e))
      exact_mod_cast (show m^2+1 ≤ n by omega)
  · rintro (k|k) eq
    · linarith
    · exact k

lemma closed_S (l : ℝ) : IsClosed (S l) := by
  have x : Continuous (fun p : Space => p.1) := continuous_fst
  have y : Continuous (fun p : Space => p.2.1) := by fun_prop
  have w : Continuous (fun p : Space => p.2.2.1) := by fun_prop
  have t : Continuous (fun p : Space => p.2.2.2) := by fun_prop
  have m : S l = {p : Space | p.1 ∈ lattice ∧ p.2.1 ∈ lattice ∧ p.2.2.1 ∈ lattice ∧
      ep p.1 p.2.1 p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ l*p.2.2.1 ∧
      (p.1^2+1 ≤ p.2.1 ∨ p.1*p.2.2.2=l*p.2.2.1)} := by
    ext p
    constructor <;> rintro ⟨a,b,c,d,e,f,g⟩
    · exact ⟨a,b,c,d,e,f,(gap a b d.2.1).mp g⟩
    · exact ⟨a,b,c,d,e,f,(gap a b d.2.1).mpr g⟩
  rw [m]
  exact (Real.isClosed_range_intCast.preimage x).inter
    ((Real.isClosed_range_intCast.preimage y).inter
    ((Real.isClosed_range_intCast.preimage w).inter
    (((isClosed_le continuous_const x).inter
      ((isClosed_le (x.pow 2) y).inter (isClosed_le (y.pow 2) w))).inter
    ((isClosed_le continuous_const t).inter ((isClosed_le t (continuous_const.mul w)).inter
    ((isClosed_le ((x.pow 2).add continuous_const) y).union
    (isClosed_eq (x.mul t) (continuous_const.mul w))))))))

/-- Every individual convex subset is bounded. The estimate has no
    additive constant, even when the coefficient is arbitrarily small. -/
lemma local_bound {l : ℝ} (hl : 0 < l) (U : Set Space) (cv : Convex ℝ U) (sub : U ⊆ S l)
    (p : Space) (hp : p ∈ U) (q : Space) (hq : q ∈ U) :
    ‖p-q‖ ≤ l*‖p‖ := by
  have x := coord_const cv Prod.fst (fun _ _ _ _ => rfl) (fun _ h => (sub h).1) hp hq
  have y := coord_const cv (fun u => u.2.1) (fun _ _ _ _ => rfl)
    (fun _ h => (sub h).2.1) hp hq
  have w := coord_const cv (fun u => u.2.2.1) (fun _ _ _ _ => rfl)
    (fun _ h => (sub h).2.2.1) hp hq
  have b : p.2.2.1 ≤ ‖p‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact (le_abs_self _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨_,_,_,_,p₀,p₁,_⟩ := sub hp
  obtain ⟨_,_,_,_,q₀,q₁,_⟩ := sub hq
  rw [← w] at q₁
  have v : |p.2.2.2-q.2.2.2| ≤ l*‖p‖ := by
    rw [abs_le]; constructor <;> linarith only [p₀,p₁,q₀,q₁,mul_le_mul_of_nonneg_left b hl.le]
  have e : ‖p-q‖=|p.2.2.2-q.2.2.2| := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,x,y,w,sub_self,norm_zero,
      Real.norm_eq_abs,max_eq_right (abs_nonneg (p.2.2.2-q.2.2.2))]
  exact e ▸ v

lemma each_bounded {l : ℝ} (hl : 0 < l) (U : Set Space) (cv : Convex ℝ U) (sub : U ⊆ S l) :
    Bornology.IsBounded U := by
  rcases U.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h]; simp
  rw [Metric.isBounded_iff_subset_closedBall p]
  refine ⟨l*‖p‖,?_⟩
  intro q hq
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  exact local_bound hl U cv sub p hp q hq

lemma no_drift {x y a b : ℝ} (h : ∀ n : ℕ, (x+n*a)^2 ≤ y+n*b) : a=0 := by
  by_contra nz
  have pos : 0 < a^2 := sq_pos_of_ne_zero nz
  obtain ⟨n,k⟩ := exists_nat_gt (max 1 ((y-x^2+b-2*x*a)/a^2))
  obtain ⟨k₁,k₂⟩ := max_lt_iff.mp k
  have base : 0 ≤ y-x^2 := by simpa [sub_nonneg] using h 0
  have e := mul_lt_mul_of_pos_left ((div_lt_iff₀ pos).mp k₂) (show 0 < (n:ℝ) by linarith)
  nlinarith only [e,h n,mul_nonneg (sub_nonneg.mpr k₁.le) base]

def tip (l x : ℝ) : Space := (x,x^2,x^4,l*x^3)

lemma on_tip {l x : ℝ} (hl : 0 < l) (hx : 1 ≤ x) (intx : x ∈ lattice) :
    tip l x ∈ S l := by
  obtain ⟨m,hm⟩ := intx
  have px : 0 < x := lt_of_lt_of_le one_pos hx
  have r : x*(l*x^3)=l*x^4 := by ring
  refine ⟨⟨m,hm⟩,⟨m^2,by simp [hm,tip]⟩,⟨m^4,by simp [hm,tip]⟩,⟨hx,le_refl _,?_⟩,
    show 0 ≤ l*x^3 by positivity,?_,fun _ => r⟩
  · change (x^2)^2 ≤ x^4; exact le_of_eq (by ring)
  · change l*x^3 ≤ l*x^4
    rw [← r]
    exact le_mul_of_one_le_left (by positivity) hx

lemma slope {l x : ℝ} (hl : 0 < l) {d : Space} (ne : d ≠ 0)
    (h : ∀ n : ℕ, tip l x+(n:ℝ) • d ∈ S l) :
    d.2.2.2 ≠ 0 ∧ x*d.2.2.2=l*d.2.2.1 := by
  have a : d.1=0 := no_drift (x:=x) (y:=x^2) (b:=d.2.1)
    (fun n => (h n).2.2.2.1.2.1)
  have b : d.2.1=0 := no_drift (x:=x^2) (y:=x^4) (b:=d.2.2.1)
    (fun n => (h n).2.2.2.1.2.2)
  have r := (h 1).2.2.2.2.2.2
  simp [tip,a,b] at r
  have e : x*d.2.2.2=l*d.2.2.1 := by linarith only [r]
  refine ⟨?_,e⟩
  intro f
  rw [f,mul_zero] at e
  have g := (mul_eq_zero.mp e.symm).resolve_left hl.ne'
  apply ne
  exact Prod.ext a (Prod.ext b (Prod.ext g f))

end
end Examples

namespace Examples
open Recession
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- This is the same integer orbit and the same cost as in the
    earlier boundary calculation. Its inclusion keeps this file standalone. -/
def seq : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => let t := seq n
           (2*t.2+3*t.1, 3*t.2+4*t.1)

def cost (i : ℕ) : ℤ := 5*(seq i).2+4

theorem pell_certificate (i : ℕ) :
    1 ≤ (seq i).1 ∧ (i:ℤ)+1 ≤ (seq i).2 ∧ (seq i).2^2+1=2*(seq i).1^2 := by
  induction i with
  | zero => norm_num [seq]
  | succ i ih =>
    rw [seq]
    dsimp only
    push_cast
    exact ⟨by omega,by omega,by linarith only [ih.2.2]⟩

theorem far_tip {l : ℝ} (hl : 0 < l) (B : ℝ) :
    ∃ i : ℕ, B < (cost i:ℝ) ∧ tip l (cost i) ∈ S l := by
  obtain ⟨i,h⟩ := exists_nat_gt B
  obtain ⟨_,p,_⟩ := pell_certificate i
  have k : (i:ℤ) < cost i := by unfold cost; omega
  have m : (i:ℝ) < (cost i:ℝ) := by exact_mod_cast k
  exact ⟨i,h.trans m,on_tip hl (by exact_mod_cast (show 1 ≤ cost i by omega)) ⟨_,rfl⟩⟩

/-- The obstruction works even for finite covers by arbitrary bounded
    sets and arbitrary periodic subsets, without closedness or convexity. -/
theorem finite_tip_bound {l : ℝ} (hl : 0 < l) (C : Set (Set Space)) (fin : C.Finite)
    (good : ∀ U ∈ C, U ⊆ S l ∧ (Bornology.IsBounded U ∨ Periodic U)) :
    ∃ B : ℝ, ∀ U ∈ C, ∀ x : ℝ, tip l x ∈ U → x ≤ B := by
  induction C,fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert U C _ _ ih =>
    obtain ⟨A,a⟩ := ih (fun V hv => good V (Set.mem_insert_of_mem U hv))
    obtain ⟨sub,h⟩ := good U (Set.mem_insert U C)
    have b : ∃ B : ℝ, ∀ x : ℝ, tip l x ∈ U → x ≤ B := by
      rcases h with b|⟨d,ne,k⟩
      · obtain ⟨R,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Space)).mp b
        refine ⟨R,?_⟩
        intro x hx
        have z := hr hx
        rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at z
        exact (le_abs_self _).trans ((le_max_left _ _).trans z)
      · refine ⟨l*d.2.2.1/d.2.2.2,?_⟩
        intro x hx
        obtain ⟨nz,r⟩ := slope hl ne (fun n => sub (k _ hx n))
        exact ((eq_div_iff nz).mpr r).le
    obtain ⟨B,g⟩ := b
    refine ⟨max A B,?_⟩
    rintro V (rfl|hv) x hx
    · exact (g x hx).trans (le_max_right _ _)
    · exact (a V hv x hx).trans (le_max_left _ _)

theorem no_cover {l : ℝ} (hl : 0 < l) (C : Set (Set Space)) (fin : C.Finite)
    (good : ∀ U ∈ C, U ⊆ S l ∧ (Bornology.IsBounded U ∨ Periodic U)) :
    ∃ x ∈ S l, ∀ U ∈ C, x ∉ U := by
  obtain ⟨B,b⟩ := finite_tip_bound hl C fin good
  obtain ⟨i,lt,mem⟩ := far_tip hl B
  exact ⟨_,mem,fun U h hu => lt.not_ge (b U h _ hu)⟩

theorem no_decomposition {l : ℝ} (hl : 0 < l) : ¬ Decomposition (S l) := by
  intro h
  obtain ⟨C,fin,ok,k⟩ := split_iff.mpr h
  have g : ∀ U ∈ C, U ⊆ S l ∧ (Bornology.IsBounded U ∨ Periodic U) := by
    intro U mem
    exact ⟨(ok U mem).1,(ok U mem).2.imp (fun j => j.1.isBounded) (fun j => j.2)⟩
  obtain ⟨x,hx,bad⟩ := no_cover hl C fin g
  obtain ⟨U,m,u⟩ := k x hx
  exact bad U m u

/-- No fixed positive linear coefficient suffices. -/
theorem sharpness (l : ℝ) (hl : 0 < l) :
    ∃ X : Set Space, IsClosed X ∧ RationalMICP X ∧
      (∀ U : Set Space, Convex ℝ U → U ⊆ X → Bornology.IsBounded U ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ l*‖x‖) ∧ ¬ Decomposition X :=
  ⟨S l,closed_S l,sharp_rep hl,fun U cv sub => ⟨each_bounded hl U cv sub,
    local_bound hl U cv sub⟩,no_decomposition hl⟩

end
end Examples

#print axioms Examples.decompose
#print axioms Examples.index_rational
#print axioms Examples.shape
#print axioms Examples.indicator
#print axioms Examples.index_eq
#print axioms Examples.exact_projection
#print axioms Examples.closed_K
#print axioms Examples.cv_K
#print axioms Examples.sharp_rep
#print axioms Examples.gap
#print axioms Examples.closed_S
#print axioms Examples.local_bound
#print axioms Examples.each_bounded
#print axioms Examples.no_drift
#print axioms Examples.on_tip
#print axioms Examples.slope
#print axioms Examples.pell_certificate
#print axioms Examples.far_tip
#print axioms Examples.finite_tip_bound
#print axioms Examples.no_cover
#print axioms Examples.no_decomposition
#print axioms Examples.sharpness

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
