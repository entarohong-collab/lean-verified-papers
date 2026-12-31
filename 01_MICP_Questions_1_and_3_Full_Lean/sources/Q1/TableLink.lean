module

public import Q1.ConvexConsequences

@[expose] public section


namespace Lift
open PellLoss Five
set_option maxHeartbeats 2500000

/-- Formal input in the five-class character table. The tests here are
all normalized twisted block averages at arbitrary lengths. -/
def Moments (o a b c d : ℤ) : Prop :=
  let n := deg o a b c d
  ∀ i j : ℕ, 0 < i+j →
    0 ≤ B (at2 o a b d/n) (at3 o c d/n) (at5 o a b c/n) (at5 o b a c/n) i j

theorem local_table (o a b c d : ℤ) (h : validZ o a b c d = true) :
    let n := deg o a b c d
    0 < n ∧ Local (at2 o a b d/n) (at3 o c d/n) (at5 o a b c/n) (at5 o b a c/n)
      ((n+2*sum5 o a b c)/(5*n)) := by
  let n := o+3*a+3*b+4*c+5*d
  let x := o-a-b+d
  let y := o+c-d
  let s := 2*o+a+b-2*c
  have ints : 0 < n ∧ 0 ≤ n+2*s+5*x ∧ 0 ≤ n+2*s-5*x ∧ 0 ≤ 2*n-s+5*(a-b) ∧
      0 ≤ 2*n-s-5*(a-b) ∧ 0 ≤ n+3*x+8*y ∧ 0 ≤ n+3*x-4*y ∧ 0 ≤ n+2*y := by
    unfold validZ at h
    dsimp only at h
    rw [decide_eq_true_eq] at h
    simp only [abs_eq_max_neg] at h
    unfold n x y s
    omega
  obtain ⟨hn,u,v,w,k,l,m,t⟩ := ints
  have g := from_restrictions (n:=(n:ℝ)) (s:=(s:ℝ)) (x:=(x:ℝ)) (t:=((a-b:ℤ):ℝ))
    (y:=(y:ℝ)) (by exact_mod_cast hn) (by exact_mod_cast u) (by exact_mod_cast v)
    (by exact_mod_cast w) (by exact_mod_cast k) (by exact_mod_cast l)
    (by exact_mod_cast m) (by exact_mod_cast t)
  have hrev : at5 o b a c = (sum5 o a b c-Real.sqrt 5*((a:ℝ)-b))/2 := by
    unfold at5 sum5; ring
  dsimp only
  rw [hrev]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · simpa [n,deg] using hn'
  · simpa [n,x,y,s,deg,at2,at3,at5,sum5] using g

theorem table_scores (o a b c d : ℤ) (h : validZ o a b c d = true) :
    Moments o a b c d ↔
    0 ≤ (scoresZ o a b c d).1 ∧ 0 ≤ (scoresZ o a b c d).2.1 ∧ 0 ≤ (scoresZ o a b c d).2.2 := by
  obtain ⟨hn,l⟩ := local_table o a b c d h
  unfold Moments
  dsimp only
  rw [exact_three l, evaluate _ _ _ _ _ hn]
  simp only [cubic,deg,at2,at3,sum5,scoresZ]
  norm_cast

theorem pass_iff_moments (o r s c d : ℤ) :
    Pass o r s c d ↔ validZ o (-r) (r+s) c d = true ∧ Moments o (-r) (r+s) c d :=
  and_congr_right fun h => (table_scores _ _ _ _ _ h).symm

theorem all_length_budget (r H : ℤ) :
    Affordable r H ↔ ∃ s c d, validZ 0 (-r) (r+s) c d = true ∧
      Moments 0 (-r) (r+s) c d ∧ dim s c d ≤ H := by
  simp only [Affordable,pass_iff_moments,and_assoc]

theorem all_length_coeff (i : Triple) :
    Accept i ↔ validZ 0 (-i.1) (i.1+0) i.2.1 i.2.2 = true ∧
      Moments 0 (-i.1) (i.1+0) i.2.1 i.2.2 := pass_iff_moments _ _ _ _ _

theorem group_link {G : Type} [Group G] [Fintype G] (o r s c d : ℤ)
    (h : validZ o (-r) (r+s) c d = true) (X : G → ℝ) (tau : G →* G)
    (cg : ExtTest.Commutators G) (pr : ExtTest.Pairs X (fun g => X (tau g)))
    (gr : ExtTest.ProperGram X)
    (hist : let n := deg o ((-r:ℤ):ℝ) ((r+s:ℤ):ℝ) c d
            Histogram X (fun g => X (tau g))
              (at2 o ((-r:ℤ):ℝ) ((r+s:ℤ):ℝ) d/n) (at3 o c d/n)
              (at5 o ((-r:ℤ):ℝ) ((r+s:ℤ):ℝ) c/n) (at5 o ((r+s:ℤ):ℝ) ((-r:ℤ):ℝ) c/n)) :
    ExtTest.SubgroupTests X ↔ Pass o r s c d := by
  have l := (local_table _ _ _ _ _ h).2
  rw [subgroup_three X tau cg pr gr l hist,pass_iff_moments,and_iff_right h]
  exact (exact_three l).symm
end Lift

namespace Lift
open ExtTest
set_option maxHeartbeats 2400000
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

/-- A direct proof for a nontrivial simple finite target.
The second projection need not be assumed onto. -/
theorem pair_simple (X Y : G → ℝ)
    (twist : ∀ e : G ≃* G, (∀ g, X (e g)=X g) ∨ (∀ g, X (e g)=Y g)) :
    Pairs X Y := by
  classical
  intro S h
  let N : Subgroup G :=
    { carrier := {g | (g,1) ∈ S}
      one_mem' := S.one_mem
      mul_mem' := by
        intro a b ha hb
        change (a,1) ∈ S at ha
        change (b,1) ∈ S at hb
        change (a*b,1) ∈ S
        simpa using S.mul_mem ha hb
      inv_mem' := by
        intro a ha
        change (a,1) ∈ S at ha
        change (a⁻¹,1) ∈ S
        simpa using S.inv_mem ha }
  have hn : N.Normal := by
    constructor
    intro n hn g
    obtain ⟨b,p⟩ := h g
    change (n,1) ∈ S at hn
    change (g*n*g⁻¹,1) ∈ S
    have t := S.mul_mem (S.mul_mem p hn) (S.inv_mem p)
    change (g*n*g⁻¹,b*1*b⁻¹) ∈ S at t
    simpa using t
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with k|k
  · right
    let l : S →* G := (MonoidHom.fst G G).comp S.subtype
    let r : S →* G := (MonoidHom.snd G G).comp S.subtype
    have hl : Function.Surjective l := by
      intro a
      obtain ⟨b,v⟩ := h a
      exact ⟨⟨(a,b),v⟩,rfl⟩
    have hr : Function.Injective r := by
      intro x y eq
      change x.val.2=y.val.2 at eq
      have m := S.mul_mem x.property (S.inv_mem y.property)
      change (x.val.1*y.val.1⁻¹,x.val.2*y.val.2⁻¹) ∈ S at m
      rw [eq,mul_inv_cancel] at m
      have z : x.val.1*y.val.1⁻¹ ∈ N := m
      rw [k,Subgroup.mem_bot,mul_inv_eq_one] at z
      exact Subtype.ext (Prod.ext z eq)
    let _ : Fintype S := Fintype.ofFinite S
    have eq : Fintype.card S=Fintype.card G :=
      le_antisymm (Fintype.card_le_of_injective _ hr) (Fintype.card_le_of_surjective _ hl)
    let fl : S ≃* G := MulEquiv.ofBijective l
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hl,eq⟩)
    let fr : S ≃* G := MulEquiv.ofBijective r
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hr,eq⟩)
    let e := fl.symm.trans fr
    have ex (x : S) : e x.val.1 = x.val.2 := by
      change fr (fl.symm (fl x)) = fr x
      rw [fl.symm_apply_apply]
    refine ⟨1,by intro x; simp,?_⟩
    rcases twist e with u|u
    · left
      intro x
      have t := u x.val.1
      rw [ex] at t
      simp [t]
    · right
      intro x
      have t := u x.val.1
      rw [ex] at t
      simp [t]
  · left
    exact (Subgroup.eq_top_iff' N).mp k

end Lift

namespace Lift
open ExtTest
set_option maxHeartbeats 2600000
variable {G : Type} [Group G] [Fintype G]

def classSize (k : Fin 5) : ℕ :=
  if k=0 then 1 else if k=1 then 15 else if k=2 then 20 else 12
def classOrd (k : Fin 5) : ℕ :=
  if k=0 then 1 else if k=1 then 2 else if k=2 then 3 else 5
def switch (k : Fin 5) : Fin 5 :=
  if k=3 then 4 else if k=4 then 3 else k

/-- A finite list of checkable target facts. No subgroup of a direct
power and no universal statement about automorphisms is an input here. -/
structure FiveClasses (G : Type) [Group G] [Fintype G] where
  code : G → Fin 5
  size : ∀ k, Fintype.card {g // code g = k} = classSize k
  ord : ∀ x, orderOf x=classOrd (code x)
  conj : ∀ x y, code x=code y ↔ ∃ u, u*x*u⁻¹=y
  rep : ∀ k, ∃ a b, code (a*b*a⁻¹*b⁻¹)=k
  flip : G →* G
  swapped : ∀ x, code (flip x) = switch (code x)

def row (x y p q : ℝ) (k : Fin 5) : ℝ :=
  if k=0 then 1 else if k=1 then x else if k=2 then y else if k=3 then p else q

lemma comm_five (t : FiveClasses G) : Commutators G := by
  intro x
  obtain ⟨a,b,e⟩ := t.rep (t.code x)
  obtain ⟨u,h⟩ := (t.conj _ _).mp e
  refine ⟨u*a*u⁻¹,u*b*u⁻¹,?_⟩
  rw [← h]
  simp only [mul_inv_rev, inv_inv, mul_assoc,inv_mul_cancel_left]

lemma columns_five (t : FiveClasses G) (e : G ≃* G) :
    (∀ x, t.code (e x)=t.code x) ∨ (∀ x, t.code (e x)=switch (t.code x)) := by
  obtain ⟨a,b,t3⟩ := t.rep 3
  let z := a*b*a⁻¹*b⁻¹
  have hz : t.code z=3 := t3
  have same (x : G) : t.code (e x)=t.code (e z) ↔ t.code x=3 := by
    rw [← hz,t.conj,t.conj]
    constructor
    · rintro ⟨u,h⟩
      refine ⟨e.symm u,e.injective ?_⟩
      simpa using h
    · rintro ⟨u,h⟩
      exact ⟨e u,by simpa using congrArg e h⟩
  have ord (x : G) : classOrd (t.code (e x))=classOrd (t.code x) := by
    rw [← t.ord,← t.ord,e.orderOf_eq]
  have zc : t.code (e z)=3 ∨ t.code (e z)=4 := by
    have o := ord z
    rw [hz] at o
    have g : ∀ k : Fin 5, classOrd k=classOrd 3 → k=3 ∨ k=4 := by decide +kernel
    exact g _ o
  rcases zc with k|k
  · left; intro x
    have h := same x
    rw [k] at h
    have f : ∀ i j : Fin 5, classOrd i=classOrd j → (i=3 ↔ j=3) → i=j := by decide +kernel
    exact f _ _ (ord x) h
  · right; intro x
    have h := same x
    rw [k] at h
    have f : ∀ i j : Fin 5, classOrd i=classOrd j → (i=4 ↔ j=3) → i=switch j := by decide +kernel
    exact f _ _ (ord x) h

theorem hist_five (t : FiveClasses G) (x y p q : ℝ) :
    Five.Histogram (fun g => row x y p q (t.code g))
      (fun g => row x y p q (t.code (t.flip g))) x y p q := by
  intro F
  let f : Fin 5 → ℝ := fun k => F (row x y p q k) (row x y p q (switch k))
  have e (k : Fin 5) : (∑ g : {g // t.code g=k}, f (t.code g.val)) = (classSize k:ℝ) * f k := by
    have a : (fun g : {g // t.code g=k} => f (t.code g.val)) = fun _ => f k :=
      funext fun g => congrArg f g.property
    rw [a]
    simp [t.size]
  simp only [t.swapped]
  change (∑ g, f (t.code g))=_
  rw [← Fintype.sum_fiberwise t.code (fun g => f (t.code g))]
  simp only [e]
  norm_num [Fin.sum_univ_succ,classSize,row,switch,f]
  ring

theorem reduce_five [IsSimpleGroup G] (t : FiveClasses G)
    {x y p q d : ℝ} (l : Five.Local x y p q d)
    (gr : ProperGram (fun g => row x y p q (t.code g))) :
    SubgroupTests (fun g => row x y p q (t.code g)) ↔
      ∀ i j : ℕ, 0 < i+j → 0 ≤ Five.B x y p q i j := by
  rw [Five.exact_three l]
  apply Five.subgroup_three _ t.flip (comm_five t) _ gr l (hist_five t x y p q)
  apply pair_simple
  intro e
  rcases columns_five t e with h|h
  · left; intro u; rw [h]
  · right; intro u; rw [h,t.swapped]
end Lift

namespace Lift
open ExtTest Five PellLoss
set_option maxHeartbeats 3000000

variable {G : Type} [Group G] [Fintype G] {A B : G → ℝ}

omit [Fintype G] in
lemma grams_add (h : ProperGram A) (k : ProperGram B) :
    ProperGram (fun x => A x + B x) := by
  intro S s
  obtain ⟨I,p,v,e⟩ := h S s
  obtain ⟨J,q,w,f⟩ := k S s
  let _ : Fintype I := p
  let _ : Fintype J := q
  refine ⟨I ⊕ J,inferInstance,fun x => Sum.elim (v x) (w x),?_⟩
  intro x y
  simp only [Complex.ofReal_add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  exact congrArg₂ (·+·) (e x y) (f x y)

omit [Fintype G] in
lemma grams_scale {a : ℝ} (ha : 0 ≤ a) (h : ProperGram A) :
    ProperGram (fun x => a*A x) := by
  intro S s
  obtain ⟨I,p,v,e⟩ := h S s
  let _ : Fintype I := p
  refine ⟨I,p,fun x i => ((Real.sqrt a:ℝ):ℂ)*v x i,?_⟩
  intro x y
  simp only [Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  have u := e x y
  dsimp only at u
  rw [u,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : ((Real.sqrt a:ℝ):ℂ)^2 = (a:ℂ) := by exact_mod_cast Real.sq_sqrt ha
  linear_combination -((starRingEnd ℂ) (v x i) * v y i) * eq

noncomputable def rawRow (r s c d : ℤ) (k : Fin 5) : ℝ :=
  row (at2 0 (-r) (r+s) d) (at3 0 c d) (at5 0 (-r) (r+s) c) (at5 0 (r+s) (-r) c) k +
    (if k=0 then (dim s c d:ℝ)-1 else 0)

noncomputable def valRow (r s c d : ℤ) (k : Fin 5) : ℝ :=
  let n := deg 0 ((-r:ℤ):ℝ) ((r+s:ℤ):ℝ) c d
  row (at2 0 ((-r:ℤ):ℝ) ((r+s:ℤ):ℝ) d/n) (at3 0 c d/n)
      (at5 0 ((-r:ℤ):ℝ) ((r+s:ℤ):ℝ) c/n) (at5 0 ((r+s:ℤ):ℝ) ((-r:ℤ):ℝ) c/n) k

def LocalSeeds (t : FiveClasses G) : Prop :=
  ProperGram (fun g => rawRow 1 0 0 1 (t.code g)) ∧
  ProperGram (fun g => rawRow 0 0 1 0 (t.code g)) ∧
  ProperGram (fun g => rawRow 0 0 0 1 (t.code g))

lemma linear_row (r c d : ℤ) (k : Fin 5) :
    rawRow r 0 c d k =
    (r:ℝ)*rawRow 1 0 0 1 k+(c:ℝ)*rawRow 0 0 1 0 k+
       ((d:ℝ)-r)*rawRow 0 0 0 1 k := by
  fin_cases k <;> norm_num [rawRow,dim,row,at2,at3,at5,sum5] <;> ring

lemma normalize_row (r c d : ℤ) (hn : 0 < dim 0 c d) (k : Fin 5) :
    valRow r 0 c d k = (dim 0 c d:ℝ)⁻¹ * rawRow r 0 c d k := by
  have hd : (0:ℝ) < dim 0 c d := by exact_mod_cast hn
  have e : deg 0 ((-r:ℤ):ℝ) ((r+0:ℤ):ℝ) c d = (dim 0 c d:ℝ) := by
    simp [deg,dim]
  unfold valRow
  dsimp only
  rw [e]
  fin_cases k <;> norm_num [rawRow,row,at2,at3,at5,sum5,div_eq_mul_inv] <;>
    ring_nf
  exact (mul_inv_cancel₀ hd.ne').symm

theorem seeds_suffice (t : FiveClasses G) (seed : LocalSeeds t)
    (r c d : ℤ) (hr : 0 < r) (hc : 0 ≤ c) (hd : r ≤ d) :
    ProperGram (fun g => valRow r 0 c d (t.code g)) := by
  have hn : 0 < dim 0 c d := by unfold dim; omega
  have x := grams_scale (show (0:ℝ) ≤ r by exact_mod_cast hr.le) seed.1
  have y := grams_scale (show (0:ℝ) ≤ c by exact_mod_cast hc) seed.2.1
  have z := grams_scale (show (0:ℝ) ≤ (d:ℝ)-r by exact_mod_cast sub_nonneg.mpr hd) seed.2.2
  have p : (0:ℝ) < dim 0 c d := by exact_mod_cast hn
  have w := grams_scale (inv_nonneg.mpr p.le) (grams_add (grams_add x y) z)
  have e : (fun g => valRow r 0 c d (t.code g)) = fun g =>
      (dim 0 c d:ℝ)⁻¹ * ((r:ℝ)*rawRow 1 0 0 1 (t.code g)+(c:ℝ)*rawRow 0 0 1 0 (t.code g)+
        ((d:ℝ)-r)*rawRow 0 0 0 1 (t.code g)) := by
    funext g
    rw [normalize_row _ _ _ hn,linear_row]
  rw [e]
  exact w

def Full (t : FiveClasses G) (r s c d : ℤ) : Prop :=
  validZ 0 (-r) (r+s) c d = true ∧
  ProperGram (fun g => valRow r s c d (t.code g)) ∧
  SubgroupTests (fun g => valRow r s c d (t.code g))

theorem full_iff [IsSimpleGroup G] (t : FiveClasses G) (r s c d : ℤ) :
    Full t r s c d ↔ Pass 0 r s c d ∧ ProperGram (fun g => valRow r s c d (t.code g)) := by
  rw [pass_iff_moments]
  unfold Full
  constructor
  · rintro ⟨h,p,u⟩
    have a := (local_table _ _ _ _ _ h).2
    simp only [Int.cast_zero] at a
    refine ⟨⟨h,?_⟩,p⟩
    simpa only [Moments,Int.cast_zero] using (reduce_five t a p).mp u
  · rintro ⟨⟨h,u⟩,p⟩
    have a := (local_table _ _ _ _ _ h).2
    simp only [Int.cast_zero] at a
    refine ⟨h,p,(reduce_five t a p).mpr ?_⟩
    simpa only [Moments,Int.cast_zero] using u
end Lift

namespace Lift
open ExtTest Five PellLoss
set_option maxHeartbeats 1700000
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

theorem full_budget (t : FiveClasses G) (seed : LocalSeeds t)
    {r H : ℤ} (hr : 0 < r) :
    (∃ s c d, Full t r s c d ∧ dim s c d ≤ H) ↔ Affordable r H := by
  have keep : Keeps (fun a u v w => ProperGram (fun g => valRow a u v w (t.code g))) :=
    fun a v w ha hv hw => seeds_suffice t seed a v w ha hv hw
  rw [same_budget keep hr]
  simp only [full_iff,and_assoc]

theorem full_slice (t : FiveClasses G) (seed : LocalSeeds t) {D : ℕ}
    {i : Triple} (w : Window D i) : Full t i.1 0 i.2.1 i.2.2 ↔ Accept i := by
  rw [full_iff,and_iff_left (seeds_suffice t seed _ _ _ w.1 w.2.1 w.2.2.1)]
  rfl

def GroupBudget (t : FiveClasses G) (D b : ℕ) : Prop :=
  Model xy (within D) (fun i => ∃ s c d, Full t i.1 s c d ∧ dim s c d ≤ i.2) b
def GroupCoeff (t : FiveClasses G) (D b : ℕ) : Prop :=
  Model pt (Window D) (fun i => Full t i.1 0 i.2.1 i.2.2) b

theorem ranks_transfer (t : FiveClasses G) (seed : LocalSeeds t) (D : ℕ) :
    GroupBudget t D = BModel D ∧ GroupCoeff t D = CModel D := by
  constructor
  · funext b
    apply propext
    unfold GroupBudget BModel Model
    constructor
    · rintro ⟨K,h,f⟩
      exact ⟨K,h,fun i w => (full_budget t seed w.1).symm.trans (f i w)⟩
    · rintro ⟨K,h,f⟩
      exact ⟨K,h,fun i w => (full_budget t seed w.1).trans (f i w)⟩
  · funext b
    apply propext
    unfold GroupCoeff CModel Model
    constructor
    · rintro ⟨K,h,f⟩
      exact ⟨K,h,fun i w => (full_slice t seed w).symm.trans (f i w)⟩
    · rintro ⟨K,h,f⟩
      exact ⟨K,h,fun i w => (full_slice t seed w).trans (f i w)⟩
end Lift

#print axioms Lift.local_table
#print axioms Lift.table_scores
#print axioms Lift.pass_iff_moments
#print axioms Lift.all_length_budget
#print axioms Lift.all_length_coeff
#print axioms Lift.group_link
#print axioms Lift.pair_simple
#print axioms Lift.comm_five
#print axioms Lift.columns_five
#print axioms Lift.hist_five
#print axioms Lift.reduce_five
#print axioms Lift.grams_add
#print axioms Lift.grams_scale
#print axioms Lift.linear_row
#print axioms Lift.normalize_row
#print axioms Lift.seeds_suffice
#print axioms Lift.full_iff
#print axioms Lift.full_budget
#print axioms Lift.full_slice
#print axioms Lift.ranks_transfer
