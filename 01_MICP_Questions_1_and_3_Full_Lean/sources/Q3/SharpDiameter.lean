module

public import Q3.StrictGrowth

@[expose] public section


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
