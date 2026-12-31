module

public import Q3.Diameter

@[expose] public section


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
