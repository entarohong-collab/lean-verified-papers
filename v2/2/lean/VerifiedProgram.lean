import VerifiedCore
set_option Elab.async false
namespace UV
open Finset
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

section
variable {n m : ℕ}
def counter (A : Steps n m) (g : List (Row n)) (k : String) (c : J) : Option (Proven A g) := do
  if k == "witness" then
    guard (certKeys c ["word","output_index","value"])
    let i ← idx g.length ((field c "output_index").getD (.int 0))
    let w ← word m (← field c "word")
    return ⟨pull A (g.get i) w,from_word A _ (List.get_mem _ _) w⟩
  else if k == "ray_refutation" then
    guard (certKeys c ["word_rows","ray","value"])
    ray A g (← entryRows A g none c) (← field c "ray")
  else
    guard (k == "poly_jordan_refutation")
    jordan A g c

theorem refutes {A : Steps n m} {g : List (Row n)} {x : Row n}
    (r : Proven A g) (h : dot r.val x < 0) : ¬ Good A g (emb x) := by
  intro hg
  have hp := r.property _ hg
  rw [ev_emb] at hp
  exact (not_lt_of_ge hp) (by exact_mod_cast h)

structure Hybrid (A : Steps n m) (g : Row n) where
  j : Fin m
  r : Row n
  u : Row n
  v : Row n
  t : ℚ
  s : ℚ
  p : ℚ
  c : ℚ
  spectral : 0 < t ∧ s*s < 4*p ∧ p < t*t ∧ c*(4*p-s*s) = 4
  split : g = r+u
  dynamics : ∀ i, extR r (A i) = t • r ∧ extR u (A i) = v ∧ extR v (A i) = s • v - p • u

def hybrid (A : Steps n m) (g : Row n) (z : J) : Option (Hybrid A g) := do
  let j ← idx m (.int 0)
  guard (n == 3 && m == 1)
  let t ← num (← field z "lambda_")
  let p ← num (← field z "quad_p")
  let s ← num (← field z "quad_s")
  let c ← num (← field z "scale_c")
  let r ← vec n (← field z "r_vec")
  let u ← vec n (← field z "e0")
  let v ← vec n (← field z "e1")
  guard (r ≠ 0)
  if h : (0 < t ∧ s*s < 4*p ∧ p < t*t ∧ c*(4*p-s*s) = 4) ∧ g = r+u ∧
      ∀ i, extR r (A i) = t • r ∧ extR u (A i) = v ∧ extR v (A i) = s • v - p • u then
    return ⟨j,r,u,v,t,s,p,c,h.1,h.2.1,h.2.2⟩
  else none

variable {A : Steps n m} {g : Row n} (b : Hybrid A g)
noncomputable def Hybrid.energy (x : X n) : ℝ :=
  b.c * (ev b.v x ^ 2 - b.s * ev b.v x * ev b.u x + b.p * ev b.u x ^ 2)

def Hybrid.cone (x : X n) := 0 ≤ ev b.r x ∧ b.energy x ≤ ev b.r x ^ 2


end

section
variable {n m : ℕ} {A : Steps n m} {g : Row n} (b : Hybrid A g)
theorem Hybrid.gap : (0:ℝ) < b.t ∧ (0:ℝ) ≤ b.p ∧ (b.p:ℝ) < (b.t:ℝ)^2 := by
  obtain ⟨ht,hs,hp,_⟩ := b.spectral
  have h : 0 ≤ b.p := by nlinarith only [hs, sq_nonneg b.s]
  rw [sq]
  exact_mod_cast And.intro ht (And.intro h hp)

theorem Hybrid.energy_lo (x : X n) : ev b.u x ^ 2 ≤ b.energy x := by
  have h : (0:ℝ) < 4*b.p-b.s*b.s := sub_pos.mpr (by exact_mod_cast b.spectral.2.1)
  have hc : (b.c:ℝ)*(4*b.p-b.s*b.s) = 4 := by exact_mod_cast b.spectral.2.2.2
  apply le_of_mul_le_mul_right _ h
  unfold Hybrid.energy
  rw [mul_right_comm (b.c:ℝ), hc]
  nlinarith only [sq_nonneg (2 * ev b.v x - b.s * ev b.u x)]

theorem Hybrid.evolve (i : Fin m) (x : X n) :
    ev b.r (step (A i) x) = b.t * ev b.r x ∧
    b.energy (step (A i) x) = b.p * b.energy x := by
  obtain ⟨h,h',h''⟩ := b.dynamics i
  refine ⟨by rw [← ev_ext,h,ev_sc],?_⟩
  unfold Hybrid.energy
  rw [← ev_ext,← ev_ext,h'',h',ev_sub,ev_sc,ev_sc]
  ring


end

section
variable {n m : ℕ} {A : Steps n m} {g : Row n} (b : Hybrid A g)
theorem Hybrid.decomp (x : X n) : ev g x = ev b.r x + ev b.u x :=
  (congrArg (fun r => ev r x) b.split).trans (ev_add b.r b.u x)

set_option maxHeartbeats 100000 in
theorem Hybrid.required : Needed A [g] b.r := by
  intro x hx
  refine Paths.hybrid_complex_eigenray_necessary (step:=step ∘ A) (safe:=Safe [g])
    (u:=ev g) (r:=ev b.r) (e:=ev b.u) (E:=b.energy) (lam:=(b.t:ℝ)) (mu2:=(b.p:ℝ))
    [b.j] b.gap.1 b.gap.2.1 b.gap.2.2 ?_ b.decomp ?_ b.energy_lo ?_ ?_ hx
  · exact fun _ h => h [] g (List.mem_singleton_self g)
  · exact fun y => (sq_nonneg _).trans (b.energy_lo y)
  · intro y
    change ev b.r (step (A b.j) y) = (b.t:ℝ) * ev b.r y
    exact (b.evolve b.j y).1
  · intro y
    change b.energy (step (A b.j) y) ≤ (b.p:ℝ) * b.energy y
    exact (b.evolve b.j y).2.le
end

section
variable {n m : ℕ} {A : Steps n m} {g : Row n} (b : Hybrid A g)
theorem cone_out (r u : ℝ) (h : 0 ≤ r) (k : u^2 ≤ r^2) : 0 ≤ r+u := by
  have h' : -u ≤ r := le_of_sq_le_sq (by rw [neg_sq];exact k) h
  linarith only [h']
theorem Hybrid.suffices_at (x : X n) (h : b.cone x) : Good A [g] x := by
  refine Paths.induction_bound (step:=step ∘ A) (safe:=Safe [g]) (inv:=b.cone) ?_ ?_ h
  · intro y hy a ha
    have he : a = g := List.mem_singleton.mp ha
    rw [he,b.decomp y]
    exact cone_out _ _ hy.1 ((b.energy_lo y).trans hy.2)
  · intro i y hy
    change b.cone (step (A i) y)
    unfold Hybrid.cone
    rw [(b.evolve i y).1,(b.evolve i y).2,mul_pow]
    exact ⟨mul_nonneg b.gap.1.le hy.1,(mul_le_mul_of_nonneg_left hy.2 b.gap.2.1).trans
      (mul_le_mul_of_nonneg_right b.gap.2.2.le (sq_nonneg _))⟩
end

section
variable {n m : ℕ} {A : Steps n m} {g : Row n} (b : Hybrid A g)
def Hybrid.enters (y : Row n) :=
  0 ≤ dot b.r y ∧
    b.c * (dot b.v y ^ 2 - b.s * dot b.v y * dot b.u y + b.p * dot b.u y ^ 2) ≤ dot b.r y ^ 2
instance (y : Row n) : Decidable (b.enters y) := by unfold Hybrid.enters;infer_instance

def Hybrid.run (b : Hybrid A g) : ℕ → Row n → Bool
  | 0,y => decide (b.enters y)
  | k+1,y => decide (0 ≤ dot g y) && b.run k (act (A b.j) y)

theorem Hybrid.run_ok (eq : ∀ i, i = b.j) (k : ℕ) (y : Row n)
    (hr : b.run k y = true) : Good A [g] (emb y) := by
  induction k generalizing y with
  | zero =>
    apply b.suffices_at
    simp only [Hybrid.run,decide_eq_true_eq,Hybrid.enters] at hr
    simp only [Hybrid.cone,Hybrid.energy,ev_emb]
    exact_mod_cast hr
  | succ k ih =>
    simp only [Hybrid.run,Bool.and_eq_true,decide_eq_true_eq] at hr
    intro w
    cases w with
    | nil =>
      intro r h
      obtain rfl := List.mem_singleton.mp h
      change 0 ≤ ev _ (emb y)
      rw [ev_emb]
      exact_mod_cast hr.1
    | cons i w =>
      rw [eq i]
      change Safe [g] (Paths.walk (step ∘ A) (step (A b.j) (emb y)) w)
      rw [step_emb]
      exact ih _ hr.2 w
end

section
variable {n : ℕ}
def qe (P : Mat n) (y : Row n) := ∑ i, y i * dot (P i) y
noncomputable def form (P : Mat n) (x : X n) : ℝ := ∑ i, x i * ev (P i) x
theorem form_rat (P : Mat n) (y : Row n) : form P (emb y) = (qe P y:ℝ) := by
  simp only [form,qe,ev_emb,Rat.cast_sum,Rat.cast_mul];rfl
@[simp] theorem form_zero (x : X n) : form 0 x = 0 := by simp [form]
theorem form_add (P Q : Mat n) (x : X n) : form (P+Q) x = form P x + form Q x := by
  simp only [form,Pi.add_apply,ev_add,mul_add,sum_add_distrib]
theorem form_sub (P Q : Mat n) (x : X n) : form (P-Q) x = form P x - form Q x := by
  simp only [form,Pi.sub_apply,ev_sub,mul_sub,sum_sub_distrib]
theorem form_sc (a : ℚ) (P : Mat n) (x : X n) : form (a • P) x = a * form P x := by
  simp only [form,Pi.smul_apply,ev_sc,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)
def conjM (A P : Mat n) : Mat n := fun i => ∑ j, A j i • extR (P j) A
theorem ev_finsum {ι : Type} (S : Finset ι) (v : ι → Row n) (x : X n) :
    ev (∑ i ∈ S, v i) x = ∑ i ∈ S, ev (v i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h,sum_insert h,ev_add,ih]
theorem form_conj (A P : Mat n) (x : X n) :
    form (conjM A P) x = form P (step A x) := by
  unfold form conjM
  simp only [ev_finsum,ev_sc,ev_ext,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change _ = (∑ i, (A j i:ℝ) * x i) * ev (P j) (step A x)
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

abbrev Term (d : ℕ) := {w : ℚ // 0 ≤ w} × Row d × ℚ
def gram (l : List (Term n)) : Mat n := l.foldr
  (fun z G => (fun i => (z.1.val * z.2.1 i) • z.2.1) + G) 0
def lin (l : List (Term n)) : Row n := l.foldr
  (fun z g => (2 * z.1.val * z.2.2) • z.2.1 + g) 0
def cst (l : List (Term n)) : ℚ := l.foldr (fun z a => z.1.val * z.2.2^2 + a) 0
theorem rank_form (w : ℚ) (v : Row n) (x : X n) :
    form (fun i => (w*v i) • v) x = w * (ev v x)^2 := by
  rw [sq,← mul_assoc]
  change _ = (w:ℝ) * (∑ i, (v i:ℝ)*x i) * ev v x
  simp only [form,ev_sc,Rat.cast_mul,mul_sum,sum_mul]
  exact sum_congr rfl (fun i _ => by ring)
theorem gram_pos (l : List (Term n)) (x : X n) : 0 ≤ form (gram l) x := by
  induction l with
  | nil => change 0 ≤ form 0 x;simp
  | cons z l ih =>
    change 0 ≤ form ((fun i => (z.1.val*z.2.1 i) • z.2.1) + gram l) x
    rw [form_add,rank_form]
    exact add_nonneg (mul_nonneg (by exact_mod_cast z.1.property) (sq_nonneg _)) ih
theorem sq_pos (l : List (Term n)) (x : X n) :
    0 ≤ form (gram l) x + ev (lin l) x + cst l := by
  induction l with
  | nil => change 0 ≤ form 0 x + ev 0 x + ((0:ℚ):ℝ);simp
  | cons z l ih =>
    change 0 ≤ form ((fun i => (z.1.val*z.2.1 i) • z.2.1) + gram l) x +
      ev ((2*z.1.val*z.2.2) • z.2.1 + lin l) x + ((z.1.val*z.2.2^2 + cst l:ℚ):ℝ)
    rw [form_add,rank_form,ev_add,ev_sc]
    push_cast
    have h : (0:ℝ) ≤ z.1.val := by exact_mod_cast z.1.property
    linarith only [ih,mul_nonneg h (sq_nonneg (ev z.2.1 x + z.2.2))]

end

section
variable {n m : ℕ}
def readTerm (n : ℕ) (shift : Bool) (z : J) : Option (Term n) := do
  let a :: b :: l ← items z | none
  let w ← num a
  let v ← vec n b
  let q ← if shift then do
      let [c] := l | none
      num c
    else do
      guard l.isEmpty
      pure 0
  if h : 0 ≤ w then return (⟨w,h⟩,v,q)
  else none

def readTerms (n : ℕ) (shift : Bool) (z : J) : Option (List (Term n)) := do
  let l ← items z
  guard (l.length ≤ 512 && l.length * n*n ≤ 250000)
  l.mapM (readTerm n shift)

def Invariant (A : Steps n m) (P : X n → Prop) (g : X n → Prop) :=
  ∀ x, P x → Paths.Always (step ∘ A) g x

def Quad (P : Mat n) (x : X n) := 0 ≤ form P x
def Offset (g : Row n) (b : ℚ) (x : X n) := 0 ≤ ev g x + b
def Inside (P : Mat n) (r : ℚ) (x : X n) := form P x ≤ r

structure Ellip (A : Steps n m) (g : Row n) (b : ℚ) where
  P : Mat n
  r : ℚ
  pos : 0 < r
  psd : ∀ x, 0 ≤ form P x
  ok : Invariant A (Inside P r) (Offset g b)

theorem output_safe (P : Mat n) (g : Row n) (b r t s : ℚ) (l : List (Term n))
    (ht : 0 < t) (hs : 0 ≤ s) (hP : gram l = t • P) (hg : lin l = g)
    (hb : s + cst l = b - t*r) (x : X n) (hx : Inside P r x) : Offset g b x := by
  have h := sq_pos l x
  rw [hP,hg,form_sc] at h
  have st : (0:ℝ) ≤ s := by exact_mod_cast hs
  have tt : (0:ℝ) < t := by exact_mod_cast ht
  have he : (s:ℝ) + cst l = b - (t:ℝ)*r := by exact_mod_cast hb
  unfold Offset
  unfold Inside at hx
  linarith only [h,st,he,mul_le_mul_of_nonneg_left hx tt.le]

def ellipsoid (A : Steps n m) (g : Row n) (b : ℚ) (c : J) : Option (Ellip A g b) := do
  guard (certKeys c ["P","R2","max_R2","lambda_","slack","P_sos","step_sos","output_sos"])
  let P ← mat n (← field c "P")
  let r ← num (← field c "R2")
  let t ← num (← field c "lambda_")
  let s ← num (← field c "slack")
  let l ← readTerms n true (← field c "output_sos")
  let p ← readTerms n false (← field c "P_sos")
  let f ← fixed m (readTerms n false) (← items (← field c "step_sos"))
  if h : 0 < r ∧ 0 < t ∧ 0 ≤ s ∧ gram l = t • P ∧ lin l = g ∧
      s + cst l = b - t*r ∧ gram p = P ∧ ∀ i, gram (f i) = P - conjM (A i) P then
    return ⟨P,r,h.1,fun x => h.2.2.2.2.2.2.1 ▸ gram_pos p x,by
      obtain ⟨_,ht,hs,hP,hg,hb,_,hf⟩ := h
      apply Paths.induction_bound (output_safe P g b r t s l ht hs hP hg hb)
      intro i x hx
      have diff := gram_pos (f i) x
      rw [hf,form_sub,form_conj] at diff
      exact (sub_nonneg.mp diff).trans hx⟩
  else none

def quadratic (A : Steps n m) (Q : Mat n) (c : J) :
    Option {_u : Unit // Invariant A (Quad Q) (Quad Q)} := do
  guard (certKeys c ["Q","alphas","step_sos"])
  guard ((← mat n (← field c "Q")) = Q)
  let a ← vec m (← field c "alphas")
  let f ← fixed m (readTerms n false) (← items (← field c "step_sos"))
  if h : ∀ i, 0 ≤ a i ∧ gram (f i) = conjM (A i) Q - a i • Q then
    return ⟨(),by
      apply Paths.induction_bound (inv:=Quad Q) (fun _ hx => hx)
      intro i x hx
      have diff := gram_pos (f i) x
      rw [(h i).2,form_sub,form_conj,form_sc] at diff
      exact (mul_nonneg (by exact_mod_cast (h i).1) hx).trans (sub_nonneg.mp diff)⟩
  else none
end

section
abbrev Key := ℕ × ℕ × ℕ
abbrev Poly := List (Key × ℚ)
abbrev Triple (α : Type) := α × α × α
abbrev Point := Triple ℝ

def mono {R : Type} [CommRing R] (k : Key) (x : Triple R) :=
  x.1^k.1 * x.2.1^k.2.1 * x.2.2^k.2.2
noncomputable def pe (l : Poly) (x : Point) : ℝ :=
  (l.map (fun z => (z.2:ℝ) * mono z.1 x)).sum
def pr (l : Poly) (x : Triple ℚ) : ℚ := (l.map (fun z => z.2 * mono z.1 x)).sum
noncomputable def tripleCast (x : Triple ℚ) : Point := (x.1,x.2.1,x.2.2)
@[simp] theorem pe_nil (x : Point) : pe [] x = 0 := by simp [pe]
theorem pe_cons (z : Key × ℚ) (l : Poly) (x : Point) :
    pe (z :: l) x = (z.2:ℝ) * mono z.1 x + pe l x := by simp [pe]
theorem pe_pr (l : Poly) (x : Triple ℚ) : pe l (tripleCast x) = (pr l x:ℝ) := by
  induction l with
  | nil => simp [pr]
  | cons z l ih =>
    rw [pe_cons,ih]
    simp [pr,mono,tripleCast]
theorem pe_append (l u : Poly) (x : Point) : pe (l++u) x = pe l x + pe u x := by
  simp [pe]

def insertTerm (z : Key × ℚ) : Poly → Poly
  | [] => [z]
  | a :: l => if z.1 = a.1 then (a.1,z.2+a.2)::l else a::insertTerm z l
def polyMerge (u : Poly) := u.foldl (fun l z => insertTerm z l) []
def vanishes (u : Poly) : Bool := (polyMerge u).all (fun z => decide (z.2 = 0))

theorem pe_insert (z : Key × ℚ) (l : Poly) (x : Point) :
    pe (insertTerm z l) x = z.2 * mono z.1 x + pe l x := by
  induction l with
  | nil => exact pe_cons .. 
  | cons a l ih =>
    rw [insertTerm,pe_cons a]
    split
    · rename_i h
      rw [pe_cons,h];simp only [Rat.cast_add];ring
    · rw [pe_cons,ih];ring

theorem pe_fold (l u : Poly) (x : Point) :
    pe (l.foldl (fun v z => insertTerm z v) u) x = pe l x + pe u x := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons,ih,pe_insert,pe_cons];ring
theorem pe_vanish {l : Poly} (h : vanishes l = true) (x : Point) : pe l x = 0 := by
  have h0 : pe (polyMerge l) x = 0 := by
    unfold vanishes at h
    generalize polyMerge l = u at *
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [pe_cons,h.1,ih h.2];simp
  simpa only [polyMerge,pe_fold,pe_nil,add_zero] using h0

def pscale (c : ℚ) (l : Poly) : Poly := l.map (fun z => (z.1,c*z.2))
def timesOne (a : Key × ℚ) (l : Poly) : Poly := l.map (fun z => (a.1+z.1,a.2*z.2))
def pmul (u l : Poly) : Poly := u.flatMap (fun a => timesOne a l)
theorem pe_scale (c : ℚ) (l : Poly) (x : Point) : pe (pscale c l) x = c * pe l x := by
  induction l with
  | nil => simp [pscale]
  | cons a l ih =>
    change pe ((a.1,c*a.2)::pscale c l) x = _
    rw [pe_cons,ih,pe_cons];simp only [Rat.cast_mul];ring
theorem pe_one (a : Key × ℚ) (l : Poly) (x : Point) :
    pe (timesOne a l) x = (a.2:ℝ) * mono a.1 x * pe l x := by
  induction l with
  | nil => simp [timesOne]
  | cons z l ih =>
    change pe ((a.1+z.1,a.2*z.2)::timesOne a l) x = _
    rw [pe_cons,ih,pe_cons];simp only [mono,Prod.fst_add,Prod.snd_add,pow_add,Rat.cast_mul];ring
theorem pe_mul (u l : Poly) (x : Point) : pe (pmul u l) x = pe u x * pe l x := by
  induction u with
  | nil => simp [pmul]
  | cons a u ih =>
    change pe (timesOne a l ++ pmul u l) x = _
    rw [pe_append,pe_one,ih,pe_cons];ring
end

section
abbrev Flow := Triple Poly
def partialX (l : Poly) : Poly := l.map fun z => ((z.1.1-1,z.1.2),z.2*z.1.1)
def partialY (l : Poly) : Poly := l.map fun z => ((z.1.1,z.1.2.1-1,z.1.2.2),z.2*z.1.2.1)
def partialZ (l : Poly) : Poly := l.map fun z => ((z.1.1,z.1.2.1,z.1.2.2-1),z.2*z.1.2.2)
def lie (f : Flow) (l : Poly) : Poly :=
  pmul (partialX l) f.1 ++ pmul (partialY l) f.2.1 ++ pmul (partialZ l) f.2.2
def AtFlow (f : Flow) (x : ℝ → Point) (t : ℝ) :=
  HasDerivAt (fun u => (x u).1) (pe f.1 (x t)) t ∧
  HasDerivAt (fun u => (x u).2.1) (pe f.2.1 (x t)) t ∧
  HasDerivAt (fun u => (x u).2.2) (pe f.2.2 (x t)) t

theorem chain_rule (l : Poly) (f : Flow) (x : ℝ → Point) (t : ℝ) (h : AtFlow f x t) :
    HasDerivAt (fun u => pe l (x u)) (pe (lie f l) (x t)) t := by
  simp only [lie,pe_append,pe_mul]
  induction l with
  | nil =>
    simp only [partialX,partialY,partialZ,List.map_nil,pe_nil,zero_mul,add_zero]
    exact hasDerivAt_const _ _
  | cons a l ih =>
    have d := (((h.1.pow a.1.1).mul (h.2.1.pow a.1.2.1)).mul
      (h.2.2.pow a.1.2.2)).const_mul (a.2:ℝ)
    simp only [partialX,partialY,partialZ,List.map_cons,pe_cons]
    simp only [partialX,partialY,partialZ] at ih
    unfold mono
    convert d.add ih using 1
    simp only [Pi.pow_apply,Pi.mul_apply]
    push_cast
    ring

def Decays (f : Flow) (V : Poly) : Prop :=
  (∃ x y, pe V x ≠ pe V y) ∧ ∀ x t, AtFlow f x t →
    HasDerivAt (fun u => pe V (x u)) (pe (lie f V) (x t)) t ∧ pe (lie f V) (x t) ≤ 0

def Positive (V : Poly) (eps : ℚ) : Prop := 0 < eps ∧ pe V (0,0,0) = 0 ∧
  ∀ x : Point, eps * (x.1^2 + x.2.1^2 + x.2.2^2) ≤ pe V x
theorem strictly_positive {V : Poly} {eps : ℚ} (h : Positive V eps)
    (x : Point) (hx : x ≠ (0,0,0)) : 0 < pe V x := by
  apply lt_of_lt_of_le _ (h.2.2 x)
  apply mul_pos (by exact_mod_cast h.1)
  by_contra! hn
  have a : x.1 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
  have b : x.2.1 = 0 := by nlinarith [sq_nonneg x.2.2]
  have c : x.2.2 = 0 := by nlinarith
  exact hx (Prod.ext a (Prod.ext b c))
end

section
def basis1 : List Key := [(1,0,0),(0,1,0),(0,0,1)]
def basis2 : List Key := [(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
abbrev Square := {q : ℚ // 0 ≤ q} × Poly
def sos (l : List Square) : Poly := l.flatMap fun s => pscale s.1.val (pmul s.2 s.2)
theorem sos_nonneg (l : List Square) (x : Point) : 0 ≤ pe (sos l) x := by
  induction l with
  | nil => simp [sos]
  | cons a l ih =>
    change 0 ≤ pe (pscale a.1.val (pmul a.2 a.2) ++ sos l) x
    rw [pe_append,pe_scale,pe_mul]
    exact add_nonneg (mul_nonneg (by exact_mod_cast a.1.property) (mul_self_nonneg _)) ih

def readSquares (base : List Key) (z : J) : Option (List Square) := do
  let l ← items z
  guard (l.length ≤ 256)
  l.mapM fun a => do
    let [w,v] ← items a | none
    let t ← num w
    let u ← ratVec base.length v
    if h : 0 ≤ t then return (⟨t,h⟩,base.zip u) else none

def normPoly : Poly := [((2,0,0),1),((0,2,0),1),((0,0,2),1)]
def unitPoly (a : ℚ) : Poly := [((0,0,0),a)]
theorem pe_unit (a : ℚ) (x : Point) : pe (unitPoly a) x = (a:ℝ) := by
  simp [unitPoly,pe_cons,mono]
theorem pe_norm (x : Point) : pe normPoly x = x.1^2 + x.2.1^2 + x.2.2^2 := by
  simp [normPoly,pe_cons,mono,add_assoc]

def readExp (k : String) : Option Key := do
  let s := k.trimAscii.toString
  let t := if (s.startsWith "(" && s.endsWith ")") || (s.startsWith "[" && s.endsWith "]")
    then ((s.drop 1).dropEnd 1).toString else s
  let [a,b,c] := (t.splitOn ",").map (fun p => p.trimAscii.toString) | none
  guard (a.length ≤ 3 && b.length ≤ 3 && c.length ≤ 3)
  let i ← a.toNat?
  let j ← b.toNat?
  let l ← c.toNat?
  guard (max i (max j l) ≤ 32)
  return (i,j,l)
def readPoly (j : J) : Option Poly := do
  let .obj l := j | none
  guard (l.length ≤ 128)
  let p : Poly ← l.mapM fun (s,u) => do return (← readExp s, ← num u)
  guard (p.map Prod.fst).Nodup
  return p.filter (fun z => z.2 != 0)

def decayProof (f : Flow) (V : Poly) (c : J) : Option {_u : Unit // Decays f V} := do
  guard (certKeys c ["const_slack","deg2_sos","deg4_gram","deg4_sos","v_pos_def_eps",
    "v_minus_eps_deg2_sos","v_minus_eps_deg4_sos"])
  let probes : List (Triple ℚ) :=
    [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,2,3),(2,3,1),(3,1,2),(-2,3,-5)]
  let y ← probes.find? (fun x => pr V x != pr V (0,0,0))
  let s ← num (← field c "const_slack")
  let l ← readSquares basis1 (← field c "deg2_sos")
  let m ← readSquares basis2 (← field c "deg4_sos")
  guard (V.length * (f.1.length + f.2.1.length + f.2.2.length) ≤ 8192)
  if h : pr V y ≠ pr V (0,0,0) ∧ 0 ≤ s ∧
      vanishes (lie f V ++ unitPoly s ++ sos l ++ sos m) = true then
    return ⟨(),by
      refine ⟨⟨tripleCast y,tripleCast (0,0,0),?_⟩,?_⟩
      · rw [pe_pr,pe_pr];exact_mod_cast h.1
      intro x t ht
      refine ⟨chain_rule V f x t ht,?_⟩
      have hz := pe_vanish h.2.2 (x t)
      simp only [pe_append,pe_unit] at hz
      have hs : (0:ℝ) ≤ s := by exact_mod_cast h.2.1
      linarith only [hz,hs,sos_nonneg l (x t),sos_nonneg m (x t)]⟩
  else none

def pdProof (V : Poly) (c : J) : Option {e : ℚ // Positive V e} := do
  let e ← num (← field c "v_pos_def_eps")
  let l ← readSquares basis1 (← field c "v_minus_eps_deg2_sos")
  let m ← readSquares basis2 ((field c "v_minus_eps_deg4_sos").getD (.arr []))
  if h : 0 < e ∧ pr V (0,0,0) = 0 ∧
      vanishes (pscale (-1) V ++ pscale e normPoly ++ sos l ++ sos m) = true then
    return ⟨e,h.1,by
      have hz := pe_pr V (0,0,0)
      rw [h.2.1] at hz
      simpa only [tripleCast,Rat.cast_zero] using hz,by
      intro x
      have hz := pe_vanish h.2.2 x
      simp only [pe_append,pe_scale,pe_norm,Rat.cast_neg,Rat.cast_one] at hz
      linarith only [hz,sos_nonneg l x,sos_nonneg m x]⟩
  else none
end

section
variable {n m : ℕ}
def aug (a : Row n) (q : ℚ) : Row (n+1) := Fin.snoc a q
noncomputable def liftX (x : X n) : X (n+1) := Fin.snoc x 1
def affineMat (M : Mat n) (b : Row n) : Mat (n+1) :=
  Fin.snoc (fun i => aug (M i) (b i)) (aug 0 1)
def affA (A : Steps n m) (b : Fin m → Row n) : Steps (n+1) m := fun i => affineMat (A i) (b i)
def affG (g : List (Row n × ℚ)) : List (Row (n+1)) := g.map (fun a => aug a.1 a.2)
noncomputable def motion (A : Steps n m) (b : Fin m → Row n) (i : Fin m) (x : X n) :=
  step (A i) x + emb (b i)
def guards (g : List (Row n × ℚ)) (x : X n) := ∀ a ∈ g, 0 ≤ ev a.1 x + a.2

theorem aug_ev (a : Row n) (q : ℚ) (x : X n) : ev (aug a q) (liftX x) = ev a x + q := by
  unfold ev aug liftX
  rw [Fin.sum_univ_castSucc]
  simp
theorem aug_emb (a : Row n) : emb (aug a 1) = liftX (emb a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftX,aug,emb]
theorem aug_step (M : Mat n) (b : Row n) (x : X n) :
    step (affineMat M b) (liftX x) = liftX (step M x + emb b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [step,affineMat,Fin.snoc_last,aug_ev,ev_zero,Rat.cast_one,zero_add]
    simp [liftX]
  · simp only [step,affineMat,Fin.snoc_castSucc,aug_ev]
    simp [liftX,emb,step]
theorem aug_walk (A : Steps n m) (b : Fin m → Row n) (x : X n) (w : List (Fin m)) :
    Paths.walk (step ∘ affA A b) (liftX x) w = liftX (Paths.walk (motion A b) x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change Paths.walk _ (step (affineMat (A a) (b a)) (liftX x)) w = _
    rw [aug_step]; exact ih _
theorem aff_guards (g : List (Row n × ℚ)) (x : X n) :
    Safe (affG g) (liftX x) ↔ guards g x := by
  simp only [Safe,affG,List.forall_mem_map,aug_ev,guards]
theorem aff_good (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ)) (x : X n) :
    Good (affA A b) (affG g) (liftX x) ↔ Paths.Always (motion A b) (guards g) x := by
  simp only [Good,Paths.Always,aug_walk,aff_guards]
theorem aff_through (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ)) (x : X n) (d : ℕ) :
    Paths.Through (step ∘ affA A b) (Safe (affG g)) d (liftX x) ↔
    Paths.Through (motion A b) (guards g) d x := by
  simp only [Paths.Through,aug_walk,aff_guards]
theorem slice_lift (y : X (n+1)) (hy : admissible true y) : ∃ x, y = liftX (n:=n) x := by
  refine ⟨fun i => y i.castSucc,?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [liftX] using hy rfl (Fin.last n) rfl
  · simp [liftX]
end

section
inductive Problem where
  | linear {n m : ℕ} (A : Steps n m) (g : List (Row n)) (init : Option (Row n))
  | affine {n m : ℕ} (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ))
      (init : Option (Row n))
  | offset {n m : ℕ} (A : Steps n m) (g : Row n) (b : ℚ) (init : Option (Row n))
  | quad {n m : ℕ} (A : Steps n m) (Q : Mat n) (init : Option (Row n))
  | ode (f : Flow) (V : Poly)

def readInitial (n : ℕ) (z : J) : Option (Option (Row n)) := do
  if let some v := field z "initial" then return some (← vec n v)
  else return none

def readProblem (z : J) : Option Problem := do
  let infoKeys := ["name","description"]
  if has z "vector_field" then
    guard (keys z (infoKeys ++ ["vector_field","lyapunov"]))
    let [a,b,c] ← items (← field z "vector_field") | none
    return .ode (← readPoly a, ← readPoly b, ← readPoly c) (← readPoly (← field z "lyapunov"))
  let t ← items (← field z "steps")
  let m := t.length
  guard (0 < m && m ≤ 512)
  let base := infoKeys ++ ["steps","initial"]
  if has z "quadratic_output" then
    guard (keys z (base ++ ["quadratic_output"]))
    let u ← field z "quadratic_output"
    let n := (← items u).length
    guard (0 < n && n ≤ 32)
    let Q ← mat n u
    guard (∃ i j, Q i j ≠ -Q j i)
    return .quad (← fixed m (mat n) t) Q (← readInitial n z)
  let outs ← if let some v := field z "outputs" then items v
    else do pure [← field z "output"]
  let a :: _ := outs | none
  let n := (← items a).length
  guard (0 < n && n ≤ 32 && outs.length ≤ 512)
  let A ← fixed m (mat n) t
  let init ← readInitial n z
  let g ← outs.mapM (vec n)
  if let some y := field z "output" then
    guard (g.head? = some (← vec n y))
  let fields := base ++ ["output","outputs"]
  if has z "output_offset" then
    guard (keys z (fields ++ ["output_offset"]))
    let [u] := g | none
    return .offset A u (← num (← field z "output_offset")) init
  guard (keys z (fields ++ ["affine_biases","output_offsets"]))
  if has z "affine_biases" || has z "output_offsets" then
    let b ← if let some y := field z "affine_biases" then do fixed m (vec n) (← items y)
      else pure (fun _ : Fin m => (0:Row n))
    let d ← if let some y := field z "output_offsets" then ratVec g.length y
      else pure (List.replicate g.length 0)
    return .affine A b (g.zip d) init
  return .linear A g init

def decode (s : String) := parseDoc s >>= readProblem
end

section
inductive Answer where
  | yes | no
  | rows (f : List (List ℚ)) (depth : Option ℕ) (sharp : Bool)
  | curved | ellipsoid | cone | lie | pd (e : ℚ)
  deriving Repr

variable {n m : ℕ}
def printed (r : List (Row n)) : List (List ℚ) := r.map List.ofFn

def LinearConclusion (A : Steps n m) (g : List (Row n)) (sl : Bool)
    (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Good A g (emb x)
  | .no => ∃ x, y = some x ∧ ¬Good A g (emb x)
  | .rows r d s => y = none ∧ ∃ c : Criterion A g sl,
      r = printed c.rows ∧ d = c.depth ∧ s = c.sharp
  | _ => False
abbrev Checked (P : Answer → Prop) := {v : Answer // P v}

def finish (A : Steps n m) (g : List (Row n)) (sl : Bool)
    (y : Option (Row n)) (c : Criterion A g sl) :
    Checked (LinearConclusion A g sl y) :=
  match y with
  | none => ⟨.rows (printed c.rows) c.depth c.sharp,rfl,c,rfl,rfl,rfl⟩
  | some x =>
    if h : fitsAll c.rows x = true then
      ⟨.yes,x,rfl,(c.exactTest _).mpr ((fitsAll_ok _ _).mp h)⟩
    else ⟨.no,x,rfl,fun h' => h ((fitsAll_ok _ _).mpr ((c.exactTest _).mp h'))⟩

def basic (A : Steps n m) (g : List (Row n)) (sl : Bool) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (LinearConclusion A g sl y)) := do
  if k == "closed" || k == "closed_with_rays" then
    return finish A g sl y (← closeCase A g sl (k == "closed_with_rays") c)
  let r ← counter A g k c
  let x ← y
  guard (dot r.val x = (← num (← field c "value")))
  if h : y = some x ∧ dot r.val x < 0 then return ⟨.no,x,h.1,refutes r h.2⟩
  else none

def AffResult (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ))
    (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Paths.Always (motion A b) (guards g) (emb x)
  | .no => ∃ x, y = some x ∧ ¬Paths.Always (motion A b) (guards g) (emb x)
  | .rows r d s => y = none ∧ ∃ l : List (Row (n+1)), r = printed l ∧
      (∀ x, Paths.Always (motion A b) (guards g) x ↔ Safe l (liftX x)) ∧
      (∀ i ∈ d, ∀ x, Paths.Always (motion A b) (guards g) x ↔
        Paths.Through (motion A b) (guards g) i x) ∧
      (s = true → ∃ i, d = some i ∧ 0 < i ∧ ∃ x,
        Paths.Through (motion A b) (guards g) (i-1) x ∧ ¬ Paths.Always (motion A b) (guards g) x)
  | _ => False

theorem toAffine (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ))
    (y : Option (Row n)) (v : Answer)
    (h : LinearConclusion (affA A b) (affG g) true (y.map (fun x => aug x 1)) v) :
    AffResult A b g y v := by
  cases v with
  | yes =>
    obtain ⟨z,hz,hg⟩ := h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [aug_emb,aff_good] at hg
    exact ⟨x,hx,hg⟩
  | no =>
    obtain ⟨z,hz,hg⟩ := h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [aug_emb,aff_good] at hg
    exact ⟨x,hx,hg⟩
  | rows r d s =>
    obtain ⟨hy,c,rfl,rfl,rfl⟩ := h
    refine ⟨by simpa using hy,c.rows,rfl,fun x => ?_,fun i hi x => ?_,?_⟩
    · rw [← aff_good];exact c.exactTest _
    · rw [← aff_good,← aff_through];exact c.depth_iff hi _
    · intro hs
      obtain ⟨k,hk,hp,z,hz,ht,hg⟩ := c.minimal hs
      obtain ⟨x,rfl⟩ := slice_lift z hz
      rw [aff_through] at ht
      rw [aff_good] at hg
      exact ⟨k,hk,hp,x,ht,hg⟩
  | _ => contradiction
end

section
variable {n m : ℕ}
def OffsetResult (A : Steps n m) (g : Row n) (b : ℚ) (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Offset g b) (emb x)
  | .ellipsoid => y = none ∧ Nonempty (Ellip A g b)
  | _ => False

def QuadResult (A : Steps n m) (Q : Mat n) (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Quad Q) (emb x)
  | .cone => y = none ∧ ∀ x, Paths.Always (step ∘ A) (Quad Q) x ↔ Quad Q x
  | _ => False
def OdeResult (f : Flow) (V : Poly) : Answer → Prop
  | .lie => Decays f V
  | .pd e => Decays f V ∧ Positive V e
  | _ => False

def FullLinear (A : Steps n m) (g : List (Row n)) (y : Option (Row n)) (v : Answer) : Prop :=
  LinearConclusion A g false y v ∨ (v = .curved ∧ ∃ a, g = [a] ∧ ∃ b : Hybrid A a,
    Needed A [a] b.r ∧ ∀ x, b.cone x → Good A [a] x) ∨
    (v = .ellipsoid ∧ y = none ∧ ∃ a, g = [a] ∧ Nonempty (Ellip A a 0))

def Meaning : Problem → Answer → Prop
  | .linear A g y => FullLinear A g y
  | .affine A b g y => AffResult A b g y
  | .offset A g b y => OffsetResult A g b y
  | .quad A Q y => QuadResult A Q y
  | .ode f V => OdeResult f V

def checkQuad (A : Steps n m) (Q : Mat n) (y : Option (Row n)) (c : J) :
    Option (Checked (QuadResult A Q y)) := do
  let h ← quadratic A Q c
  match hyx : y with
  | none => return ⟨.cone,hyx,fun x => ⟨fun hx => hx [],h.property x⟩⟩
  | some x =>
    if hy : 0 ≤ qe Q x then
      return ⟨.yes,x,hyx,h.property _ (by unfold Quad;rw [form_rat];exact_mod_cast hy)⟩
    else none

def checkOffset (A : Steps n m) (g : Row n) (b : ℚ) (y : Option (Row n)) (c : J) :
    Option (Checked (OffsetResult A g b y)) := do
  let h ← ellipsoid A g b c
  match hyx : y with
  | none => return ⟨.ellipsoid,hyx,⟨h⟩⟩
  | some x =>
    if hy : qe h.P x ≤ h.r then
      return ⟨.yes,x,hyx,h.ok _ (by unfold Inside;rw [form_rat];exact_mod_cast hy)⟩
    else none

def checkODE (f : Flow) (V : Poly) (c : J) : Option (Checked (OdeResult f V)) := do
  let h ← decayProof f V c
  if has c "v_pos_def_eps" then
    let e ← pdProof V c
    return ⟨.pd e.val,h.property,e.property⟩
  else return ⟨.lie,h.property⟩

theorem noOffset {A : Steps n m} {a : Row n} {y : Option (Row n)}
    {v : Answer} (h : OffsetResult A a 0 y v) : FullLinear A [a] y v := by
  cases v with
  | yes =>
    obtain ⟨x,hx,hg⟩ := h
    left
    refine ⟨x,hx,?_⟩
    intro w r hr
    rw [List.mem_singleton.mp hr]
    simpa only [Offset,Rat.cast_zero,add_zero] using hg w
  | ellipsoid =>
    obtain ⟨hy,hh⟩ := h
    exact Or.inr (Or.inr ⟨rfl,hy,a,rfl,hh⟩)
  | _ => contradiction
end

section
variable {n m : ℕ}
def checkOne (A : Steps n m) (a : Row n) (y : Option (Row n)) (k : String) (c : J) :
    Option (Checked (FullLinear A [a] y)) := do
  if k == "sos_ellipsoid" then
    let b ← checkOffset A a 0 y c
    return ⟨b.val,noOffset b.property⟩
  if k == "limit_closed" then
    let z := finish A [a] false y (← limitCase A a c)
    return ⟨z.val,Or.inl z.property⟩
  if k == "limit_witness" then
    let r ← limitCounter A a c
    let x ← y
    if h : y = some x ∧ dot r.val x < 0 then
      return ⟨.no,Or.inl ⟨x,h.1,refutes r h.2⟩⟩
    else none
  let b ← hybrid A a c
  let ref := k == "hybrid_complex_refutation"
  guard (certKeys c ["lambda_","quad_s","quad_p","r_vec","e0","e1","scale_c",
    if ref then "r_value" else "entry_step"])
  if k == "hybrid_complex_cone" then
    return ⟨.curved,Or.inr (Or.inl ⟨rfl,a,rfl,b,b.required,b.suffices_at⟩)⟩
  let x ← y
  if ref then
    guard (dot b.r x = (← num (← field c "r_value")))
    if h : y = some x ∧ dot b.r x < 0 then
      return ⟨.no,Or.inl ⟨x,h.1,refutes (A:=A) (g:=[a]) ⟨b.r,b.required⟩ h.2⟩⟩
    else none
  else
    guard (k == "hybrid_complex_proved")
    let i ← nat ((field c "entry_step").getD (.int 0))
    guard (i ≤ 10000)
    if h : y = some x ∧ (∀ j, j = b.j) ∧ b.run i x = true then
      return ⟨.yes,Or.inl ⟨x,h.1,b.run_ok h.2.1 _ _ h.2.2⟩⟩
    else none

def exactChoice (A : Steps n m) (g : List (Row n)) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (FullLinear A g y)) :=
  match g with
  | [a] => checkOne A a y k c
  | _ => none

def checkLinear (A : Steps n m) (g : List (Row n)) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (FullLinear A g y)) := do
  if ["closed","closed_with_rays","witness","ray_refutation","poly_jordan_refutation"].contains k then
    let z ← basic A g false y k c
    return ⟨z.val,Or.inl z.property⟩
  exactChoice A g y k c


def route (p : Problem) (k : String) (c : J) : Option (Checked (Meaning p)) :=
  match p with
  | .linear A g y => checkLinear A g y k c
  | .affine A b g y => do
    let z ← basic (affA A b) (affG g) true (y.map (fun x => aug x 1)) k c
    return ⟨z.val,toAffine A b g y z.val z.property⟩
  | .offset A g b y => do
    guard (k == "sos_ellipsoid")
    checkOffset A g b y c
  | .quad A Q y => do
    guard (k == "sos_quadratic_cone")
    checkQuad A Q y c
  | .ode f V => do
    guard (k == "ode_sos_lyapunov_3d")
    checkODE f V c

def replay (p : Problem) (c : J) : Option (Checked (Meaning p)) := do
  route p (← string (← field c "kind")) c

def accepts (doc : String) (v : Answer) := ∃ p, decode doc = some p ∧ Meaning p v
def checked (doc cert : String) : Option (Checked (accepts doc)) := do
  if h : (decode doc).isSome then
    let p := (decode doc).get h
    let a ← replay p (← parseDoc cert)
    return ⟨a.val,p, (Option.some_get h).symm,a.property⟩
  else none

def decideText (doc cert : String) : Option Answer :=
  (checked doc cert).map Subtype.val

theorem input_to_decision (doc cert : String) (v : Answer)
    (h : decideText doc cert = some v) : ∃ p, decode doc = some p ∧ Meaning p v := by
  obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact u.property
end

section
def UTF (b : ByteArray) : Option String :=
  if b.size ≤ 2000000 then String.fromUTF8? b else none

def decideBytes (p c : ByteArray) : Option Answer := do
  decideText (← UTF p) (← UTF c)

def status : Answer → String
  | .yes => "PROVED"
  | .no => "REFUTED"
  | .rows .. => "EXACT_CRITERION"
  | .curved => "SUFFICIENT_HYBRID_CONE"
  | .ellipsoid => "SUFFICIENT_ELLIPSOID"
  | .cone => "INVARIANT_QUADRATIC_CONE"
  | .lie => "PROVED_ODE_LIE_NONPOS"
  | .pd _ => "PROVED_ODE_LYAPUNOV_PD"

def output (p c : ByteArray) : String :=
  ((decideBytes p c).map status).getD "UNKNOWN"

theorem bytes_sound {p c : ByteArray} {v : Answer} (h : decideBytes p c = some v) :
    ∃ s t a, UTF p = some s ∧ UTF c = some t ∧ decode s = some a ∧ Meaning a v := by
  unfold decideBytes at h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,ha,hm⟩ := input_to_decision s t v h
  exact ⟨s,t,a,hs,ht,ha,hm⟩

theorem file_to_stdout (p c : ByteArray) :
    (output p c = "UNKNOWN" ∧ decideBytes p c = none) ∨
    ∃ s t a v, UTF p = some s ∧ UTF c = some t ∧ decode s = some a ∧
      decideBytes p c = some v ∧ output p c = status v ∧ Meaning a v := by
  cases h : decideBytes p c with
  | none => exact .inl ⟨by simp [output,h], rfl⟩
  | some v =>
    obtain ⟨s,t,a,hs,ht,ha,hm⟩ := bytes_sound h
    exact .inr ⟨s,t,a,v,hs,ht,ha,rfl,by simp [output,h],hm⟩

def AllSafe : Problem → Prop
  | .linear A g y => ∃ x, y = some x ∧ Good A g (emb x)
  | .affine A b g y => ∃ x, y = some x ∧ Paths.Always (motion A b) (guards g) (emb x)
  | .offset A g b y => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Offset g b) (emb x)
  | .quad A Q y => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Quad Q) (emb x)
  | .ode .. => False

def Failure : Problem → Prop
  | .linear A g y => ∃ x, y = some x ∧ ∃ w a, a ∈ g ∧ ev a (Paths.walk (step ∘ A) (emb x) w) < 0
  | .affine A b g y => ∃ x, y = some x ∧ ∃ w a, a ∈ g ∧
      ev a.1 (Paths.walk (motion A b) (emb x) w) + a.2 < 0
  | _ => False

theorem yes_sound (a : Problem) (h : Meaning a .yes) : AllSafe a := by
  cases a with
  | linear =>
    rcases h with h|h|h
    · exact h
    · cases h.1
    · cases h.1
  | _ => exact h

theorem no_sound (a : Problem) (h : Meaning a .no) : Failure a := by
  cases a with
  | linear =>
    rcases h with h|h|h
    · simpa only [LinearConclusion,Good,Paths.Always,Safe,not_forall,not_le,
        not_imp,exists_prop,Failure] using h
    · cases h.1
    · cases h.1
  | affine =>
    simpa only [Meaning,AffResult,Paths.Always,guards,not_forall,not_le,
      not_imp,exists_prop,Failure] using h
  | _ => exact h

theorem printed_positive (p c : ByteArray) (h : output p c = "PROVED") :
    ∃ s a, UTF p = some s ∧ decode s = some a ∧ AllSafe a := by
  rcases file_to_stdout p c with ⟨hu,_⟩|⟨s,_,a,v,hs,_,ha,_,hv,hm⟩
  · rw [hu] at h;contradiction
  have hey : v = .yes := by
    have hh := h.symm.trans hv
    cases v <;> simp only [status] at hh <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hh)
  subst v
  exact ⟨s,a,hs,ha,yes_sound _ hm⟩
theorem printed_negative (p c : ByteArray) (h : output p c = "REFUTED") :
    ∃ s a, UTF p = some s ∧ decode s = some a ∧ Failure a := by
  rcases file_to_stdout p c with ⟨hu,_⟩|⟨s,_,a,v,hs,_,ha,_,hv,hm⟩
  · rw [hu] at h;contradiction
  have hey : v = .no := by
    have hh := h.symm.trans hv
    cases v <;> simp only [status] at hh <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hh)
  subst v
  exact ⟨s,a,hs,ha,no_sound _ hm⟩
end

section
theorem ode_lie_output (p c : ByteArray)
    (h : output p c = "PROVED_ODE_LIE_NONPOS" ∨ output p c = "PROVED_ODE_LYAPUNOV_PD") :
    ∃ s f V, UTF p = some s ∧ decode s = some (.ode f V) ∧
      (∃ x y, pe V x ≠ pe V y) ∧
      ∀ x t, AtFlow f x t → deriv (fun u => pe V (x u)) t ≤ 0 := by
  rcases file_to_stdout p c with ⟨hu,_⟩|⟨s,_,a,v,hs,_,ha,_,hv,hm⟩
  · rw [hu] at h;rcases h with h|h <;> contradiction
  rw [hv] at h
  have hv' : v = .lie ∨ ∃ e, v = .pd e := by
    cases v <;> simp only [status] at h <;> first | exact .inl rfl | exact .inr ⟨_,rfl⟩ | exact False.elim ((by decide : ¬ _) h)
  have hz : ∃ f V, a = .ode f V ∧ Decays f V := by
    rcases hv' with rfl|⟨e,rfl⟩ <;> cases a <;>
      simp [Meaning,FullLinear,LinearConclusion,AffResult,QuadResult,OffsetResult,OdeResult] at hm ⊢
    · exact hm
    · exact hm.1
  obtain ⟨f,V,rfl,hv0,hv1⟩ := hz
  refine ⟨s,f,V,hs,ha,hv0,fun x t ht => ?_⟩
  exact (hv1 x t ht).1.deriv.le.trans (hv1 x t ht).2

theorem ode_pd_output (p c : ByteArray) (h : output p c = "PROVED_ODE_LYAPUNOV_PD") :
    ∃ s f V e, UTF p = some s ∧ decode s = some (.ode f V) ∧
      Decays f V ∧ Positive V e ∧ ∀ x, x ≠ (0,0,0) → 0 < pe V x := by
  rcases file_to_stdout p c with ⟨hu,_⟩|⟨s,_,a,v,hs,_,ha,_,hv,hm⟩
  · rw [hu] at h; contradiction
  have hv' : ∃ e, v = .pd e := by
    have h' := h.symm.trans hv
    cases v <;> simp only [status] at h' <;> first | exact ⟨_,rfl⟩ | exact False.elim ((by decide : ¬ _) h')
  obtain ⟨e,rfl⟩ := hv'
  cases a <;> simp [Meaning,FullLinear,LinearConclusion,AffResult,QuadResult,OffsetResult,OdeResult] at hm
  exact ⟨s,_,_,e,hs,ha,hm.1,hm.2,strictly_positive hm.2⟩
end
end UV


#print axioms UV.input_to_decision
#print axioms UV.bytes_sound
#print axioms UV.file_to_stdout
#print axioms UV.printed_positive
#print axioms UV.printed_negative
#print axioms UV.ode_lie_output
#print axioms UV.ode_pd_output
#print axioms UV.Criterion.depth_iff
#print axioms UV.Criterion.minimal_depth
#print axioms UV.limit_necessary
#print axioms UV.Hybrid.required
#print axioms UV.Hybrid.suffices_at
#print axioms UV.output_safe
#print axioms UV.ellipsoid
#print axioms UV.quadratic
#print axioms UV.chain_rule
#print axioms UV.strictly_positive
#print axioms UV.toAffine
#print axioms UV.replay
#print axioms UV.output
