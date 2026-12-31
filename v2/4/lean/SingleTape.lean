module

public import TapeNP

@[expose] public section


/- Ordinary single-tape polynomial-time reductions for the AHS question.
   Both input and output are binary strings. The deterministic machine has
   a finite alphabet, one head and no operations other than read, write
   and move by one position or stay. See PolynomialTime, StandardStrong,
   hard_each and journal_hardness. -/
set_option Elab.async false

noncomputable section
namespace AuditQ20.Bit
open AuditQ20.Machine AuditQ20.Ports
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### Stack operations and self-delimiting trees -/

section
/-- Fixed tape alphabet, with a distinct blank represented by none. -/
inductive A where
  | z | pos | neg | fork | more | bit (b : Bool)
  deriving DecidableEq, Fintype

abbrev B (α : Type) := α × α × α × α × α
abbrev S := List A
abbrev Bank := B S
abbrev View := B (Option A)

inductive D where
  | stay | pop | push (a : A)
  deriving Fintype

abbrev Ops := B D
def tops (m : Bank) : View :=
  (m.1.head?,m.2.1.head?,m.2.2.1.head?,m.2.2.2.1.head?,m.2.2.2.2.head?)

def doOne : D → S → S
  | .stay, x => x
  | .pop, x => x.tail
  | .push a, x => a :: x

def doAll (u : Ops) (m : Bank) : Bank :=
  (doOne u.1 m.1,doOne u.2.1 m.2.1,doOne u.2.2.1 m.2.2.1,
   doOne u.2.2.2.1 m.2.2.2.1,doOne u.2.2.2.2 m.2.2.2.2)

inductive P where
  | act (f : View → Ops)
  | seq (p q : P)
  | branch (b : View → Bool) (p q : P)
  | loop (b : View → Bool) (p : P)

inductive E : P → Bank → Bank → ℕ → Prop where
  | act (f : View → Ops) (x : Bank) : E (.act f) x (doAll (f (tops x)) x) 1
  | seq {p q x y z n m} : E p x y n → E q y z m → E (.seq p q) x z (n+m+1)
  | yes {b p q x y n} : b (tops x) = true → E p x y n → E (.branch b p q) x y (n+1)
  | no {b p q x y n} : b (tops x) = false → E q x y n → E (.branch b p q) x y (n+1)
  | stop {b p x} : b (tops x) = false → E (.loop b p) x x 1
  | more {b p x y z n m} : b (tops x) = true → E p x y n → E (.loop b p) y z m →
      E (.loop b p) x z (n+m+1)
  | pad {p x y n m} : E p x y n → n ≤ m → E p x y m

def act (u : Ops) := P.act (fun _ => u)
theorem one (u : Ops) (x : Bank) : E (act u) x (doAll u x) 1 := E.act _ _
end

section
def Flow (b : View → Bool) (p : P) (x y : Bank) (n : ℕ) :=
  ∀ (z : Bank) (m : ℕ), E (.loop b p) y z m → E (.loop b p) x z (n+m)

variable {b : View → Bool} {p : P} {x y z : Bank} {n m : ℕ}

theorem Flow.pad (h : Flow b p x y n) (l : n ≤ m) : Flow b p x y m :=
  fun _ _ g => (h _ _ g).pad (Nat.add_le_add_right l _)

theorem Flow.single (g : b (tops x) = true) (h : E p x y n) :
    Flow b p x y (n+1) :=
  fun _ _ e => (E.more g h e).pad (by omega)

theorem Flow.cat (h : Flow b p x y n) (g : Flow b p y z m) : Flow b p x z (n+m) :=
  fun _ _ e => (h _ _ (g _ _ e)).pad (by omega)

theorem Flow.finish (h : Flow b p x y n) (g : b (tops y) = false) : E (.loop b p) x y (n+1) :=
  h _ _ (.stop g)
end

section
def sign (a : ℤ) := if a < 0 then A.neg else A.pos
def enc : W → S
  | .num a => List.replicate a.natAbs (sign a) ++ [.z]
  | .pair l r => .fork :: (enc l ++ enc r)

@[simp] theorem enc_length (w : W) : (enc w).length = w.sz := by
  induction w <;> simp [enc,W.sz, *]

@[simp] theorem enc_nat (n : ℕ) : enc (.nat n) = List.replicate n .pos ++ [.z] := by
  simp [enc,W.nat,sign]

theorem enc_ineg (n : ℕ) : enc (.num (-(n:ℤ))) = List.replicate n .neg ++ [.z] := by
  rw [enc,Int.natAbs_neg,Int.natAbs_natCast]
  by_cases hn : n = 0
  · subst n; rfl
  · rw [sign,ite_eq_left (by omega)]

def addAux (b : Bool) (s x : S) := if b then s.reverse ++ x else x

theorem aux_cons (b : Bool) (a : A) (s x : S) :
    addAux b (a::s) x = addAux b s (addAux b [a] x) := by
  cases b <;> simp [addAux]
theorem aux_app (b : Bool) (s t x : S) :
    addAux b (s++t) x = addAux b t (addAux b s x) := by
  cases b <;> simp [addAux]

def loadGuard (v : View) := v.2.2.2.1.isSome
def mark (a : A) : D :=
  match a with
  | .z => .pop
  | .fork => .push .z
  | _ => .stay
def loadStep (f g : Bool) : P :=
  .act (fun v =>
    let a := v.1.getD .z
    (.pop, if f then .push a else .stay, if g then .push a else .stay,mark a,.stay))

theorem load_one (f g : Bool) (a : A) (d x y n k : S) :
    Flow loadGuard (loadStep f g) (a::d,x,y,.z::n,k)
      (d,addAux f [a] x,addAux g [a] y,doOne (mark a) (.z::n),k) 2 := by
  apply Flow.single rfl
  cases f <;> cases g <;> exact E.act _ _

theorem load_number (f g : Bool) (a : A) (ha : mark a = .stay) (j : ℕ) (d x y n k : S) :
    let s := List.replicate j a ++ [A.z]
    Flow loadGuard (loadStep f g) (s++d,x,y,.z::n,k)
      (d,addAux f s x,addAux g s y,n,k) (2*(j+1)) := by
  dsimp only
  induction j generalizing x y with
  | zero => exact load_one f g .z d x y n k 
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append,aux_cons f,aux_cons g]
    have first : Flow _ _ _ _ 2 := load_one f g a ((List.replicate j a ++ [.z])++d) x y n k
    rw [ha] at first
    exact (first.cat (ih (addAux f [a] x) (addAux g [a] y))).pad (by omega)

theorem load_tree (f g : Bool) (w : W) (d x y n k : S) :
    Flow loadGuard (loadStep f g) (enc w++d,x,y,.z::n,k)
      (d,addAux f (enc w) x,addAux g (enc w) y,n,k) (2*w.sz) := by
  induction w generalizing d x y n with
  | num a =>
    apply load_number
    unfold sign
    split <;> rfl
  | pair a b l r =>
    rw [enc,List.cons_append,List.append_assoc,aux_cons f,aux_cons g,aux_app f,aux_app g]
    exact ((load_one f g .fork _ x y n k).cat
      ((l (enc b++d) _ _ (.z::n)).cat (r d _ _ n))).pad (by simp only [W.sz];omega)

def grab (f g : Bool) :=
  P.seq (act (.stay,.stay,.stay,.push .z,.stay)) (.loop loadGuard (loadStep f g))

theorem grab_ok (f g : Bool) (w : W) (d x y k : S) :
    E (grab f g) (enc w++d,x,y,[],k) (d,addAux f (enc w) x,addAux g (enc w) y,[],k)
      (2*w.sz+3) := by
  exact ((one (.stay,.stay,.stay,.push .z,.stay) (enc w++d,x,y,[],k)).seq
    ((load_tree f g w d x y [] k).finish rfl)).pad (by omega)
end

section
def pourX := P.loop (fun v => v.2.1.isSome)
  (.act fun v => (.push (v.2.1.getD .z),.pop,.stay,.stay,.stay))
def pourY := P.loop (fun v => v.2.2.1.isSome)
  (.act fun v => (.push (v.2.2.1.getD .z),.stay,.pop,.stay,.stay))

theorem pourX_ok (x d y k : S) :
    E pourX (d,x,y,[],k) (x.reverse++d,[],y,[],k) (2*x.length+1) := by
  induction x generalizing d with
  | nil => exact .stop rfl
  | cons a l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply E.pad (n:=1+(2*l.length+1)+1) _ (by omega)
    exact .more rfl (.act _ _) (ih (a::d))

theorem pourY_ok (y d k : S) :
    E pourY (d,[],y,[],k) (y.reverse++d,[],[],[],k) (2*y.length+1) := by
  induction y generalizing d with
  | nil => exact .stop rfl
  | cons a l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply E.pad (n:=1+(2*l.length+1)+1) _ (by omega)
    exact .more rfl (.act _ _) (ih (a::d))

def mem (d k : S) : Bank := (d,[],[],[],k)
def put (w : W) (d : S) := enc w ++ d
def del := grab false false
def dup := (grab true true).seq (pourX.seq pourY)
def swap := (grab true false).seq ((grab false true).seq (pourX.seq pourY))
def pushD (a : A) := act (.push a,.stay,.stay,.stay,.stay)
def popD := act (.pop,.stay,.stay,.stay,.stay)

theorem del_ok (w : W) (d k : S) :
    E del (mem (put w d) k) (mem d k) (2*w.sz+3) := grab_ok false false w d [] [] k

theorem dup_ok (w : W) (d k : S) :
    E dup (mem (put w d) k) (mem (put w (put w d)) k) (6*w.sz+7) := by
  have f := grab_ok true true w d [] [] k
  have l := pourX_ok (enc w).reverse d (enc w).reverse k
  have r := pourY_ok (enc w).reverse (enc w++d) k
  simp only [addAux,ite_true,List.append_nil,List.reverse_reverse,List.length_reverse,enc_length] at f l r
  exact (f.seq (l.seq r)).pad (by omega)

theorem swap_ok (w v : W) (d k : S) :
    E swap (mem (put w (put v d)) k) (mem (put v (put w d)) k) (4*w.sz+4*v.sz+11) := by
  have f := grab_ok true false w (put v d) [] [] k
  have g := grab_ok false true v d (enc w).reverse [] k
  have l := pourX_ok (enc w).reverse d (enc v).reverse k
  have r := pourY_ok (enc v).reverse (enc w++d) k
  simp only [addAux,ite_true,List.append_nil,List.reverse_reverse,List.length_reverse,
    enc_length] at f g l r
  exact (f.seq (g.seq (l.seq r))).pad (by omega)

theorem push_ok (a : A) (d k : S) : E (pushD a) (mem d k) (mem (a::d) k) 1 :=
  E.act _ _
theorem pop_ok (a : A) (d k : S) : E popD (mem (a::d) k) (mem d k) 1 :=
  E.act _ _

theorem pair_put (a b : W) (d : S) :
    put (.pair a b) d = .fork :: put a (put b d) := by simp [put,enc,List.append_assoc]

theorem join_ok (a b : W) (d k : S) : E (pushD .fork)
    (mem (put a (put b d)) k) (mem (put (.pair a b) d) k) 1 := by
  rw [pair_put];exact push_ok .. 
theorem peel_ok (a b : W) (d k : S) : E popD
    (mem (put (.pair a b) d) k) (mem (put a (put b d)) k) 1 := by
  rw [pair_put];exact pop_ok ..
end

section
def skip := act (.stay,.stay,.stay,.stay,.stay)
def write : S → P
  | [] => skip
  | a::s => (write s).seq (pushD a)

theorem write_ok (s d k : S) :
    E (write s) (mem d k) (mem (s++d) k) (2*s.length+1) := by
  induction s with
  | nil => exact E.act _ _
  | cons a s ih =>
    exact (ih.seq (push_ok a _ k)).pad (by rw [List.length_cons];omega)

def topIs (a : A) (v : View) := decide (v.1 = some a)
def unpairL := P.branch (topIs .fork) (popD.seq (swap.seq del)) (del.seq (pushD .z))
def unpairR := P.branch (topIs .fork) (popD.seq del) (del.seq (pushD .z))

theorem num_put (a : ℤ) (d : S) : put (.num a) d = List.replicate a.natAbs (sign a) ++ .z::d :=
  by simp [put,enc]
theorem nat_put (a : ℕ) (d : S) : put (.nat a) d = List.replicate a .pos ++ .z::d :=
  by simp [put]
theorem num_view (a : ℤ) (d k : S) : topIs .fork (tops (mem (put (.num a) d) k)) = false := by
  rw [num_put]; cases a.natAbs <;> unfold sign <;> split <;> rfl

def Rule (p : P) (x y : W) (t : ℕ) := ∀ d k, E p (mem (put x d) k) (mem (put y d) k) t

theorem unpair_left (x : W) : Rule unpairL x x.L (8*x.sz+20) := by
  intro d k
  cases x with
  | num a =>
    exact (E.no (num_view a d k) ((del_ok _ d k).seq (push_ok .z d k))).pad (by omega)
  | pair a b =>
    have hf : topIs .fork (tops (mem (put (.pair a b) d) k)) = true := by rw [pair_put];rfl
    exact (E.yes hf ((peel_ok a b d k).seq ((swap_ok a b d k).seq
      (del_ok b _ k)))).pad (by simp only [W.sz];omega)
theorem unpair_right (x : W) : Rule unpairR x x.R (8*x.sz+20) := by
  intro d k
  cases x with
  | num a =>
    exact (E.no (num_view a d k) ((del_ok _ d k).seq (push_ok .z d k))).pad (by omega)
  | pair a b =>
    have hf : topIs .fork (tops (mem (put (.pair a b) d) k)) = true := by rw [pair_put];rfl
    exact (E.yes hf ((peel_ok a b d k).seq (del_ok a _ k))).pad (by simp only [W.sz];omega)

def tandem (p q : P) :=
  dup.seq (p.seq (swap.seq (q.seq (swap.seq (pushD .fork)))))
theorem rule_pair {x y z : W} {p q s t} (h : Rule p x y s) (g : Rule q x z t) :
    Rule (tandem p q) x (.pair y z) (s+t+10*x.sz+8*y.sz+4*z.sz+35) := by
  intro d k
  exact ((dup_ok x d k).seq ((h _ k).seq ((swap_ok y x _ k).seq ((g _ k).seq
    ((swap_ok z y d k).seq (join_ok y z d k)))))).pad (by omega)

def choose (p q r : P) :=
  dup.seq (p.seq (.branch (topIs .pos) (del.seq q) (del.seq r)))

theorem choose_true {x y : W} {p q r s t} (h : Rule p x (.flag true) s) (g : Rule q x y t) :
    Rule (choose p q r) x y (s+t+6*x.sz+18) := by
  intro d k
  exact ((dup_ok x d k).seq ((h _ k).seq (E.yes rfl
    ((del_ok (.flag true) _ k).seq (g d k))))).pad (by simp [W.flag,W.sz];omega)

theorem choose_false {x y : W} {p q r s t} (h : Rule p x (.flag false) s) (g : Rule r x y t) :
    Rule (choose p q r) x y (s+t+6*x.sz+18) := by
  intro d k
  exact ((dup_ok x d k).seq ((h _ k).seq (E.no rfl
    ((del_ok (.flag false) _ k).seq (g d k))))).pad (by simp [W.flag,W.sz];omega)
end

/-! ### Polynomial implementation of the elementary instructions -/

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

abbrev Fits (n : I → ℕ) (x : I → W) := Poly n (fun i => (x i).sz)
def PF (n : I → ℕ) (x y : I → W) : Prop :=
  Fits n x ∧ Fits n y ∧ ∃ p : P, ∃ c : Cap, ∀ i, Rule p (x i) (y i) (c.atN (n i))

theorem pf {p : P} {t : I → ℕ} (hx : Fits n x) (hy : Fits n y) (ht : Poly n t)
    (h : ∀ i, Rule p (x i) (y i) (t i)) : PF n x y := by
  obtain ⟨c,g⟩ := ht
  exact ⟨hx,hy,p,c,fun i d k => (h i d k).pad (g i)⟩

theorem atCap (n : I → ℕ) (p : Cap) : Poly n (fun i => p.atN (n i)) := ⟨p,fun _ => le_rfl⟩
theorem PF.src (h : PF n x y) : Fits n x := h.1
theorem PF.dst (h : PF n x y) : Fits n y := h.2.1
theorem PF.num (h : PF n x (fun i => .nat (a i))) : Poly n a :=
  h.dst.le fun i => by simp [W.nat_size]
theorem PF.eq (h : PF n x y) (e : ∀ i, y i = z i) : PF n x z := by rwa [← funext e]
theorem PF.sub (h : PF n x y) (l : J → I) :
    PF (fun j => n (l j)) (fun j => x (l j)) (fun j => y (l j)) := by
  obtain ⟨hx,hy,p,c,g⟩ := h
  exact ⟨hx.subst l,hy.subst l,p,c,fun i => g (l i)⟩

theorem PF.input (h : Fits n x) : PF n x x :=
  pf (p:=skip) h h (Poly.con n 1) (fun _ _ _ => E.act _ _)

theorem PF.comp (h : PF n x y) (g : PF n y z) : PF n x z := by
  obtain ⟨hx,_,p,s,r⟩ := h
  obtain ⟨_,hz,q,t,l⟩ := g
  exact pf (p:=p.seq q) hx hz (((atCap n s).add (atCap n t)).add (Poly.con n 1))
    (fun i d k => (r i d k).seq (l i d k))

theorem PF.k (h : PF n x y) (w : W) : PF n x (fun _ => w) := by
  apply pf (p:=del.seq (write (enc w))) h.src (Poly.con n w.sz)
    (((Poly.con n 2).mul h.src).add (Poly.con n (2*w.sz+5)))
  intro i d k
  exact ((del_ok _ d k).seq (write_ok _ d k)).pad (by rw [enc_length];omega)

theorem PF.left (h : PF n x y) : PF n x (fun i => (y i).L) :=
  h.comp (pf h.dst (h.dst.le (fun i => (y i).ll))
    (((Poly.con n 8).mul h.dst).add (Poly.con n 20)) fun i => unpair_left (y i))
theorem PF.right (h : PF n x y) : PF n x (fun i => (y i).R) :=
  h.comp (pf h.dst (h.dst.le (fun i => (y i).rr))
    (((Poly.con n 8).mul h.dst).add (Poly.con n 20)) fun i => unpair_right (y i))

theorem PF.pair (h : PF n x y) (g : PF n x z) : PF n x (fun i => .pair (y i) (z i)) := by
  obtain ⟨hx,hy,p,s,r⟩ := h
  obtain ⟨_,hz,q,t,l⟩ := g
  exact pf hx (hy.pair hz)
    ((((((atCap n s).add (atCap n t)).add ((Poly.con n 10).mul hx)).add
      ((Poly.con n 8).mul hy)).add ((Poly.con n 4).mul hz)).add (Poly.con n 35))
    fun i => rule_pair (r i) (l i)

theorem PF.cond {b : I → Bool} (h : PF n x (fun i => .flag (b i)))
    (g : PF n x y) (r : PF n x z) : PF n x (fun i => if b i then y i else z i) := by
  obtain ⟨hx,_,p,s,hp⟩ := h
  obtain ⟨_,hy,q,t,hq⟩ := g
  obtain ⟨_,hz,f,u,hf⟩ := r
  refine pf (p:=choose p q f) hx ((hy.add hz).le ?_)
    (((((atCap n s).add (atCap n t)).add (atCap n u)).add
      ((Poly.con n 6).mul hx)).add (Poly.con n 18)) ?_
  · intro i;dsimp;split <;> omega
  intro i d k
  have l := hp i
  dsimp only at l
  cases he : b i <;> rw [he] at l
  · exact (choose_false (q:=q) l (hf i) d k).pad (by omega)
  · exact (choose_true (r:=f) l (hq i) d k).pad (by omega)
end

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

def tag (w : W) := (enc w).head?

theorem tag_put (w : W) (d k : S) : (tops (mem (put w d) k)).1 = tag w := by
  have hn : enc w ≠ [] := by
    intro he
    have h := enc_length w
    rw [he] at h
    have := w.pos
    simp at h;omega
  unfold tag
  change (enc w++d).head? = _
  cases hw : enc w with
  | nil => contradiction
  | cons => rfl

theorem tag_pair (w v : W) : tag (.pair w v) = some .fork := rfl
theorem tag_nat (j : ℕ) : tag (.nat j) = some (if j = 0 then .z else .pos) := by
  cases j <;> rfl
theorem tag_num (i : ℤ) :
    tag (.num i) = some (if i = 0 then .z else if i < 0 then .neg else .pos) := by
  by_cases h : i = 0
  · subst i;rfl
  · rw [tag,enc,ite_eq_right h]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show i.natAbs ≠ 0 by omega)
    rw [hn,List.replicate_succ]; rfl

theorem PF.casesTag (h : PF n x y) (test : Option A → Bool) {l r : I → W}
    (g : PF n y l) (f : PF n y r) :
    PF n x (fun i => if test (tag (y i)) then l i else r i) := by
  apply h.comp
  obtain ⟨hy,hl,p,a,hp⟩ := g
  obtain ⟨_,hr,q,b,hq⟩ := f
  refine pf (p:=.branch (fun v => test v.1) p q) hy ((hl.add hr).le ?_)
    (((atCap n a).add (atCap n b)).add (Poly.con n 1)) ?_
  · intro i;dsimp;split <;> omega
  intro i d k
  split
  next he =>
    refine (E.yes (b:=fun v => test v.1) ?_ (hp i d k)).pad (by omega)
    exact (congrArg test (tag_put _ d k)).trans he
  next he =>
    refine (E.no (b:=fun v => test v.1) ?_ (hq i d k)).pad (by omega)
    exact (congrArg test (tag_put _ d k)).trans (by simpa using he)

theorem PF.test (h : PF n x y) (b : Option A → Bool) :
    PF n x (fun i => W.flag (b (tag (y i)))) := by
  have l := PF.input h.dst
  exact (h.casesTag b (l.k (.flag true)) (l.k (.flag false))).eq fun i => by
    cases b (tag (y i)) <;> rfl

theorem PF.atom (h : PF n x y) : PF n x (fun i => W.flag (y i).atom) := by
  apply (h.test (fun a => decide (a ≠ some .fork))).eq
  intro i
  cases y i with
  | num j => rw [tag_num]; split_ifs <;> rfl
  | pair => rfl

theorem PF.integer (h : PF n x y) : PF n x (fun i => .num (y i).int) := by
  apply (h.atom.cond h (h.k (.num 0))).eq
  intro i;cases y i <;> rfl

theorem PF.negative (h : PF n x (fun i => .num (u i))) :
    PF n x (fun i => .flag (decide (u i < 0))) := by
  apply (h.test (fun a => decide (a = some .neg))).eq
  intro i
  rw [tag_num]
  split_ifs <;> simp_all
  rw [decide_eq_false (by omega : ¬ u i < 0)]

theorem PF.zero (h : PF n x (fun i => .num (u i))) :
    PF n x (fun i => .flag (decide (u i = 0))) := by
  apply (h.test (fun a => decide (a = some .z))).eq
  intro i
  rw [tag_num]
  split_ifs <;> simp_all
end

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

def inc := P.branch (topIs .neg) popD (pushD .pos)
def dec := P.branch (topIs .pos) popD (pushD .neg)

theorem inc_ok (i : ℤ) : Rule inc (.num i) (.num (i+1)) 2 := by
  intro d k
  rcases i with m|m
  · change E inc (mem (put (.nat m) d) k) (mem (put (.nat (m+1)) d) k) 2
    rw [nat_put,nat_put,List.replicate_succ,List.cons_append]
    apply E.no
    · cases m <;> rfl
    exact push_ok ..
  · rw [show Int.negSucc m = -((m+1:ℕ):ℤ) by omega, show -((m+1:ℕ):ℤ)+1 = -(m:ℤ) by omega]
    simp only [put,enc_ineg,List.replicate_succ,List.cons_append]
    exact .yes rfl (pop_ok ..)

theorem dec_ok (i : ℤ) : Rule dec (.num i) (.num (i-1)) 2 := by
  intro d k
  rcases le_or_gt i 0 with hn|hp
  · have e : i = - (i.natAbs:ℤ) := by omega
    rw [e,show -(i.natAbs:ℤ)-1 = -((i.natAbs+1:ℕ):ℤ) by omega]
    simp only [put,enc_ineg,List.replicate_succ,List.cons_append]
    apply E.no
    · cases i.natAbs <;> rfl
    exact push_ok ..
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show i.toNat ≠ 0 by omega)
    rw [show i = ((m+1:ℕ):ℤ) by omega,show ((m+1:ℕ):ℤ)-1 = (m:ℤ) by omega]
    change E dec (mem (put (.nat (m+1)) d) k) (mem (put (.nat m) d) k) 2
    rw [nat_put,nat_put,List.replicate_succ,List.cons_append]
    exact .yes rfl (pop_ok ..)

theorem PF.inc (h : PF n x (fun i => .num (u i))) :
    PF n x (fun i => .num (u i+1)) := by
  refine h.comp (pf h.dst ((h.dst.add (Poly.con n 1)).le ?_) (Poly.con n 2) fun i => inc_ok _)
  intro i;simp only [W.sz];omega

theorem PF.dec (h : PF n x (fun i => .num (u i))) :
    PF n x (fun i => .num (u i-1)) := by
  refine h.comp (pf h.dst ((h.dst.add (Poly.con n 1)).le ?_) (Poly.con n 2) fun i => dec_ok _)
  intro i;simp only [W.sz];omega

theorem PF.nextN (h : PF n x (fun i => .nat (a i))) :
    PF n x (fun i => .nat (a i+1)) :=
  (PF.inc (u:=fun i => (a i:ℤ)) h).eq fun i => by simp [W.nat]

theorem PF.predN (h : PF n x (fun i => .nat (a i))) :
    PF n x (fun i => .nat (a i-1)) :=
  ((PF.zero (u:=fun i => (a i:ℤ)) h).cond (h.k (.nat 0))
    (PF.dec (u:=fun i => (a i:ℤ)) h)).eq fun i => by
      unfold W.nat;split <;> congr 1 <;> simp_all; omega
end

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

def wheels (b : Option A → Bool) (p : P) :=
  popD.seq ((P.loop (fun t => b t.1) ((pushD .fork).seq (p.seq popD))).seq (pushD .fork))

theorem wheels_ok (b : Option A → Bool) (p : P) (u v : ℕ → W) (r t : ℕ)
    (on : ∀ j < r, b (tag (u j)) = true) (off : b (tag (u r)) = false)
    (step : ∀ j < r, Rule p (.pair (u j) (v j)) (.pair (u (j+1)) (v (j+1))) t) :
    Rule (wheels b p) (.pair (u 0) (v 0)) (.pair (u r) (v r)) (r*(t+5)+5) := by
  intro d k
  let g := fun t : View => b t.1
  let h := (pushD .fork).seq (p.seq popD)
  let raw (j : ℕ) := mem (put (u j) (put (v j) d)) k
  have loop (j : ℕ) (hj : j ≤ r) : Flow g h (raw 0) (raw j) (j*(t+5)) := by
    induction j with
    | zero =>
      intro z m e; simpa using e
    | succ j ih =>
      have f : g (tops (raw j)) = true :=
        (congrArg b (tag_put _ _ _)).trans (on j hj)
      have a := (join_ok (u j) (v j) d k).seq
        (((step j hj) d k).seq (peel_ok (u (j+1)) (v (j+1)) d k))
      exact ((ih (by omega)).cat (Flow.single f a)).pad (by rw [Nat.succ_mul];omega)
  have q : g (tops (raw r)) = false := (congrArg b (tag_put _ _ _)).trans off
  exact ((peel_ok (u 0) (v 0) d k).seq (((loop r le_rfl).finish q).seq
    (join_ok (u r) (v r) d k))).pad (by omega)

theorem PF.spin (b : Option A → Bool) (r : I → ℕ) (f g : I → ℕ → W)
    (hr : Poly n r) (base : PF n x (fun i => .pair (f i 0) (g i 0)))
    (last : Fits n (fun i => .pair (f i (r i)) (g i (r i))))
    (on : ∀ i j, j < r i → b (tag (f i j)) = true)
    (off : ∀ i, b (tag (f i (r i))) = false)
    (step : PF (fun z : BoundIdx r => n z.val.1)
      (fun z => .pair (f z.val.1 z.val.2) (g z.val.1 z.val.2))
      (fun z => .pair (f z.val.1 (z.val.2+1)) (g z.val.1 (z.val.2+1)))) :
    PF n x (fun i => .pair (f i (r i)) (g i (r i))) := by
  obtain ⟨_,_,p,c,h⟩ := step
  refine base.comp (pf (p:=wheels b p) base.dst last
    ((hr.mul ((atCap n c).add (Poly.con n 5))).add (Poly.con n 5)) ?_)
  exact fun i => wheels_ok b p (f i) (g i) _ _ (on i) (off i)
    (fun j hj => h ⟨(i,j),hj⟩)

theorem PF.iter (r : I → ℕ) (f : I → ℕ → W) (h : PF n x (fun i => .nat (r i)))
    (start : PF n x (fun i => f i 0)) (size : Poly (fun j : Stage r => n j.val.1)
      (fun j => (f j.val.1 j.val.2).sz))
    (step : ∀ {J : Type} (l : J → I) (j : J → ℕ) (y : J → W),
       (∀ i, j i < r (l i)) → PF (fun i => n (l i)) y (fun i => f (l i) (j i)) →
       PF (fun i => n (l i)) y (fun i => f (l i) (j i+1))) :
    PF n x (fun i => f i (r i)) := by
  let e := fun i j => W.nat (r i-j)
  have first : PF n x (fun i => .pair (e i 0) (f i 0)) := h.pair start
  have last : Fits n (fun i => .pair (e i (r i)) (f i (r i))) :=
    (h.num.nat.le (fun i => by simp [e,W.nat_size])).pair
      (size.subst fun i => ⟨(i,r i),le_rfl⟩)
  apply PF.right (y:=fun i => .pair (e i (r i)) (f i (r i)))
  refine PF.spin (fun a => decide (a = some .pos)) r e f h.num first last ?_ ?_ ?_
  · intro i j hj; simp [e,tag_nat,Nat.sub_ne_zero_of_lt hj]
  · intro i; simp [e,tag_nat]
  let l := fun j : BoundIdx r => j.val.1
  let t := fun j : BoundIdx r => j.val.2
  have e₁ : Fits (fun i => n (l i)) (fun i => e (l i) (t i)) :=
    (h.dst.subst l).le fun i => by simp [e,W.nat_size]
  have e₂ := size.subst (fun i : BoundIdx r => (⟨i.val,i.property.le⟩ : Stage r))
  have a := PF.input (e₁.pair e₂)
  have b : PF (fun i => n (l i)) _ (fun i => .nat (r (l i)-t i)) := a.left
  exact (b.predN.eq (z:=fun i => e (l i) (t i+1)) (fun i => by simp [e,Nat.sub_sub])).pair
    (step l t _ (fun i => i.property) a.right)
end

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

def tally := P.loop (fun v => decide (v.1 ≠ some .z))
  (act (.pop,.push .pos,.stay,.stay,.stay))

theorem tally_ok (a : A) (h : a ≠ .z) (n : ℕ) (d w k : S) : E tally
    (List.replicate n a ++ .z::d,w,[],[],k)
    (.z::d,List.replicate n .pos++w,[],[],k) (2*n+1) := by
  induction n generalizing w with
  | zero => exact .stop rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.replicate_succ']
    simp only [List.append_assoc,List.singleton_append]
    have g := ih (.pos::w)
    apply E.pad (n:=1+(2*n+1)+1) _ (by omega)
    refine E.more ?_ (E.act _ _) g
    simp [tops,h]

theorem abs_ok (a : ℤ) : Rule (tally.seq pourX) (.num a) (.nat a.natAbs) (4*a.natAbs+3) := by
  intro d k
  rw [num_put,nat_put]
  have g := tally_ok (sign a) (by unfold sign;split <;> decide) a.natAbs d [] k
  have l := pourX_ok (List.replicate a.natAbs .pos) (.z::d) [] k
  simp only [List.append_nil,List.reverse_replicate,List.length_replicate] at g l
  exact (g.seq l).pad (by omega)

theorem PF.mass (h : PF n x (fun i => .num (u i))) : Poly n (fun i => (u i).natAbs) :=
  h.dst.le fun _ => Nat.le_succ _
theorem PF.abs (h : PF n x (fun i => .num (u i))) :
    PF n x (fun i => .nat (u i).natAbs) :=
  h.comp (pf h.dst h.mass.nat (((Poly.con n 4).mul h.mass).add (Poly.con n 3)) fun _ => abs_ok _)

theorem PF.negativeAbs (h : PF n x (fun i => .nat (a i))) :
    PF n x (fun i => .num (-(a i:ℤ))) := by
  refine PF.iter a (fun _ j => .num (-(j:ℤ))) h (h.k (.num 0)) ?_ ?_
  · apply (h.dst.subst fun j : Stage a => j.val.1).le
    intro j;simp only [W.sz,Int.natAbs_neg,Int.natAbs_natCast,W.nat_size]
    exact Nat.succ_le_succ j.property
  · intro J l j y _ g
    exact g.dec.eq fun i => by congr 1;omega

theorem PF.neg (h : PF n x (fun i => .num (u i))) :
    PF n x (fun i => .num (-(u i))) := by
  apply (h.negative.cond h.abs h.abs.negativeAbs).eq
  intro i; unfold W.nat; simp only [decide_eq_true_eq]; split <;> congr 1 <;> omega

theorem PF.toNat (h : PF n x (fun i => .num (u i))) :
    PF n x (fun i => .nat (u i).toNat) := by
  apply (h.negative.cond (h.k (.nat 0)) h.abs).eq
  intro i;simp only [decide_eq_true_eq]; split <;> congr 1 <;> omega

theorem PF.forward (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .nat (a i))) :
    PF n x (fun i => .num (u i+(a i:ℤ))) := by
  refine PF.iter a (fun i j => .num (u i+(j:ℤ))) h (g.eq (by simp)) ?_ ?_
  · apply ((g.dst.add h.num).subst fun j : Stage a => j.val.1).le
    intro j;simp only [W.sz]; have := j.property;omega
  · intro J l j y _ d; exact d.inc.eq fun i => by congr 1;omega

theorem PF.back (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .nat (a i))) :
    PF n x (fun i => .num (u i-(a i:ℤ))) := by
  refine PF.iter a (fun i j => .num (u i-(j:ℤ))) h (g.eq (by simp)) ?_ ?_
  · apply ((g.dst.add h.num).subst fun j : Stage a => j.val.1).le
    intro j;simp only [W.sz]; have := j.property;omega
  · intro J l j y _ d; exact d.dec.eq fun i => by congr 1;omega

theorem PF.plus (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .num (v i))) :
    PF n x (fun i => .num (u i+v i)) := by
  apply (h.negative.cond (g.back h.abs) (g.forward h.abs)).eq
  intro i;simp only [decide_eq_true_eq]; split <;> congr 1 <;> omega
end

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

theorem PF.minus (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .num (v i))) :
    PF n x (fun i => .num (u i-v i)) :=
  (g.plus h.neg).eq fun _ => by rw [sub_eq_add_neg]
theorem PF.lt (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .num (v i))) :
    PF n x (fun i => .flag (decide (u i<v i))) :=
  (g.minus h).negative.eq fun _ => by simp
theorem PF.same (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .num (v i))) :
    PF n x (fun i => .flag (decide (u i=v i))) :=
  (g.minus h).zero.eq fun _ => by simp [sub_eq_zero]
theorem PF.multN (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .nat (a i))) :
    PF n x (fun i => .num (u i*(a i:ℤ))) := by
  let f (i : I) (j : ℕ) := W.pair (.num (u i)) (.num (u i*(j:ℤ)))
  have r : PF n x (fun i => f i 0) :=
    (g.pair (h.k (.num 0))).eq fun i => by simp [f]
  refine PF.right (y:=fun i => f i (a i)) (PF.iter a f h r ?_ ?_)
  · apply ((g.dst.add ((g.mass.mul h.num).add (Poly.con n 1))).add (Poly.con n 1)).subst
      (fun j : Stage a => j.val.1) |>.le
    intro j
    simp only [f,W.sz,Int.natAbs_mul,Int.natAbs_natCast]
    have := Nat.mul_le_mul_left (u j.val.1).natAbs j.property
    omega
  · intro J l j y _ r
    have m : PF (fun i => n (l i)) y (fun i => .num (u (l i))) := r.left
    have z : PF (fun i => n (l i)) y (fun i => .num (u (l i)*(j i:ℤ))) := r.right
    exact (m.pair (z.plus m)).eq fun i => by simp [f,mul_add]

theorem PF.times (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .num (v i))) :
    PF n x (fun i => .num (u i*v i)) := by
  have f := g.multN h.abs
  apply (h.negative.cond f.neg f).eq
  intro i;simp only [decide_eq_true_eq]
  split
  · rw [← mul_neg,show -((v i).natAbs:ℤ) = v i by omega]
  · rw [show ((v i).natAbs:ℤ) = v i by omega]

def trial (a b : ℤ) (j : ℕ) := min (-(a.natAbs:ℤ)+j) (a/b)

theorem trial_next (a b : ℤ) (hb : 0 < b) (j : ℕ) :
    (if a < (trial a b j+1)*b then trial a b j else trial a b j+1) = trial a b (j+1) := by
  split
  next h =>
    have := mt (Int.le_ediv_iff_mul_le hb).mp (not_le.mpr h)
    unfold trial at *
    omega
  next h =>
    have := (Int.le_ediv_iff_mul_le hb).mpr (le_of_not_gt h)
    unfold trial at *
    omega
theorem trial_zero (a b : ℤ) : trial a b 0 = -(a.natAbs:ℤ) := by
  have := Int.natAbs_ediv_le_natAbs a b
  unfold trial;omega
theorem trial_end (a b : ℤ) : trial a b (2*a.natAbs) = a/b := by
  have := Int.natAbs_ediv_le_natAbs a b
  unfold trial;omega
theorem trial_bound (a b : ℤ) (j : ℕ) : (trial a b j).natAbs ≤ a.natAbs := by
  have := Int.natAbs_ediv_le_natAbs a b
  unfold trial;omega
end

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

theorem PF.doubleN (h : PF n x (fun i => .nat (a i))) :
    PF n x (fun i => .nat (2*a i)) :=
  (PF.plus (u:=fun i => a i) (v:=fun i => a i) h h).eq fun i => by simp [W.nat,two_mul]

theorem PF.quotPos (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .num (v i)))
    (hp : ∀ i, 0 < v i) : PF n x (fun i => .num (u i/v i)) := by
  let f (i : I) (j : ℕ) := W.pair (.pair (.num (u i)) (.num (v i)))
    (.num (trial (u i) (v i) j))
  have r : PF n x (fun i => f i 0) :=
    ((g.pair h).pair g.abs.negativeAbs).eq fun i => by simp [f,trial_zero]
  have s : PF n x (fun i => f i (2*(u i).natAbs)) := by
    refine PF.iter _ f g.abs.doubleN r ?_ ?_
    · apply (((g.dst.pair h.dst).pair g.dst).subst
        (fun j : Stage (fun i => 2*(u i).natAbs) => j.val.1)).le
      intro j
      simp only [f,W.sz]
      have := trial_bound (u j.val.1) (v j.val.1) j.val.2
      omega
    · intro J l j y _ a
      have m : PF (fun i => n (l i)) y (fun i => .num (u (l i))) := a.left.left
      have b : PF (fun i => n (l i)) y (fun i => .num (v (l i))) := a.left.right
      have q : PF (fun i => n (l i)) y
          (fun i => .num (trial (u (l i)) (v (l i)) (j i))) := a.right
      apply (a.left.pair ((m.lt (q.inc.times b)).cond q q.inc)).eq
      intro i
      simp only [f,W.L,decide_eq_true_eq,← trial_next _ _ (hp _)]
      split <;> rfl
  exact s.right.eq fun i => by simp [f,W.R,trial_end]

theorem PF.quot (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .num (v i))) :
    PF n x (fun i => .num (u i/v i)) := by
  let d (i : I) : ℤ := if v i = 0 then 1 else (v i).natAbs
  have f : PF n x (fun i => .num (d i)) :=
    (h.zero.cond (h.k (.num 1)) h.abs).eq fun i => by simp [W.nat,d];split <;> rfl
  have r := g.quotPos f (fun i => by unfold d;split <;> omega)
  apply (h.zero.cond (h.k (.num 0)) (h.negative.cond r.neg r)).eq
  intro i
  simp only [d,decide_eq_true_eq]
  split
  next e => rw [e,Int.ediv_zero]
  next e =>
    split
    · rw [show ((v i).natAbs:ℤ) = - v i by omega,Int.ediv_neg,neg_neg]
    · rw [show ((v i).natAbs:ℤ) = v i by omega]

theorem PF.rem (g : PF n x (fun i => .num (u i))) (h : PF n x (fun i => .num (v i))) :
    PF n x (fun i => .num (u i%v i)) :=
  (g.minus (h.times (g.quot h))).eq fun _ => by rw [Int.emod_def]
end

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

def cut (w : W) : ℕ → W
  | 0 => w
  | j+1 => (cut w j).R

theorem cut_size (w : W) (j : ℕ) : (cut w j).sz ≤ w.sz := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (cut w j).rr.trans ih

theorem cut_succ (w : W) (j : ℕ) : cut w (j+1) = cut w.R j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg W.R ih

theorem cut_look (w : W) (j : ℕ) : (cut w j).L = w.look j := by
  induction j generalizing w with
  | zero => cases w <;> rfl
  | succ j ih => rw [cut_succ,ih]; cases w <;> rfl

theorem cut_len (w : W) (j : ℕ) : (cut w j).length = w.length-j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have r (a : W) : a.R.length = a.length-1 := by cases a <;> simp [W.R,W.length]
    rw [cut,r,ih,Nat.sub_sub]

theorem cut_tag (w : W) (j : ℕ) : tag (cut w j) = some .fork ↔ j < w.length := by
  have l (z : W) : tag z = some .fork ↔ 0 < z.length := by
    cases z with
    | num a => rw [tag_num];split_ifs <;> simp [W.length]
    | pair => simp [W.length,tag_pair]
  rw [l,cut_len];omega

theorem PF.len (h : PF n x y) : PF n x (fun i => .nat (y i).length) := by
  let r := fun i => (y i).length
  have hr : Poly n r := h.dst.le fun i => (y i).len
  let l (i : I) (j : ℕ) := cut (y i) j
  have f : PF n x (fun i => .pair (l i (r i)) (.nat (r i))) := by
    refine PF.spin (fun a => decide (a = some .fork)) r l (fun _ j => .nat j)
      hr (h.pair (h.k (.nat 0))) ((h.dst.le (fun _ => cut_size _ _)).pair hr.nat) ?_ ?_ ?_
    · intro i j hj; exact decide_eq_true ((cut_tag _ _).mpr hj)
    · intro i; simp [l,r,cut_tag]
    let π := fun j : BoundIdx r => j.val.1
    have g : Fits (fun i => n (π i)) (fun i => l (π i) i.val.2) :=
      (h.dst.subst π).le fun _ => cut_size _ _
    have t : Poly (fun i => n (π i)) (fun i => i.val.2) :=
      (hr.subst π).le fun j => j.property.le
    have z := PF.input (g.pair t.nat)
    exact z.left.right.pair (PF.nextN (a:=fun i : BoundIdx r => i.val.2) z.right)
  exact f.right

theorem PF.item (h : PF n x y) (g : PF n x (fun i => .nat (a i))) :
    PF n x (fun i => (y i).look (a i)) := by
  have t : PF n x (fun i => cut (y i) (a i)) :=
    PF.iter a (fun i j => cut (y i) j) g h
      ((h.dst.subst (fun i : Stage a => i.val.1)).le fun _ => cut_size _ _)
      (fun _ _ _ _ z => z.right)
  exact t.left.eq fun i => cut_look _ _
end

section
variable {I J : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ} {u v : I → ℤ}

def flipOne (x : W) : W := .pair x.L.R (.pair x.L.L x.R)
def rolls (w : W) : ℕ → W
  | 0 => w
  | j+1 => flipOne (rolls w j)
theorem rolls_succ (w : W) (j : ℕ) : rolls w (j+1) = rolls (flipOne w) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg flipOne ih

def rev (a b : W) := (rolls (.pair a b) a.length).R
@[simp] theorem rev_num (t : ℤ) (b : W) : rev (.num t) b = b := rfl
@[simp] theorem rev_pair (a b c : W) :
    rev (.pair a b) c = rev b (.pair a c) := by
  rw [rev,W.length,rolls_succ];rfl

theorem rev_twice (a b c : W) :
    rev (rev a b) c = rev b (a.append c) := by
  induction a generalizing b with
  | num => rfl
  | pair l r _ h => rw [rev_pair,h,rev_pair];rfl

theorem rolls_bound (a b : W) (t : ℕ) (g : t ≤ a.length) :
    (rolls (.pair a b) t).sz = (W.pair a b).sz := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    cases a with
    | num => simp [W.length] at g
    | pair l r =>
      rw [rolls_succ]
      change (rolls (.pair r (.pair l b)) t).sz = _
      rw [ih r _ (Nat.le_of_succ_le_succ g)]
      simp only [W.sz];omega

theorem PF.rev (h : PF n x y) (g : PF n x z) : PF n x (fun i => Bit.rev (y i) (z i)) := by
  let r := fun i => (y i).length
  let f := fun i => rolls (.pair (y i) (z i))
  have q : PF n x (fun i => f i (r i)) := by
    refine PF.iter r f h.len (h.pair g) ?_ ?_
    · apply ((h.dst.pair g.dst).subst (fun i : Stage r => i.val.1)).le
      intro i; exact (rolls_bound _ _ _ i.property).le
    · intro J l j w _ a
      exact a.left.right.pair (a.left.left.pair a.right)
  exact q.right

theorem PF.cat (h : PF n x y) (g : PF n x z) :
    PF n x (fun i => (y i).append (z i)) :=
  ((h.rev (h.k (.num 0))).rev g).eq fun _ => by rw [rev_twice,rev_num]

theorem PF.op (hx : Fits n x) (o : Op) :
    PF n x (fun i => o.run (x i)) := by
  have h := PF.input hx
  have g := h.left.integer
  have r := h.right.integer
  cases o with
  | const w => exact h.k w
  | copy => exact h
  | fst => exact h.left
  | snd => exact h.right
  | atom => exact h.atom
  | len => exact h.len
  | plus => exact g.plus r
  | minus => exact g.minus r
  | times => exact g.times r
  | quot => exact g.quot r
  | rem => exact g.rem r
  | lt => exact g.lt r
  | eq => exact g.same r
  | cat => exact h.left.cat h.right
  | item => exact h.left.item r.toNat
end

/-! ### Compiling the recursive instruction with explicit continuations -/

section
def markIs (a : A) (v : View) := decide (v.2.2.2.2 = some a)
def popK := act (.stay,.stay,.stay,.stay,.pop)
def pushK (a : A) := act (.stay,.stay,.stay,.stay,.push a)
theorem popK_ok (a : A) (d k : S) : E popK (mem d (a::k)) (mem d k) 1 := E.act _ _
theorem pushK_ok (a : A) (d k : S) : E (pushK a) (mem d k) (mem d (a::k)) 1 := E.act _ _

def ret (q : P) := swap.seq ((pushD .fork).seq (q.seq popK))
def down (a : A) := popD.seq (popK.seq ((pushK a).seq (pushK .pos)))
def go (p q : P) := dup.seq (p.seq
  (.branch (topIs .fork) (down .neg) (ret q)))
def resumeL (q : P) := swap.seq
  (.branch (topIs .fork) (down .fork) (swap.seq ((pushD .fork).seq (ret q))))
def resumeR (q : P) :=
  (pushD .fork).seq (swap.seq ((pushD .fork).seq (ret q)))
def walk (p q : P) := P.branch (markIs .pos) (go p q)
  (.branch (markIs .neg) (resumeL q) (resumeR q))
def busy (v : View) := !(markIs .z v)
def descent (p q : P) :=
  (pushK .z).seq ((pushK .pos).seq ((P.loop busy (walk p q)).seq popK))

theorem on_fork (x y : W) (d k : S) :
    topIs .fork (tops (mem (put (.pair x y) d) k)) = true := by rw [pair_put];rfl

theorem down_ok (a b : A) (x y : W) (d k : S) :
    E (down a) (mem (put (.pair x y) d) (b::k)) (mem (put x (put y d)) (.pos::a::k)) 7 :=
  (peel_ok x y d _).seq ((popK_ok b _ k).seq ((pushK_ok a _ k).seq (pushK_ok .pos _ _)))

variable {p q : P} {s t : ℕ} {x y : W}

theorem ret_ok {v : W} (h : Rule q (.pair x v) y t) (a : A) (d k : S) :
    E (ret q) (mem (put v (put x d)) (a::k)) (mem (put y d) k)
      (t+4*x.sz+4*v.sz+16) := by
  exact ((swap_ok v x d _).seq ((join_ok x v d _).seq
    ((h d _).seq (popK_ok a _ k)))).pad (by omega)

theorem leaf (h : Rule p x (.list []) s) (g : Rule q (.pair x (.list [])) y t)
    (d k : S) :
    Flow busy (walk p q) (mem (put x d) (.pos::k)) (mem (put y d) k)
      (s+t+10*x.sz+36) := by
  have a := (dup_ok x d (.pos::k)).seq ((h _ _).seq (E.no (p:=down .neg)
    (num_view 0 _ _) (ret_ok g .pos d k)))
  exact (Flow.single (b:=busy) rfl (E.yes (b:=markIs .pos)
    (q:=P.branch (markIs .neg) (resumeL q) (resumeR q)) rfl a)).pad
    (by simp only [W.list,W.sz,Int.natAbs_zero];omega)

theorem enter {l r : W} (h : Rule p x (.pair l r) s) (q : P) (d k : S) :
    Flow busy (walk p q) (mem (put x d) (.pos::k))
      (mem (put l (put r (put x d))) (.pos::.neg::k)) (s+6*x.sz+20) := by
  have a := (dup_ok x d (.pos::k)).seq ((h _ _).seq (E.yes (q:=ret q)
    (on_fork l r _ _) (down_ok .neg .pos l r _ k)))
  exact (Flow.single (b:=busy) rfl (E.yes (b:=markIs .pos)
    (q:=P.branch (markIs .neg) (resumeL q) (resumeR q)) rfl a)).pad (by omega)
end

section
variable {p q : P} {s t : ℕ} {x y u v : W}

theorem after_one (p : P) (h : Rule q (.pair x (.list [u])) y t) (d k : S) :
    Flow busy (walk p q) (mem (put u (put (.list []) (put x d))) (.neg::k))
      (mem (put y d) k) (t+4*x.sz+12*u.sz+70) := by
  have f := (swap_ok u (.list []) (put x d) (.neg::k)).seq
    (E.no (p:=down .fork) (num_view 0 _ _)
      ((swap_ok (.list []) u _ _).seq ((join_ok u (.list []) _ _).seq
        (ret_ok h .neg d k))))
  exact (Flow.single (b:=busy) rfl (E.no (b:=markIs .pos) (p:=go p q) rfl
    (E.yes (b:=markIs .neg) (q:=resumeR q) rfl f))).pad
      (by simp only [W.list,W.sz,Int.natAbs_zero];omega)

theorem another (p q : P) (u r x : W) (d k : S) :
    Flow busy (walk p q) (mem (put u (put (.list [r]) (put x d))) (.neg::k))
      (mem (put r (put (.list []) (put u (put x d)))) (.pos::.fork::k))
      (4*u.sz+4*r.sz+40) := by
  have f := (swap_ok u (.list [r]) (put x d) (.neg::k)).seq
    (E.yes (q:=swap.seq ((pushD .fork).seq (ret q))) (on_fork r (.list []) _ _)
      (down_ok .fork .neg r (.list []) _ k))
  exact (Flow.single (b:=busy) rfl (E.no (b:=markIs .pos) (p:=go p q) rfl
    (E.yes (b:=markIs .neg) (q:=resumeR q) rfl f))).pad
      (by simp only [W.list,W.sz,Int.natAbs_zero];omega)

theorem after_two (p : P) (h : Rule q (.pair x (.list [u,v])) y t) (d k : S) :
    Flow busy (walk p q)
      (mem (put v (put (.list []) (put u (put x d)))) (.fork::k))
      (mem (put y d) k) (t+4*x.sz+8*u.sz+8*v.sz+70) := by
  have f := (join_ok v (.list []) (put u (put x d)) (.fork::k)).seq
    ((swap_ok (.list [v]) u _ _).seq ((join_ok u (.list [v]) _ _).seq
      (ret_ok h .fork d k)))
  exact (Flow.single (b:=busy) rfl (E.no (b:=markIs .pos) (p:=go p q) rfl
    (E.no (b:=markIs .neg) (p:=resumeL q) rfl f))).pad
      (by simp only [W.list,W.sz,Int.natAbs_zero];omega)

theorem descent_rule (h : ∀ d k, Flow busy (walk p q)
    (mem (put x d) (.pos::k)) (mem (put y d) k) s) :
    Rule (descent p q) x y (s+7) := by
  intro d k
  exact ((pushK_ok .z _ k).seq ((pushK_ok .pos _ _).seq
    (((h d (.z::k)).finish rfl).seq (popK_ok .z _ k)))).pad (by omega)
end

section
def Sim (c : C) (p : P) (s : Cap) :=
  ∀ {x y t}, Exec c x y t → Rule p x y (s.atN t)

variable {a b : C} {p q : P} {s t : Cap}

def overhead (s t : Cap) := ((s+t) + (.c 50 * Cap.X)) + .c 160

theorem traverse (h : Sim a p s) (g : Sim b q t) (N : ℕ) {x y n}
    (he : Exec (.fold a b) x y n) (hn : n ≤ N) (d k : S) :
    Flow busy (walk p q) (mem (put x d) (.pos::k)) (mem (put y d) k)
      (n * (overhead s t).atN N) := by
  induction n using Nat.strong_induction_on generalizing x y d k with
  | h n ih =>
    cases he with
    | @leaf _ _ x y i j l r =>
      have z := l.input
      have f := s.mono (show i ≤ N by omega)
      have e := t.mono (show j ≤ N by omega)
      have bnd := Nat.mul_le_mul_right ((overhead s t).atN N)
        (show 1 ≤ i+j+fee x y by unfold fee;omega)
      rw [one_mul] at bnd
      refine (leaf (h l) (g r) d k).pad (le_trans ?_ bnd)
      change _ ≤ s.atN N + t.atN N + 50*N+160
      omega
    | @one _ _ x y u v i j m first child last =>
      have z := first.input
      have w := child.output
      have f := s.mono (show i ≤ N by omega)
      have e := t.mono (show j ≤ N by omega)
      have p0 : 1 ≤ fee x y := by unfold fee;omega
      have bnd := Nat.mul_le_mul_right ((overhead s t).atN N)
        (show 1+m ≤ i+j+fee x y+m by omega)
      rw [Nat.add_mul,one_mul] at bnd
      refine ((enter (l:=u) (r:=.list []) (h first) q d k).cat
        ((ih m (by omega) child (by omega) _ _).cat (after_one p (g last) d k))).pad
          (le_trans ?_ bnd)
      generalize ha : m * (overhead s t).atN N = b
      change _ ≤ s.atN N + t.atN N + 50*N+160 + b
      omega
    | @two _ _ x y l r u v i j m o first left right last =>
      have z := first.input
      have w := left.output
      have u₁ := right.input
      have u₂ := right.output
      have f := s.mono (show i ≤ N by omega)
      have e := t.mono (show j ≤ N by omega)
      have p0 : 1 ≤ fee x y := by unfold fee;omega
      have bnd := Nat.mul_le_mul_right ((overhead s t).atN N)
        (show 1+m+o ≤ i+j+fee x y+m+o by omega)
      rw [Nat.add_mul,Nat.add_mul,one_mul] at bnd
      refine ((enter (l:=l) (r:=.list [r]) (h first) q d k).cat
        ((ih m (by omega) left (by omega) _ _).cat ((another p q u r x d k).cat
          ((ih o (by omega) right (by omega) _ _).cat (after_two p (g last) d k))))).pad
        (le_trans ?_ bnd)
      generalize ha : m * (overhead s t).atN N = b₁
      generalize hb : o * (overhead s t).atN N = b₂
      change _ ≤ s.atN N + t.atN N + 50*N+160 + b₁ + b₂
      omega
end

section
theorem sim_all (a : C) : ∃ p s, Sim a p s := by
  induction a with
  | prim o =>
    obtain ⟨_,_,p,s,h⟩ := PF.op (x:=id) (Poly.base W.sz) o
    refine ⟨p,s,?_⟩
    intro x y n e
    have hx := e.input
    cases e
    exact fun d k => (h x d k).pad (s.mono hx)
  | seq a b ha hb =>
    obtain ⟨p,s,h⟩ := ha
    obtain ⟨q,t,g⟩ := hb
    refine ⟨p.seq q,Cap.add (s+t) (.c 1),?_⟩
    intro x y n e
    cases e with
    | @seq _ _ _ _ _ i j l r =>
      intro d k
      have ht := s.mono (show i ≤ i+j+fee x y by omega)
      have hu := t.mono (show j ≤ i+j+fee x y by omega)
      exact ((h l d k).seq (g r d k)).pad (Nat.add_le_add_right (Nat.add_le_add ht hu) 1)
  | both a b ha hb =>
    obtain ⟨p,s,h⟩ := ha
    obtain ⟨q,t,g⟩ := hb
    refine ⟨tandem p q,overhead s t,?_⟩
    intro x y n e
    cases e with
    | @both _ _ _ z w i j l r =>
      intro d k
      let n := i+j+fee x (.pair z w)
      have hx := l.input
      have hz := l.output
      have hw := r.output
      have ht := s.mono (show i ≤ n by unfold n;omega)
      have hu := t.mono (show j ≤ n by unfold n;omega)
      refine (rule_pair (h l) (g r) d k).pad ?_
      change _ ≤ s.atN n + t.atN n + 50*n+160
      unfold n at *
      omega
  | branch a b c ha hb hc =>
    obtain ⟨p,s,h⟩ := ha
    obtain ⟨q,t,g⟩ := hb
    obtain ⟨u,v,l⟩ := hc
    refine ⟨choose p q u,overhead s (t+v),?_⟩
    intro x y n e
    cases e with
    | @branch _ _ _ flag _ _ i j f r =>
      intro d k
      let n := i+j+fee x y
      have hx := f.input
      have ht := s.mono (show i ≤ n by unfold n;omega)
      have hu := t.mono (show j ≤ n by unfold n;omega)
      have hv := v.mono (show j ≤ n by unfold n;omega)
      cases flag
      · refine (choose_false (q:=q) (h f) (l r) d k).pad ?_
        change _ ≤ s.atN n + (t.atN n + v.atN n) + 50*n+160
        unfold n at *;omega
      · refine (choose_true (r:=u) (h f) (g r) d k).pad ?_
        change _ ≤ s.atN n + (t.atN n + v.atN n) + 50*n+160
        unfold n at *;omega
  | fold a b ha hb =>
    obtain ⟨p,s,h⟩ := ha
    obtain ⟨q,t,g⟩ := hb
    exact ⟨descent p q,Cap.add (.mul .X (overhead s t)) (.c 7),
      fun {_ _ n} e => descent_rule (traverse h g n e le_rfl)⟩

theorem pf_of_fast {I : Type} {n : I → ℕ} {x y : I → W}
    (h : Fast n x y) : PF n x y := by
  refine ⟨h.cap_in,h.cap,?_⟩
  obtain ⟨c,q,g⟩ := h
  obtain ⟨p,s,f⟩ := sim_all c
  obtain ⟨r,hr⟩ := s.compose q
  refine ⟨p,r,fun i d k => ?_⟩
  obtain ⟨t,e,l⟩ := g i
  exact (f e d k).pad ((s.mono l).trans (hr _).symm.le)
end

/-! ### Canonical binary coding and actual I/O -/

section
theorem unary_eq {a b : A} (ha : a ≠ .z) (hb : b ≠ .z) (m n : ℕ) (x y : S)
    (h : List.replicate m a ++ .z::x = List.replicate n b ++ .z::y) :
    m = n ∧ (m = 0 ∨ a = b) ∧ x = y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp at h;exact ⟨rfl,Or.inl rfl,h⟩
    | succ n =>
      rw [List.replicate_succ,List.cons_append] at h
      exact False.elim (hb (List.cons.inj h).1.symm)
  | succ m ih =>
    cases n with
    | zero =>
      rw [List.replicate_succ,List.cons_append] at h
      exact False.elim (ha (List.cons.inj h).1)
    | succ n =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at h
      obtain ⟨e,_,g⟩ := ih n h.2
      exact ⟨congrArg Nat.succ e, Or.inr h.1,g⟩

theorem put_unique (w v : W) (d e : S) (h : put w d = put v e) : w=v ∧ d=e := by
  have same : tag w = tag v := by rw [← tag_put w d [],← tag_put v e [],h]
  induction w generalizing v d e with
  | num a =>
    cases v with
    | num b =>
      rw [num_put,num_put] at h
      obtain ⟨l,g,r⟩ := unary_eq (a:=sign a) (b:=sign b)
        (by unfold sign; split <;> decide) (by unfold sign; split <;> decide) _ _ _ _ h
      have : a=b := by
        unfold sign at g
        split_ifs at g <;> simp at g <;> omega
      exact ⟨congrArg W.num this,r⟩
    | pair => rw [tag_num,tag_pair] at same;split_ifs at same <;> contradiction
  | pair a b left right =>
    cases v with
    | num j => rw [tag_pair,tag_num] at same;split_ifs at same <;> contradiction
    | pair l r =>
      rw [pair_put,pair_put] at h
      have first := (List.cons.inj h).2
      have tagEq (u v : W) (x y : S) (e : put u x = put v y) : tag u = tag v := by
        rw [← tag_put u x [],← tag_put v y [],e]
      obtain ⟨al,t⟩ := left _ _ _ first (tagEq _ _ _ _ first)
      obtain ⟨br,z⟩ := right _ _ _ t (tagEq _ _ _ _ t)
      exact ⟨congrArg₂ W.pair al br,z⟩

def digits : A → Bool × Bool
  | .pos => (false,true)
  | .neg => (true,false)
  | .fork => (true,true)
  | _ => (false,false)
def letter (a b : Bool) := if a then (if b then A.fork else .neg) else (if b then .pos else .z)
def binary (s : S) := s.flatMap (fun v => [(digits v).1,(digits v).2])
def bitW (w : W) := binary (enc w)
def ungroup : Bits → S
  | a::b::s => letter a b :: ungroup s
  | _ => []

theorem ungroup_bits (s : S) :
    ungroup (binary s) = s.map (fun v => letter (digits v).1 (digits v).2) := by
  induction s with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons _) ih

theorem recover (w : W) : ungroup (bitW w) = enc w := by
  rw [bitW,ungroup_bits]
  induction w with
  | num i =>
    unfold enc sign
    split <;> simp [digits,letter]
  | pair u v hu hv => simp only [enc,List.map_cons,List.map_append,hu,hv];rfl

theorem bit_injective : Function.Injective bitW := by
  intro u v h
  have g := congrArg ungroup h
  rw [recover,recover] at g
  exact (put_unique u v [] [] (by simp [put,g])).1

theorem bit_length (w : W) : (bitW w).length = 2*w.sz := by
  have h (s : S) : (binary s).length = 2*s.length := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      change (binary s).length+1+1 = 2*(s.length+1)
      omega
  rw [bitW,h,enc_length]
end

section
/-- Read a prefix tree from right to left. A final equality check
rejects any noncanonical binary spelling and any trailing junk. -/
def reduceToken : A → List W → List W
  | .z, l => .num 0 :: l
  | .pos, .num i::l => .num (i+1) :: l
  | .neg, .num i::l => .num (i-1) :: l
  | .fork, x::y::l => (.pair x y)::l
  | _, _ => []

def readWord (s : Bits) : Option W :=
  match (ungroup s).foldr reduceToken [] with
  | [w] => if bitW w = s then some w else none
  | _ => none

theorem fold_nat (n : ℕ) (l : List W) :
    (enc (.nat n)).foldr reduceToken l = W.nat n::l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enc_nat,List.replicate_succ,List.cons_append,List.foldr_cons,← enc_nat,ih]
    simp [W.nat,reduceToken]

theorem fold_neg (n : ℕ) (l : List W) :
    (enc (.num (-(n:ℤ)))).foldr reduceToken l = W.num (-(n:ℤ))::l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enc_ineg,List.replicate_succ,List.cons_append,List.foldr_cons,← enc_ineg,ih,reduceToken]
    rw [show -(n:ℤ)-1 = -((n+1:ℕ):ℤ) by omega]

theorem token_roundtrip (w : W) (l : List W) :
    (enc w).foldr reduceToken l = w::l := by
  induction w generalizing l with
  | num i =>
    rcases le_or_gt i 0 with h|h
    · rw [show i = -(i.natAbs:ℤ) by omega]
      exact fold_neg _ l
    · rw [show i = (i.toNat:ℤ) by omega]
      exact fold_nat _ l
  | pair a b u v =>
    rw [enc,List.foldr_cons,List.foldr_append,v,u];rfl

theorem binary_roundtrip (w : W) : readWord (bitW w) = some w := by
  simp [readWord,recover,token_roundtrip]

theorem accepted_encoding (s : Bits) (w : W) : readWord s = some w ↔ bitW w = s := by
  constructor
  · intro h
    unfold readWord at h
    split at h
    · split at h
      next e => cases h; exact e
      · contradiction
    · contradiction
  · rintro rfl; exact binary_roundtrip _
end

section
open AuditQ20.Representation

theorem list_injective : Function.Injective W.list := by
  intro l r e
  induction l generalizing r with
  | nil => cases r <;> first | rfl | contradiction
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      simp only [W.list,W.pair.injEq] at e
      exact congrArg₂ List.cons e.1 (ih e.2)

theorem point_injective {d : ℕ} : Function.Injective (@pointWord d) := by
  intro v w e
  have h := list_injective e
  funext i
  have q := congrArg (fun l => l[i.val]?) h
  simp [i.isLt] at q
  exact q

theorem mapped_unique {α β : Type} {f : α → β} (h : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l r e
  induction l generalizing r with
  | nil => cases r <;> first | rfl | contradiction
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      have q := List.cons.inj e
      exact congrArg₂ List.cons (h q.1) (ih q.2)

theorem packet_unique {d m n : ℕ} {v w : List (ZV d)}
    (h : bitW (packet m v) = bitW (packet n w)) : m=n ∧ v=w := by
  have e := bit_injective h
  simp only [packet,W.pair.injEq,W.nat,W.num.injEq,Int.natCast_inj] at e
  exact ⟨e.1,mapped_unique point_injective (list_injective e.2)⟩

theorem instance_unique {k : ℕ} {a b : Instance k} (h : bitW a.word = bitW b.word) :
    a = b := by
  cases a with
  | mk l m =>
    cases b with
    | mk r n =>
      obtain ⟨rfl,rfl⟩ := packet_unique (m:=m) (n:=n) (v:=l) (w:=r) h
      rfl
end

section
def turn := P.loop (fun v => v.1.isSome)
  (.act fun v => (.pop,.push (v.1.getD .z),.stay,.stay,.stay))
def moreX (v : View) := v.2.1.isSome
def applyEach (p : P) := P.loop moreX p

theorem turn_ok (d x : S) : E turn (d,x,[],[],[]) ([],d.reverse++x,[],[],[])
    (2*d.length+1) := by
  induction d generalizing x with
  | nil => exact .stop rfl
  | cons a d ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply E.pad (n:=1+(2*d.length+1)+1) _ (by omega)
    exact .more rfl (.act _ _) (ih (a::x))

theorem each_ok (p : P) (f : A → S) (t : ℕ) (h : ∀ a d x,
    E p (d,a::x,[],[],[]) (f a++d,x,[],[],[]) t) (x d : S) :
    E (applyEach p) (d,x,[],[],[]) (mem ((x.reverse.flatMap f)++d) []) ((t+1)*x.length+1) := by
  induction x generalizing d with
  | nil => exact .stop rfl
  | cons a x ih =>
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,List.length_cons]
    exact (E.more (b:=moreX) rfl (h a d x) (ih _)).pad (by rw [Nat.mul_succ];omega)

def expandAll (p : P) (s : S) :=
  turn.seq ((write s).seq (applyEach p))

theorem write_aux (s d x : S) :
    E (write s) (d,x,[],[],[]) (s++d,x,[],[],[]) (2*s.length+1) := by
  induction s with
  | nil => exact E.act _ _
  | cons a s ih =>
    exact (ih.seq (one (.push a,.stay,.stay,.stay,.stay) _)).pad (by rw [List.length_cons];omega)

theorem expand_ok (p : P) (f : A → S) (t : ℕ) (h : ∀ a d x,
    E p (d,a::x,[],[],[]) (f a++d,x,[],[],[]) t) (s d : S) :
    E (expandAll p s) (mem d []) (mem ((d.flatMap f)++s) []) ((t+3)*d.length+2*s.length+5) := by
  have a := turn_ok d []
  have b := write_aux s [] d.reverse
  have c := each_ok p f t h d.reverse s
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c
  exact (a.seq (b.seq c)).pad (by simp only [Nat.add_mul];omega)

def raw (b : Bits) : Bank := mem (b.map A.bit) []
def inCode (a : A) : S := if a = .bit true then [.fork,.pos,.z] else [.fork,.z]
def packBit := (pushD .z).seq
  ((P.branch (fun v => decide (v.2.1 = some (.bit true))) (pushD .pos) skip).seq
   (act (.push .fork,.pop,.stay,.stay,.stay)))
def inputBits := expandAll packBit [.z]

theorem pack_ok (a : A) (d x : S) : E packBit (d,a::x,[],[],[]) (inCode a++d,x,[],[],[]) 6 := by
  refine E.seq (n:=1) (m:=4) (E.act _ _) ?_
  by_cases h : a = .bit true
  · subst a;exact E.seq (E.yes rfl (E.act _ _)) (E.act _ _)
  · rw [inCode,ite_eq_right h]
    exact E.seq (E.no (by simp [tops,doAll,doOne,h]) (E.act _ _)) (E.act _ _)

theorem input_ok (s : Bits) : E inputBits (raw s) (mem (enc (inbox s)) []) (9*s.length+7) := by
  have e : (s.map A.bit).flatMap inCode ++ [A.z] = enc (inbox s) := by
    induction s with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.flatMap_cons,List.append_assoc,ih]
      cases a <;> rfl
  have g := expand_ok packBit inCode 6 pack_ok [.z] (s.map A.bit)
  rw [e,List.length_map] at g
  exact g

def disp (a : A) : S := [.bit (digits a).1,.bit (digits a).2]
def printBit := P.seq
  (.act (fun v => (.push (.bit (digits (v.2.1.getD .z)).2),.stay,.stay,.stay,.stay)))
  (.act (fun v => (.push (.bit (digits (v.2.1.getD .z)).1),.pop,.stay,.stay,.stay)))
def outBits := expandAll printBit []

theorem print_ok (a : A) (d x : S) : E printBit (d,a::x,[],[],[]) (disp a++d,x,[],[],[]) 3 :=
  E.seq (E.act _ _) (E.act _ _)

theorem output_ok (w : W) : E outBits (mem (enc w) []) (raw (bitW w)) (6*w.sz+5) := by
  have h (s : S) : s.flatMap disp = (binary s).map A.bit := by
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.flatMap_cons,ih];rfl
  have g := expand_ok printBit disp 3 print_ok [] (enc w)
  rw [List.append_nil,h,enc_length] at g
  exact g
end

section
def OnBits (f : Bits → Bits) :=
  ∃ p : P, ∃ t : Cap, ∀ s, E p (raw s) (raw (f s)) (t.atN s.length)

theorem to_bits {f : Bits → W} (h : Fast List.length inbox f) :
    OnBits (fun s => bitW (f s)) := by
  obtain ⟨_,⟨m,hm⟩,p,t,h⟩ := pf_of_fast h
  let v : Cap := ((.c 9 * Cap.X) + t) + ((.c 6 * m) + .c 14)
  refine ⟨inputBits.seq (p.seq outBits),v,fun s => ?_⟩
  have e := h s [] []
  simp only [put,List.append_nil] at e
  refine ((input_ok s).seq (e.seq (output_ok _))).pad ?_
  change _ ≤ 9*s.length + t.atN s.length + (6*m.atN s.length + 14)
  have g : (f s).sz ≤ m.atN s.length := hm s
  omega
end

/-! ### Finite control -/

section
/-- The finite control of the stack machine. Each transition tests just
the five top letters and performs at most one elementary operation per stack. -/
abbrev Driver (Q : Type) := Q → View → Option Q × Ops

inductive Trace {Q : Type} (δ : Driver Q) : Option Q → Bank → Option Q → Bank → ℕ → Prop where
  | nil {q x} : Trace δ q x q x 0
  | step {q r u x s z n} : δ q (tops x) = (r,u) →
      Trace δ r (doAll u x) s z n → Trace δ (some q) x s z (n+1)
  | pad {q r x y n m} : Trace δ q x r y n → n ≤ m → Trace δ q x r y m

theorem Trace.cat {Q : Type} {δ : Driver Q} {q r s : Option Q} {x y z : Bank} {n m : ℕ}
    (h : Trace δ q x r y n) (g : Trace δ r y s z m) : Trace δ q x s z (n+m) := by
  induction h with
  | nil => simpa using g
  | step f _ ih => exact (Trace.step f (ih g)).pad (by omega)
  | pad _ _ ih => exact (ih g).pad (by omega)

abbrev Addr := List P
def places : P → Addr → List Addr
  | .act f, k => [.act f::k]
  | .seq u v, k => (.seq u v::k)::(places u (v::k) ++ places v k)
  | .branch b u v, k => (.branch b u v::k)::(places u k ++ places v k)
  | .loop b u, k => (.loop b u::k)::places u (.loop b u::k)

theorem places_self (p : P) (k : Addr) : p::k ∈ places p k := by
  cases p <;> simp [places]

abbrev Loc (L : List Addr) := {s : Addr // s ∈ L}

instance finiteLoc (L : List Addr) : Finite (Loc L) :=
  (List.finite_toSet L).to_subtype

open Classical in
def label (L : List Addr) (s : Addr) : Option (Loc L) :=
  if h : s ∈ L then some ⟨s,h⟩ else none

def noop : Ops := (.stay,.stay,.stay,.stay,.stay)

def drive (L : List Addr) : Driver (Loc L) := fun q t =>
  match q.val with
  | [] => (none,noop)
  | .act f::k => (label L k,f t)
  | .seq u v::k => (label L (u::v::k),noop)
  | .branch b u v::k => (label L ((if b t then u else v)::k),noop)
  | .loop b u::k => (label L (if b t then u::.loop b u::k else k),noop)

theorem no_empty (p : P) (k : Addr) : [] ∉ places p k := by
  induction p generalizing k <;> simp [places, *]

theorem label_nil (p : P) : label (places p []) [] = none := by
  simp [label,no_empty]
end

section
theorem E.trace {p : P} {x y : Bank} {n : ℕ} (h : E p x y n)
    (L : List Addr) (k : Addr) (inside : places p k ⊆ L) :
    Trace (drive L) (label L (p::k)) x (label L k) y n := by
  induction h generalizing k with
  | act f x =>
    rw [show label L (.act f::k) = some ⟨_,inside (places_self _ _)⟩ by
      simp [label,inside (places_self _ _)]]
    exact .step (r:=label L k) (u:=f (tops x)) rfl .nil
  | @seq u v x y z n m _ _ a b =>
    have h := inside (places_self _ _)
    have g : places u (v::k) ⊆ L := fun _ e => inside (by rw [places];simp [e])
    have j : places v k ⊆ L := fun _ e => inside (by rw [places];simp [e])
    rw [show label L (.seq u v::k) = some ⟨_,h⟩ by simp [label,h]]
    exact .step (r:=label L (u::v::k)) (u:=noop) rfl ((a _ g).cat (b _ j))
  | @yes b u v x y n he _ a =>
    have h := inside (places_self _ _)
    have g : places u k ⊆ L := fun _ e => inside (by rw [places];simp [e])
    rw [show label L (.branch b u v::k) = some ⟨_,h⟩ by simp [label,h]]
    exact .step (r:=label L (u::k)) (u:=noop) (by simp [drive,he]) (a _ g)
  | @no b u v x y n he _ a =>
    have h := inside (places_self _ _)
    have g : places v k ⊆ L := fun _ e => inside (by rw [places];simp [e])
    rw [show label L (.branch b u v::k) = some ⟨_,h⟩ by simp [label,h]]
    exact .step (r:=label L (v::k)) (u:=noop) (by simp [drive,he]) (a _ g)
  | @stop b u x he =>
    have h := inside (places_self _ _)
    rw [show label L (.loop b u::k) = some ⟨_,h⟩ by simp [label,h]]
    exact .step (r:=label L k) (u:=noop) (by simp [drive,he]) .nil
  | @more b u x y z n m he _ _ a c =>
    have h := inside (places_self _ _)
    have g : places u (.loop b u::k) ⊆ L := fun _ e => inside (by rw [places];simp [e])
    rw [show label L (.loop b u::k) = some ⟨_,h⟩ by simp [label,h]]
    exact .step (r:=label L (u::.loop b u::k)) (u:=noop)
      (by simp [drive,he]) ((a _ g).cat (c _ inside))
  | pad _ l ih => exact (ih _ inside).pad l

theorem E.driver {p : P} {x y : Bank} {n : ℕ} (h : E p x y n) :
    Trace (drive (places p [])) (label (places p []) [p]) x none y n := by
  have f := h.trace (places p []) [] (by rfl)
  rw [label_nil] at f
  exact f
end

/-! ### Single-tape transitions and the quadratic sweep estimate -/

section
def empty : View := (none,none,none,none,none)
def col (m : Bank) (i : ℕ) : View :=
  (m.1[i]?,m.2.1[i]?,m.2.2.1[i]?,m.2.2.2.1[i]?,m.2.2.2.2[i]?)

theorem col_top (m : Bank) : col m 0 = tops m := by
  simp [col,tops,List.head?_eq_getElem?]

def space (m : Bank) : ℕ :=
  m.1.length + m.2.1.length + m.2.2.1.length + m.2.2.2.1.length + m.2.2.2.2.length

theorem space_inc (m : Bank) (u : Ops) : space (doAll u m) ≤ space m + 5 := by
  have h (d : D) (s : S) : (doOne d s).length ≤ s.length + 1 := by
    cases d <;> simp [doOne]; omega
  have := h u.1 m.1
  have := h u.2.1 m.2.1
  have := h u.2.2.1 m.2.2.1
  have := h u.2.2.2.1 m.2.2.2.1
  have := h u.2.2.2.2 m.2.2.2.2
  simp only [space,doAll]
  omega

theorem empty_iff (m : Bank) (i : ℕ) : col m i = empty ↔
    m.1.length ≤ i ∧ m.2.1.length ≤ i ∧ m.2.2.1.length ≤ i ∧
      m.2.2.2.1.length ≤ i ∧ m.2.2.2.2.length ≤ i := by
  simp only [col,empty,Prod.mk.injEq,List.getElem?_eq_none_iff]

theorem empty_far (m : Bank) {i : ℕ} (h : space m ≤ i) : col m i = empty := by
  rw [empty_iff]; unfold space at h;omega

theorem past {m : Bank} {i j : ℕ} (h : col m i = empty) (g : i < j) (u : Ops) :
    col (doAll u m) j = empty ∧ col m j = empty := by
  have l (d : D) (s : S) (a : s.length ≤ i) : (doOne d s).length ≤ j := by
    cases d <;> simp [doOne] <;> omega
  rw [empty_iff] at h
  rw [empty_iff,empty_iff]
  simp only [doAll]
  constructor
  · exact ⟨l _ _ h.1,l _ _ h.2.1,l _ _ h.2.2.1,l _ _ h.2.2.2.1,l _ _ h.2.2.2.2⟩
  · omega

def upd (d : D) (back : Option (Option A)) (cur after : Option A) : Option A :=
  match d with
  | .stay => cur
  | .pop => after
  | .push a => back.getD (some a)

def update (u : Ops) (b : Option View) (v w : View) : View :=
  (upd u.1 (b.map Prod.fst) v.1 w.1,
   upd u.2.1 (b.map (fun x => x.2.1)) v.2.1 w.2.1,
   upd u.2.2.1 (b.map (fun x => x.2.2.1)) v.2.2.1 w.2.2.1,
   upd u.2.2.2.1 (b.map (fun x => x.2.2.2.1)) v.2.2.2.1 w.2.2.2.1,
   upd u.2.2.2.2 (b.map (fun x => x.2.2.2.2)) v.2.2.2.2 w.2.2.2.2)

def before {α : Type} (f : ℕ → α) : ℕ → Option α
  | 0 => none
  | j+1 => some (f j)

theorem upd_spec (d : D) (l : S) (i : ℕ) :
    upd d (before (fun j => l[j]?) i) l[i]? l[i+1]? = (doOne d l)[i]? := by
  cases d <;> cases i <;> simp [upd,before,doOne]

theorem update_spec (u : Ops) (m : Bank) (i : ℕ) :
    update u (before (col m) i) (col m i) (col m (i+1)) = col (doAll u m) i := by
  have r (f : View → Option A) :
      (before (col m) i).map f = before (fun j => f (col m j)) i := by cases i <;> rfl
  simp only [update,r,col,doAll,upd_spec]
end

section
/-- A fixed finite alphabet. Blank is (false,empty), the two input letters
use the first track. The extra bit marks column zero during a return sweep. -/
abbrev Letter := Bool × View
abbrev Reel := ℤ → Letter

def blank : Letter := (false,empty)
def stripe (x : Bool) : Letter := (false,some (.bit x),none,none,none,none)
def onTape (x : Bits) : Reel := fun i =>
  if 0 ≤ i then ((x[i.toNat]?).map stripe).getD blank else blank

theorem alphabet_ok : stripe true ≠ stripe false ∧ stripe true ≠ blank ∧ stripe false ≠ blank :=
  by simp [stripe,blank,empty]

abbrev State (Q : Type) := Q × ℤ × Reel
abbrev Table (Q : Type) := Q → Letter → Option (Q × Letter × Tape.Move)

variable {Q : Type}
def overwrite (a : Reel) (i : ℤ) (x : Letter) : Reel := fun j => if j = i then x else a j
theorem unchanged (a : Reel) (i : ℤ) : overwrite a i (a i) = a := by
  funext j; unfold overwrite; split <;> simp_all

/-- A transition reads and writes just the scanned square. Failure to
have a transition is halting. -/
def tick (δ : Table Q) (c : State Q) : Option (State Q) :=
  (δ c.1 (c.2.2 c.2.1)).map fun r =>
    (r.1,c.2.1+r.2.2.shift,overwrite c.2.2 c.2.1 r.2.1)

def reaches (δ : Table Q) (a b : State Q) (n : ℕ) : Prop :=
  ∃ j ≤ n, (fun v : Option (State Q) => v.bind (tick δ))^[j] (some a) = some b

variable {δ : Table Q} {a b c : State Q} {s t : ℕ}

theorem reaches.pad (h : reaches δ a b s) (l : s ≤ t) : reaches δ a b t := by
  obtain ⟨j,m,e⟩ := h
  exact ⟨j,m.trans l,e⟩

theorem reaches.cat (h : reaches δ a b s) (g : reaches δ b c t) :
    reaches δ a c (s+t) := by
  obtain ⟨i,m,u⟩ := h
  obtain ⟨j,l,v⟩ := g
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,u]; exact v⟩

theorem reaches.refl (δ : Table Q) (a : State Q) : reaches δ a a 0 := ⟨0,le_rfl,rfl⟩

theorem stroke {q r : Q} {a : Reel} {i : ℤ} {x : Letter} {d : Tape.Move}
    (h : δ q (a i) = some (r,x,d)) :
    reaches δ (q,i,a) (r,i+d.shift,overwrite a i x) 1 := by
  refine ⟨1,le_rfl,?_⟩
  change tick δ (q,i,a) = _
  simp [tick,h]

theorem stayInk {q r : Q} {a : Reel} {i : ℤ} {d : Tape.Move}
    (h : δ q (a i) = some (r,a i,d)) :
    reaches δ (q,i,a) (r,i+d.shift,a) 1 :=
  by have e := stroke (δ:=δ) (a:=a) (i:=i) h; rw [unchanged] at e;exact e

/-- A single two-way infinite tape, one head, a finite transition table,
    a polynomial number of actual moves, and exactly the output on a
    clean tape with the head returned to zero. -/
def PolynomialTime (f : Bits → Bits) :=
  ∃ (Q : Type) (_ : Finite Q) (δ : Table Q) (start halt : Q) (p : Cap),
    (∀ s, δ halt s = none) ∧
    ∀ x, reaches δ (start,0,onTape x) (halt,0,onTape (f x)) (p.atN x.length)
end

section
theorem onTape_injective : Function.Injective onTape := by
  intro x y h
  apply List.ext_getElem?
  intro i
  have g := congrFun h (i:ℤ)
  simp only [onTape,Int.natCast_nonneg,ite_true,Int.toNat_natCast] at g
  cases a : x[i]? <;> cases b : y[i]? <;> simp [a,b,stripe,blank,empty] at g ⊢
  exact g

theorem finite_alphabet : Finite Letter := inferInstance

theorem finite_moves : Finite Tape.Move := by
  let f : Tape.Move → Fin 3
    | .left => 0
    | .stay => 1
    | .right => 2
  exact Finite.of_injective f (by rintro (_|_|_) (_|_|_) e <;> first | rfl | simp [f] at e)

variable {Q : Type} {δ : Table Q} {a b c : State Q}

theorem halt_limit {i j : ℕ}
    (h : (fun v : Option (State Q) => v.bind (tick δ))^[i] (some a) = some b)
    (g : (fun v : Option (State Q) => v.bind (tick δ))^[j] (some a) = some c)
    (hb : tick δ b = none) : j ≤ i := by
  by_contra! l
  let f := fun v : Option (State Q) => v.bind (tick δ)
  have f₀ : f none = none := rfl
  have f₁ : f (some b) = none := hb
  change f^[j] (some a) = some c at g
  rw [show j = (j-i-1+1)+i by omega,Function.iterate_add_apply,h,
    Function.iterate_succ_apply,f₁,Function.iterate_fixed f₀] at g
  contradiction

theorem unique_halt {t s : ℕ} (h : reaches δ a b t) (g : reaches δ a c s)
    (hb : tick δ b = none) (hc : tick δ c = none) : b = c := by
  obtain ⟨i,_,hx⟩ := h
  obtain ⟨j,_,hy⟩ := g
  have eq := Nat.le_antisymm (halt_limit hx hy hb) (halt_limit hy hx hc)
  subst j
  exact Option.some.inj (hx.symm.trans hy)
end

section
set_option synthInstance.maxSize 640
inductive Mode where
  | ready
  | scan (u : Ops) (prev : Option View)
  | look (u : Ops) (prev : Option View) (x : View)
  | save (u : Ops) (x : View) (out : Letter)
  | back
  deriving Fintype

abbrev HQ (Q : Type) := Option Q × Mode
variable {Q : Type} (δ : Driver Q)

def machine : Table (HQ Q) := fun c a =>
  match c with
  | (none,.ready) => none
  | (some q,.ready) =>
    let r := δ q a.2
    some ((r.1,.scan r.2 none),a,.stay)
  | (q,.scan u prev) =>
    if a.2 = empty then
      let w := update u prev a.2 empty
      match prev with
      | none => some ((q,.ready),(false,w),.stay)
      | some _ => some ((q,.back),(false,w),.left)
    else some ((q,.look u prev a.2),a,.right)
  | (q,.look u prev x) =>
    some ((q,.save u x (prev.isNone,update u prev x a.2)),a,.left)
  | (q,.save u x y) => some ((q,.scan u (some x)),y,.right)
  | (q,.back) =>
    if a.1 then some ((q,.ready),(false,a.2),.stay)
    else some ((q,.back),a,.left)

def band (m : Bank) : Reel :=
  fun j => if 0 ≤ j then (false,col m j.toNat) else blank

theorem band_raw (b : Bits) : band (raw b) = onTape b := by
  funext i
  simp only [band,onTape,raw,mem,col,List.getElem?_map,List.getElem?_nil]
  split
  · cases b[i.toNat]? <;> rfl
  · rfl

theorem band_at (m : Bank) (i : ℕ) : band m i = (false,col m i) := by simp [band]

def marked (m : Bank) : Reel := overwrite (band m) 0 (true,col m 0)

def active (m : Bank) (u : Ops) (i : ℕ) : Reel :=
  fun j => if 0 ≤ j ∧ j < (i:ℤ) then marked (doAll u m) j else band m j

theorem active_start (m : Bank) (u : Ops) : active m u 0 = band m := by
  funext j; exact ite_eq_right (by omega)

theorem active_at (m : Bank) (u : Ops) (i j : ℕ) (h : i ≤ j) :
    active m u i j = (false,col m j) := by
  rw [active,ite_eq_right (by omega),band_at]

theorem mark_at (m : Bank) (i : ℕ) :
    marked m i = (decide (i=0),col m i) := by
  rw [marked,overwrite,band_at]
  cases i <;> simp;omega

theorem active_next (m : Bank) (u : Ops) (i : ℕ) :
    overwrite (active m u i) i ((before (col m) i).isNone,col (doAll u m) i) =
      active m u (i+1) := by
  funext j
  unfold overwrite active
  split
  next h =>
    subst j
    rw [ite_eq_left (by omega),mark_at]
    cases i <;> rfl
  next h =>
    split_ifs <;> first | rfl | omega
end

section
variable {Q : Type} (δ : Driver Q) (q : Option Q)

theorem finished_reel {m : Bank} {i : ℕ} (u : Ops) (g : col m i = empty) :
    overwrite (active m u i) i (false,col (doAll u m) i) =
    if i = 0 then band (doAll u m) else marked (doAll u m) := by
  funext j
  by_cases he : j = (i:ℤ)
  · subst j
    rw [overwrite,ite_eq_left rfl]
    split
    · rw [band_at]
    · rw [mark_at,decide_eq_false (by assumption)]
  rw [overwrite,ite_eq_right he,active]
  by_cases h : 0 ≤ j ∧ j < (i:ℤ)
  · rw [ite_eq_left h,ite_eq_right (show i ≠ 0 by omega)]
  rw [ite_eq_right h]
  have v : band m j = band (doAll u m) j := by
    by_cases hj : 0 ≤ j
    · obtain ⟨a,b⟩ := past g (show i < j.toNat by omega) u
      simp only [band,ite_eq_left hj,a,b]
    · simp [band,hj]
  rw [v]
  split
  · rfl
  · exact (ite_eq_right (show j ≠ 0 by omega)).symm

theorem rewind (m : Bank) (j : ℕ) :
    reaches (machine δ) ((q,.back),(j:ℤ),marked m) ((q,.ready),0,band m) (j+1) := by
  induction j with
  | zero =>
    have h : machine δ (q,.back) (marked m 0) =
        some ((q,.ready), (false,col m 0), Tape.Move.stay) := by
      simp [machine,marked,overwrite]
    have f := stroke (δ:=machine δ) (a:=marked m) (i:=0) h
    have e : overwrite (marked m) 0 (false,col m 0) = band m := by
      funext i; by_cases l : i = 0
      · subst i; simp [overwrite,band]
      · simp [overwrite,marked,l]
    rw [e] at f
    exact f
  | succ j ih =>
    have h : machine δ (q,.back) (marked m (↑(j+1:ℕ))) =
        some ((q,.back),marked m (↑(j+1:ℕ)),Tape.Move.left) := by
      rw [mark_at];simp [machine]
    have f := stayInk (δ:=machine δ) (a:=marked m) (i:=(↑(j+1:ℕ))) h
    rw [show (↑(j+1:ℕ):ℤ)+Tape.Move.left.shift = (j:ℤ) by simp only [Tape.Move.shift];omega] at f
    exact (f.cat ih).pad (by omega)

def cursor (q : Option Q) (m : Bank) (u : Ops) (i : ℕ) : State (HQ Q) :=
  ((q,.scan u (before (col m) i)),i,active m u i)

theorem progress {m : Bank} {i : ℕ} (u : Ops) (h : col m i ≠ empty) :
    reaches (machine δ) (cursor q m u i) (cursor q m u (i+1)) 3 := by
  let b := before (col m) i
  let t := active m u i
  have f : machine δ (q,.scan u b) (t i) =
      some ((q,.look u b (col m i)),t i,Tape.Move.right) := by
    rw [show t i = _ from active_at m u i i le_rfl]
    simp [machine,h]
  have g : machine δ (q,.look u b (col m i)) (t (↑(i+1:ℕ))) =
      some ((q,.save u (col m i) (b.isNone,col (doAll u m) i)),t (↑(i+1:ℕ)),Tape.Move.left) := by
    rw [show t ↑(i+1:ℕ) = _ from active_at m u i (i+1) (by omega)]
    simp only [machine,b,update_spec]
  have j : machine δ (q,.save u (col m i) (b.isNone,col (doAll u m) i)) (t i) =
      some ((q,.scan u (some (col m i))), (b.isNone,col (doAll u m) i), Tape.Move.right) := by simp [machine]
  have f₁ := stayInk (δ:=machine δ) (a:=t) (i:=↑i) f
  have f₂ := stayInk (δ:=machine δ) (a:=t) (i:=↑(i+1:ℕ)) g
  have f₃ := stroke (δ:=machine δ) (a:=t) (i:=↑i) j
  have r : (i:ℤ)+Tape.Move.right.shift = ↑(i+1:ℕ) := by simp only [Tape.Move.shift];omega
  have l : (↑(i+1:ℕ):ℤ)+Tape.Move.left.shift = ↑i := by simp only [Tape.Move.shift];omega
  rw [r] at f₁ f₃
  rw [l] at f₂
  have e := (f₁.cat f₂).cat f₃
  unfold b t at e
  rw [active_next] at e
  exact e
end

section
variable {Q : Type} (δ : Driver Q) (q : Option Q)

theorem sweep_end {m : Bank} {i : ℕ} (u : Ops) (h : col m i = empty) :
    reaches (machine δ) (cursor q m u i) ((q,.ready),0,band (doAll u m)) (i+1) := by
  have a := finished_reel u h
  have f := update_spec u m i
  rw [(past h (Nat.lt_succ_self i) u).2] at f
  cases i with
  | zero =>
    have d : machine δ (q,.scan u none) (active m u 0 (↑(0:ℕ))) =
        some ((q,.ready),(false,col (doAll u m) 0),Tape.Move.stay) := by
      rw [active_at m u 0 0 le_rfl,← f]
      simp [machine,h,before]
    have j := stroke (δ:=machine δ) (a:=active m u 0) (i:=↑(0:ℕ)) d
    rw [a,ite_eq_left rfl] at j
    exact j
  | succ i =>
    have d : machine δ (q,.scan u (some (col m i))) (active m u (i+1) (↑(i+1:ℕ))) =
        some ((q,.back),(false,col (doAll u m) (i+1)),Tape.Move.left) := by
      rw [active_at m u (i+1) _ le_rfl,← f]
      simp [machine,h,before]
    have j := stroke (δ:=machine δ) (a:=active m u (i+1)) (i:=↑(i+1:ℕ)) d
    rw [a,ite_eq_right (by omega),show (↑(i+1:ℕ):ℤ)+Tape.Move.left.shift = ↑i by
      simp only [Tape.Move.shift];omega] at j
    exact (j.cat (rewind δ q _ i)).pad (by omega)

theorem sweep (m : Bank) (u : Ops) (i n : ℕ) (h : space m ≤ i+n) :
    reaches (machine δ) (cursor q m u i) ((q,.ready),0,band (doAll u m)) (4*n+i+1) := by
  induction n generalizing i with
  | zero => exact (sweep_end δ q u (empty_far m (by omega))).pad (by omega)
  | succ n ih =>
    by_cases e : col m i = empty
    · exact (sweep_end δ q u e).pad (by omega)
    exact ((progress δ q u e).cat (ih (i+1) (by omega))).pad (by omega)

def resting (q : Option Q) (m : Bank) : State (HQ Q) :=
  ((q,.ready),0,band m)

theorem driver_step {q : Q} {r : Option Q} {u : Ops} {m : Bank} (h : δ q (tops m) = (r,u)) :
    reaches (machine δ) (resting (some q) m) (resting r (doAll u m)) (4*space m+2) := by
  have a : machine δ (some q,.ready) (band m 0) =
      some ((r,.scan u none),band m 0,Tape.Move.stay) := by
    rw [← Nat.cast_zero (R:=ℤ),band_at,col_top]
    simp [machine,h]
  have j := stayInk (δ:=machine δ) (a:=band m) (i:=0) a
  have v := sweep δ r m u 0 (space m) (by omega)
  unfold cursor at v
  rw [active_start] at v
  exact (j.cat v).pad (by omega)
end

section
variable {Q : Type} {δ : Driver Q} {r s : Option Q} {m w : Bank} {n : ℕ}

theorem Trace.simulation (h : Trace δ r m s w n) :
    reaches (machine δ) (resting r m) (resting s w) (n*(4*(space m+5*n)+2)) := by
  induction h with
  | nil => exact (reaches.refl _ _).pad (Nat.zero_le _)
  | @step q r u x s z n h _ ih =>
    have hx := space_inc x u
    refine ((driver_step δ h).cat ih).pad ?_
    rw [Nat.succ_mul n, Nat.add_comm (4*space x+2)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
  | pad _ l ih =>
    exact ih.pad (Nat.mul_le_mul l (by omega))

theorem real_time (p : P) (x y : Bits) (n : ℕ) (h : E p (raw x) (raw y) n) :
    let l := places p []
    reaches (machine (drive l)) ((label l [p],.ready),0,onTape x)
      ((none,.ready),0,onTape y) (n*(4*(x.length+5*n)+2)) := by
  have e := h.driver.simulation
  unfold resting at e
  rw [band_raw,band_raw,show space (raw x) = x.length by simp [space,raw,mem]] at e
  exact e

theorem OnBits.standard {f : Bits → Bits} (h : OnBits f) : PolynomialTime f := by
  obtain ⟨p,t,h⟩ := h
  let L := places p []
  let c := Cap.mul t (Cap.add (.mul (.c 4) (.add .X (.mul (.c 5) t))) (.c 2))
  exact ⟨HQ (Loc L),inferInstance,machine (drive L),(label L [p],.ready),(none,.ready),
    c,fun _ => rfl,fun x => real_time p x (f x) _ (h x)⟩

theorem standard_of_fast {f : Bits → W} (h : Fast List.length inbox f) :
    PolynomialTime (fun s => bitW (f s)) :=
  (to_bits h).standard
end

/-! ### Bit-string languages and polynomial many-one reductions -/

section
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge AuditQ20.Representation AuditQ20.Tape

inductive Format where
  | points | vertices | walls

inductive FieldChoice where
  | real | rational

variable {k : ℕ}

def validInput (a : Instance k) : Prop :=
  a.points.Nodup ∧ vectorSpan ℝ (intVecToReal '' a.domain) = ⊤ ∧
  ∀ z, intVecToReal z ∈ hull a.points.toFinset ↔ z ∈ a.domain

theorem input_ok_of_proper {a : Instance k} (h : a.proper) : validInput a := by
  obtain ⟨u,_,s,v,_⟩ := h
  refine ⟨u,s,?_⟩
  have e : (a.points.toFinset : Set (ZV (3+k))) = a.domain := by
    ext; simp [Instance.domain]
  rw [hull,e]
  exact v

def describes (a : Instance k) (bits : Bits) : Format → Prop
  | .points => bits = bitW a.word
  | .vertices => ∃ V, CorrectV a.points.toFinset V ∧ bits = bitW (packet a.limit V)
  | .walls => ∃ H, CorrectH a.points.toFinset H ∧ bits = bitW (packet a.limit H)

def yes (a : Instance k) : FieldChoice → Prop
  | .real => a.realYes
  | .rational => a.ratYes

/-- Off the promised set, malformed encodings are rejected. The domain
    predicate contains only dimension and lattice convexity and requires
    a duplicate-free point list. No assertions about optimality enter it. -/
def target (k : ℕ) (e : Format) (f : FieldChoice) (bits : Bits) :=
  ∃ a : Instance k, validInput a ∧ describes a bits e ∧ yes a f

theorem same_hull {a b : Instance k} {v : Bits} {e : Format}
    (h : describes a v e) (g : describes b v e) :
    a.limit = b.limit ∧ hull a.points.toFinset = hull b.points.toFinset := by
  cases e with
  | points =>
    have s : a=b := instance_unique ((show v = bitW a.word from h).symm.trans g)
    subst b;exact ⟨rfl,rfl⟩
  | vertices =>
    obtain ⟨x,hx,u⟩ := h
    obtain ⟨y,hy,w⟩ := g
    obtain ⟨z,rfl⟩ := packet_unique (u.symm.trans w)
    exact ⟨z,hx.2.1.symm.trans hy.2.1⟩
  | walls =>
    obtain ⟨x,hx,u⟩ := h
    obtain ⟨y,hy,w⟩ := g
    obtain ⟨z,rfl⟩ := packet_unique (u.symm.trans w)
    refine ⟨z,Set.ext fun r => ?_⟩
    exact (hx.2.1 r).trans (hy.2.1 r).symm

theorem target_iff {a : Instance k} {v : Bits} {e : Format} (f : FieldChoice)
    (h : validInput a) (g : describes a v e) : target k e f v ↔ yes a f := by
  refine ⟨?_,fun ha => ⟨a,h,g,ha⟩⟩
  rintro ⟨b,hb,gb,y⟩
  obtain ⟨l,s⟩ := same_hull g gb
  have d : a.domain = b.domain := by
    ext z;rw [← h.2.2,← hb.2.2,s]
  cases f with
  | real => unfold yes Instance.realYes at *; rw [l,d];exact y
  | rational => unfold yes Instance.ratYes at *; rw [l,d];exact y

def encode (a : Instance k) (V : List (ZV (3+k))) (H : List (ZV (3+k+1))) : Format → W
  | .points => a.word
  | .vertices => packet a.limit V
  | .walls => packet a.limit H

theorem describes_output {a : Instance k} {V H} (g : CorrectV a.points.toFinset V)
    (h : CorrectH a.points.toFinset H) (e : Format) :
    describes a (bitW (encode a V H e)) e := by
  cases e with
  | points => rfl
  | vertices => exact ⟨V,g,rfl⟩
  | walls => exact ⟨H,h,rfl⟩
end

section
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge AuditQ20.Representation AuditQ20.Tape

/-- Joint guarantee for all three binary formats, with one fixed deterministic
single-tape machine per format, working for both coefficient fields. -/
def StandardStrong (k : ℕ) : Prop :=
  ∀ L, InTapeNP L → ∃ (a : Bits → Instance k)
      (V : Bits → List (ZV (3+k))) (H : Bits → List (ZV (3+k+1))),
    Solves L a ∧
    (∀ s, CorrectV (a s).points.toFinset (V s) ∧ CorrectH (a s).points.toFinset (H s)) ∧
    ∀ e : Format, let f := fun s => bitW (encode (a s) (V s) (H s) e)
                  PolynomialTime f ∧ Poly List.length (fun s => (f s).length) ∧
                  ∀ s, validInput (a s) ∧ describes (a s) (f s) e ∧
                    ∀ j : FieldChoice, L s ↔ target k e j (f s)

theorem all_binary_reductions (k : ℕ) : StandardStrong k := by
  intro L h
  obtain ⟨a,V,H,sol,geo,pt,vt,ht⟩ := strong_from_tapes k L h
  refine ⟨a,V,H,sol,geo,?_⟩
  intro e
  have cost : Fast List.length inbox (fun s => encode (a s) (V s) (H s) e) := by
    cases e
    · exact pt
    · exact vt
    · exact ht
  refine ⟨standard_of_fast cost,((Poly.con List.length 2).mul cost.cap).le
    (fun i => (bit_length _).le),?_⟩
  intro s
  obtain ⟨proper,_,real,rat⟩ := sol s
  have v := input_ok_of_proper proper
  have d := describes_output (geo s).1 (geo s).2 e
  refine ⟨v,d,fun j => ?_⟩
  rw [target_iff j v d]
  obtain ⟨_,r,q⟩ := Instance.optimum proper
  cases j
  · exact real.trans r.symm
  · exact rat.trans q.symm

/-- Standard language many-one hardness, independent of the promise. -/
def NPHard (B : Bits → Prop) : Prop :=
  ∀ L : Bits → Prop, InTapeNP L → ∃ f : Bits → Bits,
    PolynomialTime f ∧ ∀ x, L x ↔ B (f x)

theorem hard_each (k : ℕ) (e : Format) (j : FieldChoice) : NPHard (target k e j) := by
  intro L h
  obtain ⟨a,V,H,_,_,g⟩ := all_binary_reductions k L h
  exact ⟨_,(g e).1,fun x => ((g e).2.2 x).2.2 j⟩

theorem journal_standard : StandardStrong 0 := all_binary_reductions 0

theorem journal_hardness (e : Format) : NPHard (target 0 e .rational) :=
  hard_each 0 e .rational
end

end AuditQ20.Bit
end

#print axioms AuditQ20.Bit.one
#print axioms AuditQ20.Bit.Flow.pad
#print axioms AuditQ20.Bit.Flow.single
#print axioms AuditQ20.Bit.Flow.cat
#print axioms AuditQ20.Bit.Flow.finish
#print axioms AuditQ20.Bit.enc_length
#print axioms AuditQ20.Bit.enc_nat
#print axioms AuditQ20.Bit.enc_ineg
#print axioms AuditQ20.Bit.aux_cons
#print axioms AuditQ20.Bit.aux_app
#print axioms AuditQ20.Bit.load_one
#print axioms AuditQ20.Bit.load_number
#print axioms AuditQ20.Bit.load_tree
#print axioms AuditQ20.Bit.grab_ok
#print axioms AuditQ20.Bit.pourX_ok
#print axioms AuditQ20.Bit.pourY_ok
#print axioms AuditQ20.Bit.del_ok
#print axioms AuditQ20.Bit.dup_ok
#print axioms AuditQ20.Bit.swap_ok
#print axioms AuditQ20.Bit.push_ok
#print axioms AuditQ20.Bit.pop_ok
#print axioms AuditQ20.Bit.pair_put
#print axioms AuditQ20.Bit.join_ok
#print axioms AuditQ20.Bit.peel_ok
#print axioms AuditQ20.Bit.write_ok
#print axioms AuditQ20.Bit.num_put
#print axioms AuditQ20.Bit.nat_put
#print axioms AuditQ20.Bit.num_view
#print axioms AuditQ20.Bit.unpair_left
#print axioms AuditQ20.Bit.unpair_right
#print axioms AuditQ20.Bit.rule_pair
#print axioms AuditQ20.Bit.choose_true
#print axioms AuditQ20.Bit.choose_false
#print axioms AuditQ20.Bit.pf
#print axioms AuditQ20.Bit.atCap
#print axioms AuditQ20.Bit.PF.src
#print axioms AuditQ20.Bit.PF.dst
#print axioms AuditQ20.Bit.PF.num
#print axioms AuditQ20.Bit.PF.eq
#print axioms AuditQ20.Bit.PF.sub
#print axioms AuditQ20.Bit.PF.input
#print axioms AuditQ20.Bit.PF.comp
#print axioms AuditQ20.Bit.PF.k
#print axioms AuditQ20.Bit.PF.left
#print axioms AuditQ20.Bit.PF.right
#print axioms AuditQ20.Bit.PF.pair
#print axioms AuditQ20.Bit.PF.cond
#print axioms AuditQ20.Bit.tag_put
#print axioms AuditQ20.Bit.tag_pair
#print axioms AuditQ20.Bit.tag_nat
#print axioms AuditQ20.Bit.tag_num
#print axioms AuditQ20.Bit.PF.casesTag
#print axioms AuditQ20.Bit.PF.test
#print axioms AuditQ20.Bit.PF.atom
#print axioms AuditQ20.Bit.PF.integer
#print axioms AuditQ20.Bit.PF.negative
#print axioms AuditQ20.Bit.PF.zero
#print axioms AuditQ20.Bit.inc_ok
#print axioms AuditQ20.Bit.dec_ok
#print axioms AuditQ20.Bit.PF.inc
#print axioms AuditQ20.Bit.PF.dec
#print axioms AuditQ20.Bit.PF.nextN
#print axioms AuditQ20.Bit.PF.predN
#print axioms AuditQ20.Bit.wheels_ok
#print axioms AuditQ20.Bit.PF.spin
#print axioms AuditQ20.Bit.PF.iter
#print axioms AuditQ20.Bit.tally_ok
#print axioms AuditQ20.Bit.abs_ok
#print axioms AuditQ20.Bit.PF.mass
#print axioms AuditQ20.Bit.PF.abs
#print axioms AuditQ20.Bit.PF.negativeAbs
#print axioms AuditQ20.Bit.PF.neg
#print axioms AuditQ20.Bit.PF.toNat
#print axioms AuditQ20.Bit.PF.forward
#print axioms AuditQ20.Bit.PF.back
#print axioms AuditQ20.Bit.PF.plus
#print axioms AuditQ20.Bit.PF.minus
#print axioms AuditQ20.Bit.PF.lt
#print axioms AuditQ20.Bit.PF.same
#print axioms AuditQ20.Bit.PF.multN
#print axioms AuditQ20.Bit.PF.times
#print axioms AuditQ20.Bit.trial_next
#print axioms AuditQ20.Bit.trial_zero
#print axioms AuditQ20.Bit.trial_end
#print axioms AuditQ20.Bit.trial_bound
#print axioms AuditQ20.Bit.PF.doubleN
#print axioms AuditQ20.Bit.PF.quotPos
#print axioms AuditQ20.Bit.PF.quot
#print axioms AuditQ20.Bit.PF.rem
#print axioms AuditQ20.Bit.cut_size
#print axioms AuditQ20.Bit.cut_succ
#print axioms AuditQ20.Bit.cut_look
#print axioms AuditQ20.Bit.cut_len
#print axioms AuditQ20.Bit.cut_tag
#print axioms AuditQ20.Bit.PF.len
#print axioms AuditQ20.Bit.PF.item
#print axioms AuditQ20.Bit.rolls_succ
#print axioms AuditQ20.Bit.rev_num
#print axioms AuditQ20.Bit.rev_pair
#print axioms AuditQ20.Bit.rev_twice
#print axioms AuditQ20.Bit.rolls_bound
#print axioms AuditQ20.Bit.PF.rev
#print axioms AuditQ20.Bit.PF.cat
#print axioms AuditQ20.Bit.PF.op
#print axioms AuditQ20.Bit.popK_ok
#print axioms AuditQ20.Bit.pushK_ok
#print axioms AuditQ20.Bit.on_fork
#print axioms AuditQ20.Bit.down_ok
#print axioms AuditQ20.Bit.ret_ok
#print axioms AuditQ20.Bit.leaf
#print axioms AuditQ20.Bit.enter
#print axioms AuditQ20.Bit.after_one
#print axioms AuditQ20.Bit.another
#print axioms AuditQ20.Bit.after_two
#print axioms AuditQ20.Bit.descent_rule
#print axioms AuditQ20.Bit.traverse
#print axioms AuditQ20.Bit.sim_all
#print axioms AuditQ20.Bit.pf_of_fast
#print axioms AuditQ20.Bit.unary_eq
#print axioms AuditQ20.Bit.put_unique
#print axioms AuditQ20.Bit.ungroup_bits
#print axioms AuditQ20.Bit.recover
#print axioms AuditQ20.Bit.bit_injective
#print axioms AuditQ20.Bit.bit_length
#print axioms AuditQ20.Bit.fold_nat
#print axioms AuditQ20.Bit.fold_neg
#print axioms AuditQ20.Bit.token_roundtrip
#print axioms AuditQ20.Bit.binary_roundtrip
#print axioms AuditQ20.Bit.accepted_encoding
#print axioms AuditQ20.Bit.list_injective
#print axioms AuditQ20.Bit.point_injective
#print axioms AuditQ20.Bit.mapped_unique
#print axioms AuditQ20.Bit.packet_unique
#print axioms AuditQ20.Bit.instance_unique
#print axioms AuditQ20.Bit.turn_ok
#print axioms AuditQ20.Bit.each_ok
#print axioms AuditQ20.Bit.write_aux
#print axioms AuditQ20.Bit.expand_ok
#print axioms AuditQ20.Bit.pack_ok
#print axioms AuditQ20.Bit.input_ok
#print axioms AuditQ20.Bit.print_ok
#print axioms AuditQ20.Bit.output_ok
#print axioms AuditQ20.Bit.to_bits
#print axioms AuditQ20.Bit.Trace.cat
#print axioms AuditQ20.Bit.places_self
#print axioms AuditQ20.Bit.no_empty
#print axioms AuditQ20.Bit.label_nil
#print axioms AuditQ20.Bit.E.trace
#print axioms AuditQ20.Bit.E.driver
#print axioms AuditQ20.Bit.col_top
#print axioms AuditQ20.Bit.space_inc
#print axioms AuditQ20.Bit.empty_iff
#print axioms AuditQ20.Bit.empty_far
#print axioms AuditQ20.Bit.past
#print axioms AuditQ20.Bit.upd_spec
#print axioms AuditQ20.Bit.update_spec
#print axioms AuditQ20.Bit.alphabet_ok
#print axioms AuditQ20.Bit.unchanged
#print axioms AuditQ20.Bit.reaches.pad
#print axioms AuditQ20.Bit.reaches.cat
#print axioms AuditQ20.Bit.reaches.refl
#print axioms AuditQ20.Bit.stroke
#print axioms AuditQ20.Bit.stayInk
#print axioms AuditQ20.Bit.onTape_injective
#print axioms AuditQ20.Bit.finite_alphabet
#print axioms AuditQ20.Bit.finite_moves
#print axioms AuditQ20.Bit.halt_limit
#print axioms AuditQ20.Bit.unique_halt
#print axioms AuditQ20.Bit.band_raw
#print axioms AuditQ20.Bit.band_at
#print axioms AuditQ20.Bit.active_start
#print axioms AuditQ20.Bit.active_at
#print axioms AuditQ20.Bit.mark_at
#print axioms AuditQ20.Bit.active_next
#print axioms AuditQ20.Bit.finished_reel
#print axioms AuditQ20.Bit.rewind
#print axioms AuditQ20.Bit.progress
#print axioms AuditQ20.Bit.sweep_end
#print axioms AuditQ20.Bit.sweep
#print axioms AuditQ20.Bit.driver_step
#print axioms AuditQ20.Bit.Trace.simulation
#print axioms AuditQ20.Bit.real_time
#print axioms AuditQ20.Bit.OnBits.standard
#print axioms AuditQ20.Bit.standard_of_fast
#print axioms AuditQ20.Bit.input_ok_of_proper
#print axioms AuditQ20.Bit.same_hull
#print axioms AuditQ20.Bit.target_iff
#print axioms AuditQ20.Bit.describes_output
#print axioms AuditQ20.Bit.all_binary_reductions
#print axioms AuditQ20.Bit.hard_each
#print axioms AuditQ20.Bit.journal_standard
#print axioms AuditQ20.Bit.journal_hardness
