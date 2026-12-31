module

public import AHS20

@[expose] public section


/- Uniform NAND verifiers from discrete Turing machine transitions.
   This file is part of the proof for the fixed-dimension question. -/
set_option Elab.async false

noncomputable section
namespace AuditQ20.Tape
open AuditQ20.Machine AuditQ20.Ports
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

section
abbrev OpList := List (ℕ × ℕ)
def peek (x : Bits) (i : ℕ) := (x[i]?).getD false

def run : OpList → Bits → Bits
  | [], x => x
  | ij::s, x => run s (Plan.negAnd (peek x ij.1) (peek x ij.2) :: x)

def valid : ℕ → OpList → Prop
  | _, [] => True
  | n, ij::s => ij.1 < n ∧ ij.2 < n ∧ valid (n+1) s

def gateW (u : ℕ × ℕ) := W.pair (.nat u.1) (.nat u.2)
def showW (s : OpList) := W.list (s.map gateW)

theorem run_app (a b : OpList) (x : Bits) :
    run (a++b) x = run b (run a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons h a ih => rw [List.cons_append,run,run,ih]

theorem valid_app {n : ℕ} {a b : OpList} (h : valid n a) (g : valid (n+a.length) b) :
    valid n (a++b) := by
  induction a generalizing n with
  | nil => simpa using g
  | cons k a ih =>
    rw [valid] at h
    rw [List.cons_append,valid]
    exact ⟨h.1,h.2.1,ih h.2.2 (by rw [List.length_cons] at g; rwa [show n+1+a.length=n+(a.length+1) by omega])⟩

theorem run_head (s : OpList) (x : Bits) :
    ∃ l : Bits, l.length = s.length ∧ run s x = l++x := by
  induction s generalizing x with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons k s ih =>
    rw [run]
    obtain ⟨l,h,e⟩ := ih (Plan.negAnd (peek x k.1) (peek x k.2)::x)
    exact ⟨l++[Plan.negAnd (peek x k.1) (peek x k.2)],by simp [h],by simp [e]⟩

theorem peek_base {x : Bits} {i : ℕ} (h : i < x.length) (y : Bits) :
    peek (x++y) i = peek x i := by simp [peek,List.getElem?_append_left h]

theorem peek_drop (x y : Bits) (i : ℕ) :
    peek (x++y) (x.length+i) = peek y i := by
  simp [peek,List.getElem?_append_right]

theorem show_append (s t : OpList) :
    showW (s++t) = (showW s).append (showW t) := by
  simp [showW,W.list_append]

theorem show_len (s : OpList) : (showW s).length = s.length := by
  simp [showW,W.list_len]

theorem show_size {s : OpList} {n : ℕ} (h : valid n s) :
    (showW s).sz ≤ s.length * (2*(n+s.length)+4) + 1 := by
  induction s generalizing n with
  | nil => simp [showW,W.list,W.sz]
  | cons k s ih =>
    rw [valid] at h
    have he := ih h.2.2
    change (W.pair (gateW k) (showW s)).sz ≤ _
    rw [List.length_cons,W.pair_sz,gateW,W.pair_sz,W.nat_size,W.nat_size,Nat.succ_mul]
    rw [show n+1+s.length=n+(s.length+1) by omega] at he
    omega

def emit : (s : OpList) → {n : ℕ} → valid n s → 0 < n → Gates n
  | [], _, _, p => .output ⟨0,p⟩
  | k::s, _, h, _ => .nand ⟨k.1,h.1⟩ ⟨k.2,h.2.1⟩ (emit s h.2.2 (by omega))

theorem emit_spec {n : ℕ} (s : OpList) (h : valid n s) (p : 0 < n) :
    (emit s h p).word = showW s ∧
    ∀ x, (emit s h p).eval x = peek (run s x) 0 := by
  induction s generalizing n with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons k s ih =>
    obtain ⟨a,b⟩ := ih h.2.2 (by omega)
    rw [emit]
    constructor
    · rw [Gates.word,a];rfl
    · intro x
      rw [Gates.eval,b];rfl
end

section
def Checks (m k : ℕ) (p : Bits → Prop) (s : OpList) :=
  valid (k+m) s ∧ 0 < s.length ∧
  ∀ x y : Bits, x.length = k → y.length = m → (peek (run s (x++y)) 0 = true ↔ p y)

variable {m k : ℕ} {p q : Bits → Prop} {s t : OpList}

theorem Checks.congr (hs : Checks m k p s) (h : ∀ y : Bits, y.length = m → (p y ↔ q y)) :
    Checks m k q s :=
  ⟨hs.1,hs.2.1,fun x y hx hy => (hs.2.2 x y hx hy).trans (h y hy)⟩

def readBit (i : ℕ) : OpList := [(i,i),(0,0)]

theorem check_bit {i : ℕ} (hi : i < m) (k : ℕ) :
    Checks m k (fun y => peek y i = true) (readBit (k+i)) := by
  refine ⟨by simp [readBit,valid,hi],by simp [readBit],?_⟩
  intro x y hx _
  subst k
  simp only [readBit,run,peek_drop]
  change Plan.negAnd (Plan.negAnd _ _) (Plan.negAnd _ _) = true ↔ _
  simp [Plan.negAnd]

def opposite (s : OpList) : OpList := s ++ [(0,0)]
def tandem (s t : OpList) : OpList := s ++ t ++ [(t.length,0),(0,0)]

theorem Checks.neg (hs : Checks m k p s) : Checks m k (fun y => ¬p y) (opposite s) := by
  refine ⟨valid_app hs.1 (by simp [valid];have := hs.2.1; omega),by simp [opposite],?_⟩
  intro x y hx hy
  simp only [opposite,run_app,run,← hs.2.2 x y hx hy]
  change Plan.negAnd (peek (run s (x++y)) 0) (peek (run s (x++y)) 0) = true ↔ _
  simp [Plan.negAnd]

theorem Checks.conj (hs : Checks m k p s) (ht : Checks m (k+s.length) q t) :
    Checks m k (fun y => p y ∧ q y) (tandem s t) := by
  have h : valid (k + m + s.length) t := by
    rw [show k+m+s.length=k+s.length+m by omega];exact ht.1
  refine ⟨valid_app (valid_app hs.1 h) ?_,by simp [tandem],?_⟩
  · simp [valid]; have := hs.2.1; omega
  intro x y hx hy
  have s₁ := hs.2.2 x y hx hy
  obtain ⟨u,hu,eu⟩ := run_head s (x++y)
  have t₁ := ht.2.2 (u++x) y (by rw [List.length_append];omega) hy
  rw [List.append_assoc,← eu] at t₁
  obtain ⟨v,hv,ev⟩ := run_head t (run s (x++y))
  have dp : peek (run t (run s (x++y))) t.length = peek (run s (x++y)) 0 := by
    rw [ev,← hv,← Nat.add_zero v.length,peek_drop]
  simp only [tandem,run_app,run,dp,← s₁,← t₁]
  have b (a c : Bool) : Plan.negAnd (Plan.negAnd a c) (Plan.negAnd a c) = true ↔ a = true ∧ c = true := by
    cases a <;> cases c <;> decide
  exact b _ _

def ready : OpList := [(0,0),(1,0)]

theorem check_true (m k : ℕ) (h : 0 < m) :
    Checks m k (fun _ => True) ready := by
  refine ⟨by simp [valid,ready];omega, by decide,?_⟩
  intro x y _ _
  rw [ready,run,run,run]
  change Plan.negAnd (peek (x++y) 0) (Plan.negAnd (peek (x++y) 0) (peek (x++y) 0)) = true ↔ _
  cases peek (x++y) 0 <;> simp [Plan.negAnd]
end

section
structure Env (ι : Type) where
  n : ι → ℕ
  x : ι → W
  m : ι → ℕ
  pos : ∀ i, 0 < m i
  width : Fast n x (fun i => .nat (m i))

variable {ι : Type} {e : Env ι} {P Q : ι → Bits → Prop}

def Test (e : Env ι) (P : ι → Bits → Prop) : Prop :=
  ∃ a : ι → ℕ → OpList,
    (∀ i k, Checks (e.m i) k (P i) (a i k)) ∧
    (∀ i k, (a i k).length = (a i 0).length) ∧
    ∀ {J : Type} (f : J → ι) (z : J → W) (k : J → ℕ),
      Fast (fun j => e.n (f j)) z (fun j => e.x (f j)) →
      Fast (fun j => e.n (f j)) z (fun j => W.nat (k j)) →
      Fast (fun j => e.n (f j)) z (fun j => showW (a (f j) (k j)))

theorem Test.change (h : Test e P) (r : ∀ i (y : Bits), y.length = e.m i → (P i y ↔ Q i y)) :
    Test e Q := by
  obtain ⟨s,t,a,b⟩ := h
  exact ⟨s,fun i k => (t i k).congr (r i),a,b⟩

theorem Test.read (a : ι → ℕ) (ha : Fast e.n e.x (fun i => .nat (a i)))
    (h : ∀ i, a i < e.m i) :
    Test e (fun i y => peek y (a i) = true) := by
  refine ⟨fun i k => readBit (k+a i), fun i k => check_bit (h i) k,fun _ _ => rfl,?_⟩
  intro J f z k hz hk
  have v := hk.plus (hz.thenDo (ha.subst f))
  exact (v.pair v).pair (hz.konst (showW [(0,0)]))

theorem Test.truth (e : Env ι) : Test e (fun _ _ => True) :=
  ⟨fun _ _ => ready,fun i k => check_true _ k (e.pos i),fun _ _ => rfl,
    fun _ _ _ h _ => h.konst _⟩

theorem Test.neg (p : Test e P) : Test e (fun i y => ¬P i y) := by
  obtain ⟨a,h,g,t⟩ := p
  refine ⟨fun i k => opposite (a i k),fun i k => (h i k).neg,?_,?_⟩
  · intro i k
    simp only [opposite,List.length_append,g i k]
  intro J f z k h₁ h₂
  exact ((t f z k h₁ h₂).cat (h₁.konst (showW [(0,0)]))).eq
    (fun _ => (show_append ..).symm)

theorem show_tandem {n : ι → ℕ} {u : ι → W} {a b : ι → OpList}
    (ha : Fast n u (fun i => showW (a i))) (hb : Fast n u (fun i => showW (b i))) :
    Fast n u (fun i => showW (tandem (a i) (b i))) := by
  have l := hb.len.eq (z:=fun i => W.nat (b i).length) (fun i => by rw [show_len])
  have t := (l.pair (ha.konst (.nat 0))).pair (ha.konst (showW [(0,0)]))
  apply ((ha.cat hb).cat t).eq
  intro i
  rw [tandem,show_append,show_append]
  rfl

theorem Test.conj (p : Test e P) (q : Test e Q) : Test e (fun i y => P i y ∧ Q i y) := by
  obtain ⟨a,h,g,t⟩ := p
  obtain ⟨b,h',g',t'⟩ := q
  refine ⟨fun i k => tandem (a i k) (b i (k+(a i k).length)),fun i k => (h i k).conj (h' ..),?_,?_⟩
  · intro i k
    simp only [tandem,List.length_append,g i k]
    rw [g',g' i (0+_)]
  intro J f z k h₁ h₂
  have r := t f z k h₁ h₂
  refine show_tandem r (t' f z _ h₁ (h₂.plus ?_))
  exact r.len.eq fun _ => by rw [show_len]

theorem Test.disj (p : Test e P) (q : Test e Q) : Test e (fun i y => P i y ∨ Q i y) :=
  (p.neg.conj q.neg).neg.change fun _ _ _ => by tauto
theorem Test.imp (p : Test e P) (q : Test e Q) : Test e (fun i y => P i y → Q i y) :=
  (p.neg.disj q).change fun _ _ _ => by tauto
theorem Test.iff (p : Test e P) (q : Test e Q) : Test e (fun i y => P i y ↔ Q i y) :=
  ((p.imp q).conj (q.imp p)).change fun _ _ _ => by tauto

theorem Test.cond {p : ι → Bool} (h : Fast e.n e.x (fun i => .flag (p i)))
    (a : Test e P) (b : Test e Q) :
    Test e (fun i y => if p i then P i y else Q i y) := by
  obtain ⟨s,f,u,g⟩ := a
  obtain ⟨t,v,w,d⟩ := b
  refine ⟨fun i k => if p i then s i k else t i k,?_,?_,?_⟩
  · intro i k
    cases hp : p i <;> simp [hp,v,f]
  · intro i k
    cases hp : p i <;> simp [hp,u i k,w i k]
  intro J m z k h₁ h₂
  exact ((h₁.thenDo (h.subst m)).cond (g m z k h₁ h₂) (d m z k h₁ h₂)).eq
    fun j => by simp only [apply_ite showW]

theorem Test.host {p : ι → Bool} (h : Fast e.n e.x (fun i => .flag (p i))) :
    Test e (fun i _ => p i = true) := by
  have a := Test.truth e
  exact (Test.cond h a a.neg).change fun _ _ _ => by simp

theorem Test.every {α : Type} [Fintype α] {F : α → ι → Bits → Prop}
    (h : ∀ a, Test e (F a)) : Test e (fun i y => ∀ a, F a i y) := by
  classical
  suffices u : ∀ s : Finset α, Test e (fun i y => ∀ a ∈ s, F a i y) by
    exact (u Finset.univ).change (fun _ _ _ => by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (Test.truth e).change (fun _ _ _ => by simp)
  | @insert a s _ ih => exact ((h a).conj ih).change (fun _ _ _ => by simp)
end

section
variable {ι : Type} {e : Env ι} {r : ι → ℕ}

abbrev Slot {ι : Type} (r : ι → ℕ) := Σ i, Fin (r i)
def Env.extend (e : Env ι) {r : ι → ℕ} (a : Fast e.n e.x (fun i => .nat (r i))) :
    Env (Slot r) where
  n i := e.n i.1
  x i := .pair (e.x i.1) (.nat i.2.val)
  m i := e.m i.1
  pos i := e.pos i.1
  width := by
    have g := (e.width.cap_in.subst (fun i : Slot r => i.1)).pair
      (((a.numCap.subst (fun i : Slot r => i.1)).le
        (b:=fun i => i.2.val) fun i => i.2.isLt.le).nat)
    exact (Fast.input g).L.thenDo (e.width.subst _)

def series {r k : ℕ} (s : Fin r → ℕ → OpList) : ℕ → OpList
  | 0 => ready
  | j+1 =>
    let a := series (k:=k) s j
    if hj : j < r then tandem a (s ⟨j,hj⟩ (k+a.length)) else a

theorem series_ok {l m r : ℕ} (hm : 0 < m) {P : ℕ → Bits → Prop}
    {s : Fin r → ℕ → OpList} (hs : ∀ (i : Fin r) k, Checks m k (P i.val) (s i k))
    (k : ℕ) (hl : l ≤ r) :
    Checks m k (fun y => ∀ i < l, P i y) (series (k:=k) s l) := by
  induction l with
  | zero => exact (check_true m k hm).congr fun _ _ => by simp
  | succ j ih =>
    have h := ih (by omega)
    rw [series,dite_eq_left (show j < r by omega)]
    exact (h.conj (hs ⟨j,by omega⟩ _)).congr
      fun _ _ => Nat.forall_lt_succ_right.symm

theorem series_len {r : ℕ} {s : Fin r → ℕ → OpList}
    (g : ∀ i k, (s i k).length = (s i 0).length) (k l : ℕ) :
    (series (k:=k) s l).length = (series (k:=0) s l).length := by
  induction l with
  | zero => rfl
  | succ j ih =>
    simp only [series]
    by_cases hj : j < r
    · simp only [dite_eq_left hj,tandem,List.length_append,ih]
      rw [g _ (k+_),g _ (0+_)]
    · simp only [dite_eq_right hj,ih]

theorem series_size {r M : ℕ} {s : Fin r → ℕ → OpList}
    (g : ∀ i k, (s i k).length = (s i 0).length)
    (b : ∀ i, (s i 0).length ≤ M) (k l : ℕ) :
    (series (k:=k) s l).length ≤ 2+l*(M+2) := by
  induction l with
  | zero => simp [series,ready]
  | succ j ih =>
    rw [series,Nat.succ_mul]
    by_cases hj : j < r
    · simp only [dite_eq_left hj,tandem,List.length_append,List.length_cons,List.length_nil]
      rw [g _ (k+_)]
      have := b ⟨j,hj⟩
      omega
    · rw [dite_eq_right hj];omega
end

section
variable {ι : Type} {e : Env ι} {r : ι → ℕ}

theorem Test.range (P : ι → ℕ → Bits → Prop)
    (a : Fast e.n e.x (fun i => .nat (r i)))
    (g : Test (e.extend a) (fun u => P u.1 u.2.val)) :
    Test e (fun i y => ∀ j < r i, P i j y) := by
  obtain ⟨s,h,equal,time⟩ := g
  let u (i : ι) (j : Fin (r i)) := s ⟨i,j⟩
  have ok (i : ι) (k l : ℕ) (hl : l ≤ r i) :
      Checks (e.m i) k (fun y => ∀ j < l, P i j y) (series (k:=k) (u i) l) :=
    series_ok (e.pos i) (P:=P i) (fun j => h ⟨i,j⟩) _ hl
  have eqn (i : ι) (j : Fin (r i)) := equal ⟨i,j⟩
  refine ⟨fun i k => series (k:=k) (u i) (r i),fun i k => ok i k _ le_rfl,
    fun i k => series_len (eqn i) k _,?_⟩
  have d := Fast.input (e.extend a).width.cap_in
  have v := time id (e.extend a).x (fun _ => 0) d (d.konst (.nat 0))
  obtain ⟨p,hp⟩ := (v.len.eq (z:=fun i => W.nat (s i 0).length) (fun _ => by simp only [show_len,id])).numCap
  intro J f z k hz hk
  let n (j : J) := e.n (f j)
  let m (j : J) := r (f j)
  have hm : Fast n z (fun j => .nat (m j)) := hz.thenDo (a.subst f)
  let value (j : J) (i : ℕ) := showW (series (k:=k j) (u (f j)) i)
  have cap : Poly n (fun i => p.atN (n i)) := ⟨p, fun _ => le_rfl⟩
  have sz := (Poly.con n 2).add (hm.numCap.mul (cap.add (Poly.con n 2)))
  have mem := hk.numCap.add ((e.width.numCap.subst f).add sz)
  have total := (sz.mul (((Poly.con n 2).mul mem).add (Poly.con n 4))).add (Poly.con n 1)
  refine Fast.loop m value hm ?_ (hz.konst (showW ready)) ?_
  · apply (total.subst (fun i : Stage m => i.val.1)).le
    rintro ⟨⟨i,l⟩,hl⟩
    apply (show_size (ok (f i) (k i) l hl).1).trans
    have hu := series_size (s:=u (f i)) (eqn (f i)) (M:=p.atN (n i))
      (fun j => hp ⟨f i,j⟩) (k i) l
    have hu' := hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 2)
    dsimp only
    rw [Nat.add_assoc (k i) (e.m (f i))]
    gcongr
  intro A w y j hj hy hi prior
  have hx := hy.thenDo (hz.subst w)
  have ho := hy.thenDo (hk.subst w)
  have count := prior.len.eq (z:=fun b =>
      .nat (series (k:=k (w b)) (u (f (w b))) (j b)).length)
    (fun _ => by simp only [value,show_len])
  let atI (b : A) : Slot r := ⟨f (w b), j b,hj b⟩
  have next := time atI y _ (hx.pair hi) (ho.plus count)
  exact (show_tandem prior next).eq fun b => by
    have hb : j b < r (f (w b)) := hj b
    simp only [value,series,dite_eq_left hb]
    rfl
end

section
variable {ι : Type} {e : Env ι}

abbrev Ready (e : Env ι) (v : ι → ℕ) := Fast e.n e.x (fun i => .nat (v i))
theorem index_old {r j : ι → ℕ} (h : Ready e r) (v : Ready e j) :
    Ready (e.extend h) (fun z => j z.1) :=
  (Fast.input (e.extend h).width.cap_in).L.thenDo (v.subst _)
theorem index_now {r : ι → ℕ} (h : Ready e r) :
    Ready (e.extend h) (fun z => z.2.val) :=
  (Fast.input (e.extend h).width.cap_in).R

theorem Test.literal (e : Env ι) (a : ι → ℕ) (ha : Ready e a) (b : Bool) :
    Test e (fun i y => peek y (min (a i) (e.m i-1)) = b) := by
  have h := Test.read (e:=e) _ (ha.nmin (e.width.dec 1))
    (fun i => by have := e.pos i;omega)
  cases b with
  | true => exact h
  | false => exact h.neg.change (fun _ _ _ => by simp)

theorem Test.constant (e : Env ι) (p : Prop) : Test e (fun _ _ => p) := by
  by_cases h : p
  · exact (Test.truth e).change (fun _ _ _ => by simp [h])
  · exact (Test.truth e).neg.change (fun _ _ _ => by simp [h])

def gateEnv (q : ℕ → ℕ) (hy : ∀ m, 0 < m + q m)
    (h : Fast id W.nat (fun m => .nat (q m))) : Env ℕ where
  n := id
  x := W.nat
  m i := i + q i
  pos := hy
  width := (Fast.input h.cap_in).plus h

theorem byTests (L : Bits → Prop) (P : ℕ → Bits → Prop)
    (q : ℕ → ℕ) (hy : ∀ m, 0 < m + q m)
    (h : Fast id W.nat (fun m => .nat (q m)))
    (g : Test (gateEnv q hy h) P)
    (e : ∀ s, L s ↔ ∃ y : Bits, y.length = q s.length ∧ P s.length (s++y)) :
    InNP L := by
  obtain ⟨a,c,_,time⟩ := g
  have u (m : ℕ) : valid (m + q m) (a m 0) := by
    simpa only [gateEnv,Nat.zero_add] using (c m 0).1
  let f : Family := ⟨q, fun m => emit _ (u m) (hy m)⟩
  refine ⟨f,?_,?_⟩
  · have d := Fast.input h.cap_in
    have t := time id W.nat (fun _ => 0) d (d.konst (.nat 0))
    exact (h.pair t).eq fun i => congrArg _ (emit_spec _ (u i) (hy i)).1.symm
  intro x
  rw [e]
  unfold Family.accepts
  apply exists_congr
  intro y
  apply and_congr_right
  intro hz
  rw [show f.circuit x.length = emit _ (u x.length) (hy x.length) from rfl,
    (emit_spec _ _ _).2]
  exact ((c x.length 0).2.2 [] (x++y) rfl (by rw [List.length_append,hz];rfl)).symm
end

section
/-- Two-way infinite single tape. The current head is always at offset
  zero. The next head shift is -1, 0 or 1, depending on the move. -/
inductive Move
  | left | stay | right

def Move.shift : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

def Move.pick : Move → ℕ → ℕ
  | .left, j => j-1
  | .stay, j => j
  | .right, j => j+1

structure TM (Q Γ : Type) where
  start : Q
  blank : Γ
  input : Bool → Γ
  done : Q → Bool
  step : Q → Γ → Bool → Q × Γ × Move

namespace TM
variable {Q Γ : Type} (M : TM Q Γ)

def command (c : Q × Γ) (b : Bool) :=
  if M.done c.1 then (c.1,c.2,Move.stay) else M.step c.1 c.2 b

abbrev Config (Q Γ : Type) := Q × (ℤ → Γ)

def initial (x : Bits) : Config Q Γ :=
  (M.start,fun z =>
    if 0 ≤ z ∧ z.toNat < x.length then M.input (peek x z.toNat) else M.blank)

def tick (c : Config Q Γ) (b : Bool) : Config Q Γ :=
  let d := M.command (c.1,c.2 0) b
  (d.1,fun z => if z + d.2.2.shift = 0 then d.2.1 else c.2 (z+d.2.2.shift))

def traj (x : Bits) (u : ℕ → Bool) : ℕ → Config Q Γ
  | 0 => M.initial x
  | t+1 => M.tick (traj x u t) (u t)

def accepts (x : Bits) (T : ℕ) :=
  ∃ u : ℕ → Bool, M.done (M.traj x u T).1 = true

def cell (x : Bits) (u : ℕ → Bool) (T t j : ℕ) : Q × Γ :=
  ((M.traj x u t).1,(M.traj x u t).2 ((j:ℤ)-T))

def first (x : Bits) (n T j : ℕ) : Q × Γ :=
  (M.start,if T ≤ j ∧ j-T < n then M.input (peek x (j-T)) else M.blank)

theorem initial_cell (x : Bits) (u : ℕ → Bool) (T j : ℕ) :
    M.cell x u T 0 j = M.first x x.length T j := by
  simp only [cell,traj,initial,first]
  rw [show ((j:ℤ)-T).toNat=j-T by omega]
  split_ifs <;> first | rfl | omega

def target (c a : Q × Γ) (b : Bool) (T j : ℕ) : Q × Γ :=
  let d := M.command c b
  (d.1, if d.2.2.pick j = T then d.2.1 else a.2)

def prev (c : Q × Γ) (b : Bool) (j : ℕ) := (M.command c b).2.2.pick j

theorem previous_bounds (c : Q × Γ) (b : Bool) (j t T : ℕ) (h : t < j) (g : t+j < 2*T) :
    t ≤ M.prev c b j ∧ t + M.prev c b j ≤ 2*T := by
  unfold prev
  cases (M.command c b).2.2 <;> simp only [Move.pick] <;> omega

theorem cell_step (x : Bits) (u : ℕ → Bool) (T t j : ℕ) (hj : 0 < j) :
    let c := M.cell x u T t T
    M.cell x u T (t+1) j =
      M.target c (M.cell x u T t (M.prev c (u t) j)) (u t) T j := by
  simp only [cell,traj,tick,target,prev,sub_self]
  have pivot (d : Move) : (j:ℤ)-T+d.shift = (d.pick j : ℤ)-T := by
    cases d <;> simp only [Move.shift,Move.pick] <;> omega
  rw [pivot]
  simp only [sub_eq_zero,Int.natCast_inj]
end TM

/-- Polynomially clocked single-tape nondeterminism with binary branching.
    Accepting configurations have an absorbing transition. -/
def InTapeNP (L : Bits → Prop) :=
  ∃ (q a : ℕ) (M : TM (Fin q) (Fin a)) (p : Cap),
    ∀ x, L x ↔ M.accepts x (p.atN x.length)
end

section
/-- Each unit of the clock has one nondeterministic bit. These are
    followed by the table, with one coordinate per state-letter pair. -/
def span (T : ℕ) := 2*T+1
def extra (A : Type) [Fintype A] (T : ℕ) :=
  T + ((T+1)*span T)*Fintype.card A + 1
def addr {A : Type} [Fintype A] (T t j : ℕ) (c : A) :=
  T + ((t*span T+j)*Fintype.card A + (Fintype.equivFin A c).val)
def tap (a : Bits) (i : ℕ) := peek a (min i (a.length-1))

variable {A : Type} [Fintype A] {T t j : ℕ}

theorem tap_ok {a : Bits} {i : ℕ} (hi : i < a.length) :
    tap a i = peek a i := by rw [tap,min_eq_left (by omega)]

theorem address_bound (ht : t ≤ T) (hj : j < span T) (c : A) :
    T ≤ addr T t j c ∧ addr T t j c < extra A T := by
  have a : t*span T+j < (T+1)*span T := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right (span T) ht
    omega
  have v := Nat.mul_le_mul_right (Fintype.card A) a
  have w := (Fintype.equivFin A c).isLt
  unfold addr extra
  rw [Nat.succ_mul] at v
  omega

theorem radix {m n i j N : ℕ} (a : i < N) (b : j < N)
    (h : m*N+i=n*N+j) : m=n ∧ i=j := by
  have f (u v : ℕ) (g : u < v) : u*N+N ≤ v*N := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ g
  rcases lt_trichotomy m n with h'|h'|h'
  · have := f _ _ h';omega
  · subst n;exact ⟨rfl,Nat.add_left_cancel h⟩
  · have := f _ _ h';omega

theorem address_inj {t' j' : ℕ} {c c' : A} (hj : j < span T) (hj' : j' < span T)
    (h : addr T t j c = addr T t' j' c') : t=t' ∧ j=j' ∧ c=c' := by
  obtain ⟨e,f⟩ := radix (Fintype.equivFin A c).isLt (Fintype.equivFin A c').isLt
    (Nat.add_left_cancel h)
  obtain ⟨g,k⟩ := radix hj hj' e
  exact ⟨g,k,(Fintype.equivFin A).injective (Fin.ext f)⟩

def lit (a : Bits) (n T t j : ℕ) (c : A) :=
  tap a (n+addr T t j c) = true

def fillBit (T : ℕ) (u : ℕ → Bool) (cells : ℕ → ℕ → A) (b : ℕ) : Bool := by
  classical
  exact if b < T then u b
    else decide (∃ t j, t ≤ T ∧ j < span T ∧ b = addr T t j (cells t j))

theorem fill_ok (x : Bits) (T : ℕ) (u : ℕ → Bool) (cells : ℕ → ℕ → A) :
    ∃ y : Bits, y.length = extra A T ∧
      (∀ t < T, tap (x++y) (x.length+t) = u t) ∧
      ∀ t ≤ T, ∀ j < span T, ∀ c, lit (x++y) x.length T t j c ↔ cells t j = c := by
  classical
  let f := fillBit T u cells
  let y := List.ofFn (fun i : Fin (extra A T) => f i.val)
  have yt : y.length = extra A T := List.length_ofFn
  have v (i : ℕ) (hi : i < extra A T) : tap (x++y) (x.length+i) = f i := by
    rw [tap_ok (by rw [List.length_append,yt];omega),peek_drop,peek,
      List.getElem?_eq_getElem (yt.symm ▸ hi)]
    simp [y]
  refine ⟨y,yt,fun t ht => ?_,?_⟩
  · rw [v t (by unfold extra;omega)]
    simp [f,fillBit,ht]
  intro t ht j hj c
  obtain ⟨l,b⟩ := address_bound ht hj c
  rw [lit,v _ b]
  simp only [f,fillBit,ite_eq_right (not_lt.mpr l),decide_eq_true_eq]
  constructor
  · rintro ⟨s,w,_,hw,h⟩
    obtain ⟨rfl,rfl,e⟩ := address_inj hj hw h
    exact e.symm
  · intro h
    exact ⟨t,j,ht,hj,by rw [h]⟩
end

section
namespace TM
variable {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : TM Q Γ)

/-- Only the real label is forced. Extra true cells may never erase
    a required cell or a rejecting label at the final head. -/
def startTest (n T j : ℕ) (a : Bits) :=
  lit a n T 0 j (M.start, if T ≤ j ∧ j-T < n then M.input (tap a (j-T)) else M.blank)

def stepTest (n T t j : ℕ) (a : Bits) :=
  t < j ∧ t+j < 2*T →
  ∀ (c z : Q × Γ) (b : Bool),
    lit a n T t T c → tap a (n+t) = b → lit a n T t (M.prev c b j) z →
    lit a n T (t+1) j (M.target c z b T j)

def verify (n T : ℕ) (a : Bits) :=
  (∀ j < span T, M.startTest n T j a) ∧
  (∀ t < T, ∀ j < span T, M.stepTest n T t j a) ∧
  (∀ c : Q × Γ, lit a n T T T c → M.done c.1 = true)

theorem start_eq (x y : Bits) (T j : ℕ) (u : ℕ → Bool) :
    M.startTest x.length T j (x++y) ↔
      lit (x++y) x.length T 0 j (M.cell x u T 0 j) := by
  rw [initial_cell,startTest,first]
  by_cases h : T ≤ j ∧ j-T < x.length
  · simp only [ite_eq_left h,tap_ok (show j-T < (x++y).length by rw [List.length_append];omega),
      peek_base h.2]
  · simp only [ite_eq_right h]

theorem verify_iff (x : Bits) (T : ℕ) :
    M.accepts x T ↔ ∃ y : Bits, y.length = extra (Q × Γ) T ∧ M.verify x.length T (x++y) := by
  have mid : T < span T := by unfold span;omega
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨y,hy,s,g⟩ := fill_ok x T u (M.cell x u T)
    refine ⟨y,hy,?_,?_,?_⟩
    · intro j hj
      rw [M.start_eq x y T j u]
      exact (g 0 (by omega) j hj _).mpr rfl
    · intro t ht j hj h c z b hc hb hz
      rw [s t ht] at hb
      subst b
      have he := (g t ht.le T mid _).mp hc
      subst c
      have r := M.previous_bounds (M.cell x u T t T) (u t) j t T h.1 h.2
      have eh := (g t ht.le _ (by unfold span;omega) _).mp hz
      subst z
      exact (g (t+1) ht j hj _).mpr (M.cell_step x u T t j (by omega))
    · intro c hc
      rw [← (g T le_rfl T mid _).mp hc];exact hu
  · rintro ⟨y,_,f,s,z⟩
    let u := fun t => tap (x++y) (x.length+t)
    have step (t : ℕ) (ht : t ≤ T) (j : ℕ) (hl : t ≤ j) (hj : t+j ≤ 2*T) :
        lit (x++y) x.length T t j (M.cell x u T t j) := by
      induction t generalizing j with
      | zero => exact (M.start_eq x y T j u).mp (f _ (by unfold span;omega))
      | succ t ih =>
        let c := M.cell x u T t T
        have h := M.previous_bounds c (u t) j t T (by omega) (by omega)
        rw [M.cell_step x u T t j (by omega)]
        exact s t ht j (by unfold span;omega) ⟨hl,by omega⟩ c _ (u t)
          (ih (by omega) T (by omega) (by omega)) rfl (ih (by omega) _ h.1 h.2)
    exact ⟨u,z _ (step T le_rfl T le_rfl (by omega))⟩
end TM
end

section
variable {ι A : Type} [Fintype A] {e : Env ι} {n T j t : ι → ℕ}

theorem Test.atBit (a : Ready e n) (b : Bool) :
    Test e (fun i y => tap y (n i) = b) :=
  (Test.literal e _ a b).change fun _ _ h => by rw [tap,h]

theorem testLit (a : Ready e n) (h : Ready e T) (g : Ready e t) (k : Ready e j)
    (c : A) : Test e (fun i y => lit y (n i) (T i) (t i) (j i) c) := by
  have b : Ready e (fun i => span (T i)) := (((h.konst (.nat 2)).times h).inc 1)
  have f := (g.times b).plus k
  have v := (f.times (h.konst (.nat (Fintype.card A)))).inc (Fintype.equivFin A c).val
  exact Test.atBit (a.plus (h.plus v)) true

theorem pickFast (d : Move) (h : Ready e j) :
    Ready e (fun i => d.pick (j i)) := by
  cases d
  · exact h.dec 1
  · exact h
  · exact h.inc 1

namespace TM
variable {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : TM Q Γ)

theorem initial_fast (a : Ready e n) (h : Ready e T) (k : Ready e j) :
    Test e (fun i => M.startTest (n i) (T i) (j i)) := by
  have d := k.minus h
  have gate := (h.leN k).flag_and (d.lt a)
  have lit₀ (c : Γ) := testLit a h (t:=fun _ => 0) (a.konst (.nat 0)) k (M.start,c)
  have b := Test.atBit d true
  have read := (b.imp (lit₀ (M.input true))).conj (b.neg.imp (lit₀ (M.input false)))
  apply (Test.cond gate read (lit₀ M.blank)).change
  intro i y _
  simp only [startTest,decide_eq_true_eq]
  cases tap y (j i - T i) <;> split <;> simp

theorem output_fast (a : Ready e n) (h : Ready e T) :
    Test e (fun i y => ∀ c : Q × Γ, lit y (n i) (T i) (T i) (T i) c → M.done c.1 = true) := by
  apply Test.every
  intro c
  exact (testLit a h h h c).imp (Test.constant e _)

theorem target_fast (a : Ready e n) (h : Ready e T) (g : Ready e t) (k : Ready e j)
    (c z : Q × Γ) (b : Bool) :
    Test e (fun i y => lit y (n i) (T i) (t i+1) (j i) (M.target c z b (T i) (j i))) := by
  have l := testLit (A:=Q × Γ) a h (t:=fun i => t i+1) (g.inc 1) k
  let d := M.command c b
  have m := (pickFast d.2.2 k).same h
  apply (Test.cond m (l (d.1,d.2.1)) (l (d.1,z.2))).change
  intro i y _
  simp only [target,d,decide_eq_true_eq]
  split <;> rfl

theorem step_fast (a : Ready e n) (h : Ready e T) (g : Ready e t) (k : Ready e j) :
    Test e (fun i => M.stepTest (n i) (T i) (t i) (j i)) := by
  have active := (g.lt k).flag_and ((g.plus k).lt ((h.konst (.nat 2)).times h))
  have s : Test e (fun i _ => t i < j i ∧ t i+j i < 2*T i) :=
    (Test.host active).change (fun _ _ _ => by simp)
  apply s.imp
  apply Test.every
  intro c
  apply Test.every
  intro z
  apply Test.every
  intro b
  apply (testLit a h g h c).imp
  apply (Test.atBit (a.plus g) b).imp
  apply (testLit a h g (pickFast (M.command c b).2.2 k) z).imp
  exact M.target_fast a h g k c z b
end TM
end

section
theorem TM.fast_verify {ι Q Γ : Type} [Fintype Q] [Fintype Γ] {e : Env ι}
    {n T : ι → ℕ} (M : TM Q Γ) (a : Ready e n) (h : Ready e T) :
    Test e (fun i => M.verify (n i) (T i)) := by
  have z : Ready e (fun i => span (T i)) := (((h.konst (.nat 2)).times h).inc 1)
  have r := index_old h z
  unfold verify
  apply Test.conj
  · exact Test.range (e:=e) (fun i j => M.startTest (n i) (T i) j) z
      (M.initial_fast (index_old z a) (index_old z h) (index_now z))
  apply Test.conj
  · refine Test.range (e:=e)
      (fun i t y => ∀ j < span (T i), M.stepTest (n i) (T i) t j y) h ?_
    exact Test.range (e:=e.extend h)
      (fun u j => M.stepTest (n u.1) (T u.1) u.2.val j) r
      (M.step_fast (index_old r (index_old h a)) (index_old r (index_old h h))
        (index_old r (index_now h)) (index_now r))
  exact M.output_fast a h

theorem clock_fast (p : Cap) : Fast id W.nat (fun i => .nat (p.atN i)) := by
  have h : Fast (id : ℕ → ℕ) W.nat W.nat := Fast.input ((Poly.base id).nat)
  induction p with
  | c n => exact h.konst (.nat n)
  | X => exact h
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.times b

theorem extra_fast (A : Type) [Fintype A] (p : Cap) :
    Fast id W.nat (fun i => .nat (extra A (p.atN i))) := by
  have h := clock_fast p
  have z := ((h.konst (.nat 2)).times h).inc 1
  exact (h.plus (((h.inc 1).times z).times (h.konst (.nat (Fintype.card A))))).inc 1

theorem uniform_of_tape {L : Bits → Prop} (h : InTapeNP L) : InNP L := by
  obtain ⟨q,a,M,p,h⟩ := h
  let r := fun i => extra (Fin q × Fin a) (p.atN i)
  have hy (i : ℕ) : 0 < i+r i := by unfold r extra; omega
  have v := extra_fast (Fin q × Fin a) p
  refine byTests L (fun i => M.verify i (p.atN i)) r hy v ?_
    (fun s => (h s).trans (M.verify_iff s _))
  exact M.fast_verify (e:=gateEnv r hy v) (n:=id) (T:=p.atN)
    (Fast.input v.cap_in) (clock_fast p)
end

section
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge AuditQ20.Representation

/-- The input language is specified directly by the transitions of a
    polynomially clocked binary-branching nondeterministic Turing machine.
    All three output encodings carry the threshold. -/
def TapeStrong (k : ℕ) : Prop :=
  ∀ L, InTapeNP L → ∃ (a : Bits → Instance k)
      (V : Bits → List (ZV (3+k))) (H : Bits → List (ZV (3+k+1))),
    Solves L a ∧
    (∀ s, CorrectV (a s).points.toFinset (V s) ∧ CorrectH (a s).points.toFinset (H s)) ∧
    Fast List.length inbox (fun s => (a s).word) ∧
    Fast List.length inbox (fun s => packet (a s).limit (V s)) ∧
    Fast List.length inbox (fun s => packet (a s).limit (H s))

theorem strong_from_tapes (k : ℕ) : TapeStrong k :=
  fun L h => strong_all k L (uniform_of_tape h)

theorem journal_from_tapes : TapeStrong 0 := strong_from_tapes 0
end

end AuditQ20.Tape
end



#print axioms AuditQ20.Tape.run_app
#print axioms AuditQ20.Tape.valid_app
#print axioms AuditQ20.Tape.run_head
#print axioms AuditQ20.Tape.peek_base
#print axioms AuditQ20.Tape.peek_drop
#print axioms AuditQ20.Tape.show_append
#print axioms AuditQ20.Tape.show_len
#print axioms AuditQ20.Tape.show_size
#print axioms AuditQ20.Tape.emit_spec
#print axioms AuditQ20.Tape.Checks.congr
#print axioms AuditQ20.Tape.check_bit
#print axioms AuditQ20.Tape.Checks.neg
#print axioms AuditQ20.Tape.Checks.conj
#print axioms AuditQ20.Tape.check_true
#print axioms AuditQ20.Tape.Test.change
#print axioms AuditQ20.Tape.Test.read
#print axioms AuditQ20.Tape.Test.truth
#print axioms AuditQ20.Tape.Test.neg
#print axioms AuditQ20.Tape.show_tandem
#print axioms AuditQ20.Tape.Test.conj
#print axioms AuditQ20.Tape.Test.disj
#print axioms AuditQ20.Tape.Test.imp
#print axioms AuditQ20.Tape.Test.iff
#print axioms AuditQ20.Tape.Test.cond
#print axioms AuditQ20.Tape.Test.host
#print axioms AuditQ20.Tape.Test.every
#print axioms AuditQ20.Tape.series_ok
#print axioms AuditQ20.Tape.series_len
#print axioms AuditQ20.Tape.series_size
#print axioms AuditQ20.Tape.Test.range
#print axioms AuditQ20.Tape.index_old
#print axioms AuditQ20.Tape.index_now
#print axioms AuditQ20.Tape.Test.literal
#print axioms AuditQ20.Tape.Test.constant
#print axioms AuditQ20.Tape.byTests
#print axioms AuditQ20.Tape.TM.initial_cell
#print axioms AuditQ20.Tape.TM.previous_bounds
#print axioms AuditQ20.Tape.TM.cell_step
#print axioms AuditQ20.Tape.tap_ok
#print axioms AuditQ20.Tape.address_bound
#print axioms AuditQ20.Tape.radix
#print axioms AuditQ20.Tape.address_inj
#print axioms AuditQ20.Tape.fill_ok
#print axioms AuditQ20.Tape.TM.start_eq
#print axioms AuditQ20.Tape.TM.verify_iff
#print axioms AuditQ20.Tape.Test.atBit
#print axioms AuditQ20.Tape.testLit
#print axioms AuditQ20.Tape.pickFast
#print axioms AuditQ20.Tape.TM.initial_fast
#print axioms AuditQ20.Tape.TM.output_fast
#print axioms AuditQ20.Tape.TM.target_fast
#print axioms AuditQ20.Tape.TM.step_fast
#print axioms AuditQ20.Tape.TM.fast_verify
#print axioms AuditQ20.Tape.clock_fast
#print axioms AuditQ20.Tape.extra_fast
#print axioms AuditQ20.Tape.uniform_of_tape
#print axioms AuditQ20.Tape.strong_from_tapes
#print axioms AuditQ20.Tape.journal_from_tapes
