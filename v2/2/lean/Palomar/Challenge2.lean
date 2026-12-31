module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Lean.Data.Json

@[expose] public section

/-!
# Paper 2: the checker is sound for the bytes it reads

The compared theorems speak about the executable `UV.automatic`, so its whole program is part of the
statement: JSON reader, certificate checkers, verdicts. Every definition is copied from the Solution.
Read `Problem`, `Answer`, `Meaning`, `AllSafe` and `Failure` first, then the last two theorems.
-/

set_option Elab.async false -- as in the Solution: numbering of auxiliary definitions

section
namespace Paths
variable {X A : Type*}
/-- The state reached from `x` along the word `w`. -/ def walk (step : A → X → X) (x : X) (w : List A) : X :=
  w.foldl (fun y a => step a y) x
/-- `safe` holds after every finite word. -/ def Always (step : A → X → X) (safe : X → Prop) (x : X) :=
  ∀ w, safe (walk step x w)
/-- `safe` holds after every word of length at most `D`. -/ def Through (step : A → X → X) (safe : X → Prop) (D : ℕ) (x : X) :=
  ∀ w : List A, w.length ≤ D → safe (walk step x w)
/-- Permanent safety is preserved along words. -/ lemma always_walk {step : A → X → X} {safe : X → Prop} {x : X}
    (hx : Always step safe x) (w : List A) : Always step safe (walk step x w) := by sorry
/-- An invariant that implies `safe` gives permanent safety. -/ theorem induction_bound {step : A → X → X} {safe inv : X → Prop} (out : ∀ x, inv x → safe x)
    (next : ∀ a x, inv x → inv (step a x)) {x : X} (hx : inv x) : Always step safe x := by sorry
/-- Repeating a word that adds `r` to `u` forces `0 ≤ r`. -/ theorem jordan_ray_necessary {step : A → X → X} {safe : X → Prop} {u r : X → ℝ} (w : List A)
    (hu : ∀ x, Always step safe x → 0 ≤ u x) (hstep_u : ∀ x, u (walk step x w) = u x + r x)
    (hstep_r : ∀ x, r (walk step x w) = r x) {x : X} (hx : Always step safe x) : 0 ≤ r x := by sorry
/-- Repeating a word with dominant eigenvalue `lam` forces the leading part `r` of `u` to be nonnegative. -/ theorem dominant_eigenray_necessary {step : A → X → X} {safe : X → Prop} {u r e : X → ℝ} {lam mu : ℝ} (w : List A)
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu : mu < lam) (hu : ∀ x, Always step safe x → 0 ≤ u x)
    (hdec : ∀ x, u x = r x + e x) (hstep_r : ∀ x, r (walk step x w) = lam * r x)
    (hstep_e : ∀ x, |e (walk step x w)| ≤ mu * |e x|) {x : X} (hx : Always step safe x) : 0 ≤ r x := by sorry
end Paths
end

namespace UV
open Filter Topology Finset
variable {n m : ℕ}
section
/-- Rational row vectors. -/ abbrev Row (n : ℕ) := Fin n → ℚ
/-- Square rational matrices, by rows. -/ abbrev Mat (n : ℕ) := Fin n → Row n
/-- Real states. -/ abbrev X (n : ℕ) := Fin n → ℝ
/-- Exact dot product. -/ def dot (a b : Row n) : ℚ := ∑ i, a i * b i
/-- A rational state as a real state. -/ noncomputable def emb (a : Row n) : X n := fun i => a i
/-- The linear form `a` at a real state. -/ noncomputable def ev (a : Row n) (x : X n) : ℝ := ∑ i, (a i:ℝ)*x i
/-- Matrix times a rational state. -/ def act (A : Mat n) (b : Row n) : Row n := fun i => dot (A i) b
/-- One step `x ↦ A x`. -/ noncomputable def step (A : Mat n) (x : X n) : X n := fun i => ev (A i) x
/-- Row times matrix. -/ def extR (a : Row n) (A : Mat n) : Row n := fun j => ∑ i, a i * A i j
/-- The row `a` pulled back along the word `w`. -/ def pull (A : Fin m → Mat n) (a : Row n) (w : List (Fin m)) :=
  w.foldr (fun j b => extR b (A j)) a
/-- `ev` agrees with `dot` on rational states. -/ @[simp] theorem ev_emb (a b : Row n) : ev a (emb b) = (dot a b : ℝ) := by sorry
/-- Additivity of `ev`. -/ theorem ev_add (a b : Row n) (x : X n) : ev (a+b) x = ev a x + ev b x := by sorry
/-- Homogeneity of `ev`. -/ theorem ev_sc (q : ℚ) (a : Row n) (x : X n) : ev (q • a) x = (q:ℝ) * ev a x := by sorry
/-- `pull` computes the output after a word. -/ theorem ev_pull (A : Fin m → Mat n) (a : Row n) (w : List (Fin m)) (x : X n) :
    ev (pull A a w) x = ev a (Paths.walk (step ∘ A) x w) := by sorry
/-- All outputs are nonnegative. -/ def Safe (g : List (Row n)) (x : X n) := ∀ a ∈ g, 0 ≤ ev a x
/-- All outputs stay nonnegative along every finite word. -/ def Good (A : Fin m → Mat n) (g : List (Row n)) (x : X n) :=
    Paths.Always (step ∘ A) (Safe g) x
variable (A : Fin m → Mat n) (g : List (Row n))
/-- `r` is nonnegative on every good state. -/ def Needed (r : Row n) := ∀ x, Good A g x → 0 ≤ ev r x
/-- A row together with a proof that it is needed. -/ abbrev Proven := {r : Row n // Needed A g r}
/-- Pullbacks of outputs are needed. -/ theorem from_word {a : Row n} (ha : a ∈ g) (w : List (Fin m)) : Needed A g (pull A a w) := by sorry
/-- Needed rows are closed under one more step. -/ theorem from_step {a : Row n} (ha : Needed A g a) (j : Fin m) : Needed A g (extR a (A j)) := by sorry
end
section
variable {m n : ℕ}
/-- Exact test of finitely many inequalities. -/ def fitsAll (v : List (Row n)) (x : Row n) : Bool := v.all fun r => decide (0 ≤ dot r x)
/-- Correctness of `fitsAll`. -/ theorem fitsAll_ok (v : List (Row n)) (x : Row n) : fitsAll v x = true ↔ Safe v (emb x) := by sorry
/-- Linear combination of rows. -/ def combo : List (Row n) → List ℚ → Row n
  | r::rs,a::as => a • r + combo rs as
  | _,_ => 0
/-- `r` is a nonnegative combination of `R` with coefficients `a`. -/ def covers (R : List (Row n)) (a : List ℚ) (r : Row n) : Prop :=
  r = combo R a ∧ ∀ v ∈ a, 0 ≤ v
/-- `R` covers the outputs and is closed under every step. -/ def closed (A : Fin m → Mat n) (g R : List (Row n)) (out : Row n → List ℚ)
    (arcs : Row n → Fin m → List ℚ) :=
  (∀ a ∈ g, covers R (out a) a) ∧ (∀ r ∈ R, ∀ j, covers R (arcs r j) (extR r (A j)))
/-- A closed set of rows gives permanent safety. -/ theorem closed_ok {A : Fin m → Mat n} {g R : List (Row n)} {out arcs}
    (h : closed A g R out arcs) (x : X n) (hx : Safe R x) : Good A g x := by sorry
/-- `closed` is decided by exact arithmetic. -/ instance instDecidableClosed (A : Fin m → Mat n) (g R : List (Row n)) (out : Row n → List ℚ)
    (arcs : Row n → Fin m → List ℚ) : Decidable (closed A g R out arcs) := by
  unfold closed covers
  infer_instance
/-- Table lookup by key. -/ def tab {α β : Type} [BEq α] [Inhabited β] (g : List α) (z : List β) (a : α) : β :=
  z[g.idxOf a]?.getD default
end
/-- JSON values; numbers with a fraction or an exponent are kept only as `decimal`. -/ inductive J where
  | null | flag (b : Bool) | int (a : ℤ) | decimal | str (s : String)
  | arr (l : List J) | obj (l : List (String × J))
/-- Character lists. -/ abbrev Chars := List Char
/-- Drops leading JSON white space. -/ def trimWS (s : Chars) := s.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
/-- Value of a hexadecimal digit. -/ def hexVal (c : Char) : Option ℕ := do
  if c.isDigit then return c.toNat - 48
  if 'a' ≤ c && c ≤ 'f' then return c.toNat - 87
  if 'A' ≤ c && c ≤ 'F' then return c.toNat - 55
  none
/-- Reads the rest of a JSON string. -/ def quoted : Chars → Chars → Option (String × Chars)
  | [], _ => none
  | '"'::xs, acc => some (String.ofList acc.reverse, xs)
  | '\\'::'u'::a::b::c::d::xs, acc => do
    let v := ((← hexVal a) * 16 + (← hexVal b))*256 + (← hexVal c)*16 + (← hexVal d)
    guard (v < 55296 || 57343 < v)
    quoted xs (Char.ofNat v :: acc)
  | '\\'::c::xs, acc => do
    let v ← match c with
      | '"' | '\\' | '/' => some c
      | 'b' => some (Char.ofNat 8)
      | 'f' => some (Char.ofNat 12)
      | 't' => some '\t'
      | 'r' => some '\r'
      | 'n' => some '\n'
      | _ => none
    quoted xs (v::acc)
  | c::xs, acc => do
    guard (c != '\\' && 32 ≤ c.toNat)
    quoted xs (c::acc)
/-- Reads a JSON number. -/ def number (cs : Chars) : Option (J × Chars) := do
  let neg := cs.head? == some '-'
  let tail := if neg then cs.tail else cs
  let ds := tail.takeWhile Char.isDigit
  guard (0 < ds.length && ds.length ≤ 320)
  guard (ds.length == 1 || ds.head? != some '0')
  let k ← (String.ofList ds).toNat?
  let mut rest := tail.drop ds.length
  let mut integral := true
  if rest.head? == some '.' then
    integral := false
    guard (rest.tail.head?.any Char.isDigit)
    rest := rest.tail.dropWhile Char.isDigit
  if rest.head? == some 'e' || rest.head? == some 'E' then
    integral := false
    rest := rest.tail
    if rest.head? == some '+' || rest.head? == some '-' then rest := rest.tail
    guard (rest.head?.any Char.isDigit)
    rest := rest.dropWhile Char.isDigit
  return (if integral then J.int (if neg then -(k:ℤ) else k) else J.decimal, rest)
/-- Parsers for one JSON value. -/ abbrev ParseV := Chars → Option (J × Chars)
/-- Reads the rest of an array. -/ def arrayTail (parse : ParseV) : ℕ → List J → ParseV
  | 0, _, _ => none
  | n+1, acc, cs => do
    let (v,xs) ← parse cs
    match trimWS xs with
    | ']'::t => return (.arr (v::acc).reverse,t)
    | ','::t => arrayTail parse n (v::acc) t
    | _ => none
/-- Reads the rest of an object; a repeated key is rejected. -/ def objectTail (parse : ParseV) : ℕ → List (String × J) → ParseV
  | 0, _, _ => none
  | n+1, acc, cs => do
    let '"'::tail := trimWS cs | none
    let (k,xs) ← quoted tail []
    guard (!acc.any (fun a => a.1 == k))
    let ':'::ys := trimWS xs | none
    let (v,zs) ← parse ys
    match trimWS zs with
    | '}'::t => return (.obj ((k,v)::acc).reverse,t)
    | ','::t => objectTail parse n ((k,v)::acc) t
    | _ => none
/-- Reads one JSON value, up to a nesting depth. -/ def parseV : ℕ → ParseV
  | 0, _ => none
  | n+1, cs =>
    match trimWS cs with
    | 'n'::'u'::'l'::'l'::t => some (.null,t)
    | 't'::'r'::'u'::'e'::t => some (.flag true,t)
    | 'f'::'a'::'l'::'s'::'e'::t => some (.flag false,t)
    | '"'::t => (quoted t []).map (fun p => (.str p.1,p.2))
    | '['::t => match trimWS t with
      | ']'::ys => some (.arr [],ys)
      | ys => arrayTail (parseV n) 2048 [] ys
    | '{'::t => match trimWS t with
      | '}'::ys => some (.obj [],ys)
      | ys => objectTail (parseV n) 512 [] ys
    | ys => number ys
/-- Reads a whole JSON document of at most 2000000 bytes. -/ def parseDoc (s : String) : Option J := do
  guard (s.utf8ByteSize ≤ 2000000)
  let (v,r) ← parseV 64 s.toList
  guard (trimWS r).isEmpty
  return v
/-- The value of a key. -/ def field (o : J) (key : String) : Option J := do
  let .obj a := o | none
  (a.find? fun e => e.1 == key).map Prod.snd
/-- Whether a key is present. -/ def has (o : J) (key : String) := (field o key).isSome
/-- Whether all keys are among the allowed ones. -/ def keys (o : J) (allowed : List String) : Bool :=
  match o with
  | .obj a => a.all fun e => allowed.contains e.1
  | _ => false
/-- `keys`, allowing the common certificate fields as well. -/ def certKeys (o : J) (allowed : List String) :=
  keys o (["kind","elapsed_ms","stage","external_hint"] ++ allowed)
/-- The entries of an array. -/ def items : J → Option (List J)
  | .arr a => some a
  | _ => none
/-- The value of a string. -/ def string : J → Option String
  | .str s => some s
  | _ => none
/-- The value of a nonnegative integer. -/ def nat : J → Option ℕ
  | .int i => if i < 0 then none else some i.toNat
  | _ => none
/-- An index below `n`. -/ def idx (n : ℕ) (v : J) : Option (Fin n) := do
  let i ← nat v
  if h : i < n then some ⟨i,h⟩ else none
/-- Reads a rational number written as `p` or `p/q`. -/ def ratio (s : String) : Option ℚ := do
  let (neg,cs) := match s.toList with
    | '-'::t => (true,t)
    | '+'::t => (false,t)
    | t => (false,t)
  let (a,b) ← match (String.ofList cs).splitOn "/" with
    | [a] => some (a,"1")
    | [a,b] => some (a,b)
    | _ => none
  guard (a.length ≤ 320 && b.length ≤ 320)
  let m ← a.toNat?
  let n ← b.toNat?
  guard (0 < n && m < 2^1024 && n < 2^1024)
  return (if neg then -(m:ℚ) else m) / n
/-- Reads an exact rational number. -/ def num : J → Option ℚ
  | .int a => if a.natAbs < 2^1024 then some (a:ℚ) else none
  | .str s => ratio s
  | _ => none
/-- Reads a list of exactly `n` entries. -/ def fixed {α β : Type} (n : ℕ) (f : α → Option β) (l : List α) : Option (Fin n → β) := do
  let r ← l.mapM f
  if h : r.length = n then return fun i => r.get (i.cast h.symm)
  else none
/-- Reads a row vector. -/ def vec (n : ℕ) (v : J) : Option (Row n) := do fixed n num (← items v)
/-- Reads a square matrix. -/ def mat (n : ℕ) (v : J) : Option (Mat n) := do fixed n (vec n) (← items v)
/-- Reads a word of length at most 1024. -/ def word (m : ℕ) (v : J) : Option (List (Fin m)) := do
  let w ← items v
  guard (w.length ≤ 1024)
  w.mapM (idx m)
section
/-- The matrices of a switched linear system with `m` modes. -/ abbrev Steps (n m : ℕ) := Fin m → Mat n
/-- All words of length at most the given bound. -/ def words (m : ℕ) : ℕ → List (List (Fin m))
  | 0 => [[]]
  | k+1 => [] :: (List.finRange m).flatMap fun i => (words m k).map (i :: ·)
/-- Exact test of safety through depth `d`. -/ def throughF (A : Steps n m) (g : List (Row n)) (d : ℕ) (x : Row n) : Bool :=
  (words m d).all (fun w => (g.all (fun a => decide (0 ≤ dot (pull A a w) x))))
/-- Correctness of `throughF`. -/ theorem throughF_ok (A : Steps n m) (g : List (Row n)) (d : ℕ) (x : Row n) :
    throughF A g d x = true ↔ Paths.Through (step ∘ A) (Safe g) d (emb x) := by sorry
/-- For a homogenized affine system the last coordinate equals `1`. -/ def admissible (slice : Bool) (x : X n) : Prop :=
  slice = true → ∀ i : Fin n, i.val + 1 = n → x i = 1
/-- Some admissible state is safe through depth `d - 1` but not permanently. -/ def Sharp (A : Steps n m) (g : List (Row n)) (slice : Bool) (d : ℕ) :=
  ∃ x, admissible slice x ∧ Paths.Through (step ∘ A) (Safe g) (d-1) x ∧ ¬ Good A g x
/-- Safe through depth `d`, or permanently safe if no depth is given. -/ def Relevant (A : Steps n m) (g : List (Row n)) (d : Option ℕ) (x : X n) : Prop :=
  match d with
  | none => Good A g x
  | some k => Paths.Through (step ∘ A) (Safe g) k x
/-- An exact criterion: finitely many rows that characterize permanent safety, with a sufficient depth and its sharpness. -/ structure Criterion (A : Steps n m) (g : List (Row n)) (slice : Bool) where
  rows : List (Row n)
  depth : Option ℕ
  sharp : Bool
  exactTest : ∀ x, Good A g x ↔ Safe rows x
  complete : ∀ x, Relevant A g depth x → Good A g x
  minimal : sharp = true → ∃ d, depth = some d ∧ 0 < d ∧ Sharp A g slice d
variable {A : Steps n m} {g : List (Row n)} {sl : Bool}
/-- Permanent safety is equivalent to safety through the reported depth. -/ theorem Criterion.depth_iff (c : Criterion A g sl) {d : ℕ} (hd : c.depth = some d) (x : X n) :
    Good A g x ↔ Paths.Through (step ∘ A) (Safe g) d x := by sorry
/-- If the depth is reported sharp, no smaller depth suffices. -/ theorem Criterion.minimal_depth (c : Criterion A g sl) (hs : c.sharp = true) {d k : ℕ} (hd : c.depth = some d)
    (hc : ∀ x, admissible sl x → Paths.Through (step ∘ A) (Safe g) k x → Good A g x) : d ≤ k := by sorry
/-- `r` is nonnegative on every relevant state. -/ def Necessary (A : Steps n m) (g : List (Row n)) (d : Option ℕ) (r : Row n) :=
  ∀ x, Relevant A g d x → 0 ≤ ev r x
/-- Reads a row given by a word and an output. -/ def rowFromWord (A : Steps n m) (g : List (Row n)) (d : Option ℕ) (s : J) :
    Option {r : Row n // Necessary A g d r} := do
  guard (keys s ["word","output_index"])
  let i ← idx g.length ((field s "output_index").getD (.int 0))
  let w ← word m (← field s "word")
  if h : ∀ b ∈ d, w.length ≤ b then
    return ⟨pull A (g.get i) w, by
      intro x hx
      rw [ev_pull]
      cases d with
      | none => exact hx w _ (List.get_mem _ _)
      | some b => exact hx w (h _ rfl) _ (List.get_mem _ _)⟩
  else none
end
/-- Reads a list of `n` rationals. -/ def ratVec (n : ℕ) (v : J) : Option (List ℚ) := do
  let l ← items v
  guard (l.length == n)
  l.mapM num
/-- Reads a list with a prescribed number of entries. -/ def sized {α : Type} (i : ℕ) (f : J → Option α) (v : J) : Option (List α) := do
  let l ← items v
  guard (l.length == i)
  l.mapM f
/-- Checks a witness that the depth is sharp. -/ def checkSharp (A : Steps n m) (g : List (Row n)) (sl : Bool) (d : ℕ) (s : J) :
    Option {v : Bool // v = true → 0 < d ∧ Sharp A g sl d} := do
  if let .null := s then return ⟨false,by simp⟩
  guard (keys s ["depth_insufficient","witness_state","failing_word","output_index","value"])
  let prev ← nat (← field s "depth_insufficient")
  let x ← vec n (← field s "witness_state")
  let w ← word m (← field s "failing_word")
  let i ← idx g.length ((field s "output_index").getD (.int 0))
  let v ← num (← field s "value")
  guard (prev+1 == d && w.length == d && v == dot (pull A (g.get i) w) x)
  guard (d ≤ 20 && (m+1)^d ≤ 250000)
  if h : 0 < d ∧ (sl = true → ∀ j : Fin n, j.val+1 = n → x j = 1) ∧
      throughF A g (d-1) x = true ∧ dot (pull A (g.get i) w) x < 0 then
    return ⟨true,fun _ => ⟨h.1,emb x,by
      intro he j hj
      simp [emb,h.2.1 he j hj], (throughF_ok ..).mp h.2.2.1,by
      intro hall
      have he := hall w _ (List.get_mem _ i)
      rw [← ev_pull,ev_emb,Rat.cast_nonneg] at he
      exact (not_lt_of_ge he) h.2.2.2⟩⟩
  else none
/-- Checks a closed set of rows and returns the exact criterion. -/ def certifyClosure (A : Steps n m) (g : List (Row n)) (sl : Bool) (d : Option ℕ)
    (rows : List {r : Row n // Necessary A g d r})
    (s : J) (out : List (List ℚ)) : Option (Criterion A g sl) := do
  let R := rows.map Subtype.val
  guard (0 < R.length && R.length ≤ 512 && R.length*m*(max n R.length) ≤ 250000)
  let arcs ← sized R.length (fun v => do fixed m (ratVec R.length) (← items v))
    (← field s "coefficients")
  let z ← (show Option {v : Bool // v = true → ∃ k, d = some k ∧ 0 < k ∧ Sharp A g sl k} from
    match d with
    | none => some ⟨false,by simp⟩
    | some k => (checkSharp A g sl k ((field s "sharpness").getD .null)).map
        (fun b => ⟨b.val,fun t => ⟨k,rfl,b.property t⟩⟩))
  if h : closed A g R (tab g out) (tab R arcs) then
    have nec : ∀ x, Relevant A g d x → Safe R x := by
      intro x hx r hr
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
      exact b.property x hx
    return ⟨R,d,z.val,fun x => ⟨fun hx => nec x (by
      cases d with
      | none => exact hx
      | some k => exact fun w _ => hx w),closed_ok h x⟩,
      fun x hx => closed_ok h x (nec x hx),z.property⟩
  else none
/-- Checks a limit row obtained by repeating a word. -/ def ray (A : Steps n m) (g : List (Row n)) (li : List (Proven A g)) (s : J) :
    Option (Proven A g) := do
  let i ← idx li.length (← field s "source_row")
  let u := li.get i
  let w ← word m (← field s "word")
  let r ← vec n (← field s "row")
  guard (r ≠ 0)
  let kind ← string (← field s "type")
  if kind == "jordan" then
    guard (keys s ["type","word","source_row","row"])
    if h : pull A u.val w = u.val+r ∧ pull A r w = r then
      return ⟨r,fun _ hx => Paths.jordan_ray_necessary (u:=ev u.val) (r:=ev r) w
        u.property (fun x => by rw [← ev_pull,h.1,ev_add]) (fun x => by rw [← ev_pull,h.2]) hx⟩
    else none
  else
    guard (kind == "eigen" && keys s ["type","word","source_row","row","lambda","mu","residual"])
    let t ← num (← field s "lambda")
    let z ← num (← field s "mu")
    let a ← vec n (← field s "residual")
    if h : |z| < t ∧ u.val = r+a ∧ pull A r w = t • r ∧ pull A a w = z • a then
      return ⟨r,by
        intro x hx
        have ht : |(z:ℝ)| < (t:ℝ) := by exact_mod_cast h.1
        exact Paths.dominant_eigenray_necessary
          (lam:=(t:ℝ)) (mu:=|(z:ℝ)|) (u:=ev u.val) (r:=ev r) (e:=ev a) w
          ((abs_nonneg _).trans_lt ht) (abs_nonneg _) ht u.property
          (fun y => by rw [h.2.1,ev_add])
          (fun y => by rw [← ev_pull,h.2.2.1,ev_sc])
          (fun y => by rw [← ev_pull,h.2.2.2,ev_sc,abs_mul]) hx⟩
    else none
/-- Reads the rows given by words. -/ def entryRows (A : Steps n m) (g : List (Row n)) (d : Option ℕ) (s : J) :
    Option (List {r : Row n // Necessary A g d r}) := do
  let specs ← items (← field s "word_rows")
  guard (0 < specs.length && specs.length ≤ 512)
  let l ← specs.mapM (rowFromWord A g d)
  if let some k := d then
    let ws ← specs.mapM (fun z => do word m (← field z "word"))
    guard ((ws.map List.length).max? == some k)
  return l
/-- Checks the certificates `closed` and `closed_with_rays`. -/ def closeCase (A : Steps n m) (g : List (Row n)) (sl useRay : Bool) (c : J) :
    Option (Criterion A g sl) := do
  let ks := ["word_rows","rays","output_covers","coefficients"]
  guard (certKeys c (if useRay then ks else ks ++ ["depth","sharpness"]))
  let rays ← items ((field c "rays").getD (.arr []))
  if useRay then
    let init ← entryRows A g none c
    guard (0 < rays.length && init.length+rays.length ≤ 512)
    let rs ← rays.foldlM (fun l z => do return l ++ [← ray A g l z])
      (show List (Proven A g) from init)
    let out ← sized g.length (ratVec rs.length) (← field c "output_covers")
    certifyClosure A g sl none rs c out
  else
    guard rays.isEmpty
    let d ← nat (← field c "depth")
    let rs ← entryRows A g (some d) c
    let out ← sized g.length (ratVec rs.length) (← field c "output_covers")
    certifyClosure A g sl (some d) rs c out
/-- The top difference of a nonnegative polynomial sequence is nonnegative. -/ theorem difference_sign (u : ℕ → ℕ → ℝ) (d : ℕ) (hu : ∀ i < d, ∀ j, u i (j+1) = u i j + u (i+1) j)
    (ht : ∀ j, u d (j+1) = u d j) (h : ∀ j, 0 ≤ u 0 j) : 0 ≤ u d 0 := by sorry
/-- Checks a certificate from a chain of differences. -/ def jordan (A : Steps n m) (g : List (Row n)) (c : J) : Option (Proven A g) := do
  guard (certKeys c ["output_index","base_word","word","order","diff_chain","value"])
  let oi ← idx g.length ((field c "output_index").getD (.int 0))
  let k ← nat (← field c "order")
  guard (0 < k && k ≤ min n 16)
  let w ← word m (← field c "word")
  let b ← word m ((field c "base_word").getD (.arr []))
  let l ← sized (k+1) (vec n) (← field c "diff_chain")
  let r := fun j : ℕ => l[j]?.getD 0
  if h : r 0 = pull A (g.get oi) b ∧ pull A (r k) w = r k ∧
      ∀ i ∈ range k, pull A (r i) w = r i + r (i+1) then
    return ⟨r k,by
      intro x hx
      let y := fun j => (fun z => Paths.walk (step ∘ A) z w)^[j] x
      have he (j) : y (j+1) = Paths.walk (step ∘ A) (y j) w :=
        Function.iterate_succ_apply' _ j x
      have hy (j) : Good A g (y j) := by
        induction j with
        | zero => exact hx
        | succ j ih => rw [he];exact Paths.always_walk ih w
      refine difference_sign (fun i j => ev (r i) (y j)) k ?_ ?_ ?_
      · intro i hi j
        rw [he,← ev_pull,h.2.2 i (mem_range.mpr hi),ev_add]
      · intro j;rw [he,← ev_pull,h.2.1]
      · intro j;rw [h.1];exact from_word A g (List.get_mem ..) b _ (hy j)⟩
  else none
/-- A generalized eigenvector chain for the word `w` and the eigenvalue `q`. -/ def Chain (A : Steps n m) (w : List (Fin m)) (q : ℚ) (k : ℕ) (d : ℕ → Row n) :=
  ∀ l ∈ range (k+1), pull A (d l) w = q • ∑ i ∈ range (k+1), (i.choose l : ℚ) • d i
/-- `Chain` is decided by exact arithmetic. -/ instance instDecidableChain (A : Steps n m) (w : List (Fin m)) (q : ℚ) (k : ℕ) (d : ℕ → Row n) :
    Decidable (Chain A w q k d) := by unfold Chain;infer_instance
/-- The top row of a dominant chain is needed. -/ theorem limit_necessary {A : Steps n m} {g : List (Row n)} {a : Row n} (ha : a ∈ g)
    (b w : List (Fin m)) (t : ℚ) (ht : 0 < t) (k : ℕ) (D : ℕ → Row n)
    (l : ℕ) (u : ℕ → ℚ) (e : ℕ → ℕ) (E : ℕ → ℕ → Row n) (base : pull A a b = D 0 + ∑ j ∈ range l, E j 0)
    (top : Chain A w t k D) (rest : ∀ j ∈ range l, Chain A w (u j) (e j) (E j))
    (dom : ∀ j ∈ range l, |u j| < t) : Needed A g (D k) := by sorry
/-- Reads a chain of rows. -/ def readChain (n : ℕ) (s : J) : Option (List (Row n)) := do
  let l ← items s
  guard (0 < l.length && l.length ≤ 512)
  l.mapM (vec n)
/-- Reads a dominated chain with its eigenvalue. -/ def readTail (n : ℕ) (s : J) : Option (ℚ × List (Row n)) := do
  guard (keys s ["mu","chain"])
  return (← num (← field s "mu"), ← readChain n (← field s "chain"))
/-- List lookup with default `0`. -/ def seqAt (l : List (Row n)) (i : ℕ) := l[i]?.getD 0
/-- Checks a limit row from a dominant chain. -/ def limitRow (A : Steps n m) (a : Row n) (s : J) : Option (Proven A [a]) := do
  guard (keys s ["base","power","rho","top","rest"])
  let b ← word m (← field s "base")
  let w ← word m (← field s "power")
  guard (!w.isEmpty)
  let t ← num (← field s "rho")
  let top ← readChain n (← field s "top")
  let rs ← items (← field s "rest")
  guard (rs.length ≤ 512)
  let l ← rs.mapM (readTail n)
  guard ((top.length^2 + (l.map (fun z => z.2.length^2)).sum) * (n*n + w.length*n) ≤ 250000)
  let k := top.length-1
  let D := seqAt top
  let u := fun j : ℕ => (l[j]?.getD (0,[])).1
  let tails := fun j : ℕ => (l[j]?.getD (0,[])).2
  let e := fun j => (tails j).length - 1
  let E := fun j => seqAt (tails j)
  if h : 0 < t ∧ pull A a b = D 0 + ∑ j ∈ range l.length, E j 0 ∧
      Chain A w t k D ∧ (∀ j ∈ range l.length, Chain A w (u j) (e j) (E j)) ∧
      ∀ j ∈ range l.length, |u j| < t then
    return ⟨D k,limit_necessary (a:=a) (by simp) b w t h.1 k D l.length u e E
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  else none
/-- Derives one more needed row. -/ def derive (A : Steps n m) (a : Row n) (l : List (Proven A [a])) (s : J) :
    Option (Proven A [a]) := do
  if keys s ["word"] then
    let w ← word m (← field s "word")
    return ⟨pull A a w,from_word A [a] (by simp) w⟩
  else if keys s ["limit"] then
    limitRow A a (← field s "limit")
  else
    guard (keys s ["image"])
    let [i,j] ← items (← field s "image") | none
    let r := l.get (← idx l.length i)
    let k ← idx m j
    return ⟨extR r.val (A k),from_step A [a] r.property k⟩
/-- Checks the certificate `limit_closed`. -/ def limitCase (A : Steps n m) (a : Row n) (c : J) :
    Option (Criterion A [a] false) := do
  guard (certKeys c ["rows","coefficients"])
  let s :: tail ← items (← field c "rows") | none
  guard (tail.length < 512 && keys s ["word"])
  guard (← items (← field s "word")).isEmpty
  let seed : Proven A [a] := ⟨a,from_word A [a] (a:=a) (by simp) []⟩
  let l ← tail.foldlM (fun li z => do return li ++ [← derive A a li z]) [seed]
  certifyClosure A [a] false none l c [1 :: List.replicate tail.length 0]
/-- Checks the certificate `limit_witness`. -/ def limitCounter (A : Steps n m) (a : Row n) (c : J) :
    Option (Proven A [a]) := do
  guard (certKeys c ["base","power","count","after"])
  let b ← word m (← field c "base")
  let w ← word m (← field c "power")
  let k ← nat (← field c "count")
  let z ← word m (← field c "after")
  guard ((k == 0 || !w.isEmpty) && k*w.length + b.length + z.length ≤ 8192)
  let h := z.reverse ++ (List.replicate k w).flatten ++ b
  return ⟨pull A a h,from_word A _ (by simp) h⟩
section
/-- Checks the other refutation certificates. -/ def counter (A : Steps n m) (g : List (Row n)) (k : String) (c : J) : Option (Proven A g) := do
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
/-- A needed row that is negative at `x` refutes safety at `x`. -/ theorem refutes {A : Steps n m} {g : List (Row n)} {x : Row n}
    (r : Proven A g) (h : dot r.val x < 0) : ¬ Good A g (emb x) := by sorry
/-- Certificate data for a system with one mode, three states and a dominated complex eigenvalue pair. -/ structure Hybrid (A : Steps n m) (g : Row n) where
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
/-- Reads and checks `Hybrid` data. -/ def hybrid (A : Steps n m) (g : Row n) (z : J) : Option (Hybrid A g) := do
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
/-- The quadratic energy of the dominated pair. -/ noncomputable def Hybrid.energy (x : X n) : ℝ :=
  b.c * (ev b.v x ^ 2 - b.s * ev b.v x * ev b.u x + b.p * ev b.u x ^ 2)
/-- The sufficient cone. -/ def Hybrid.cone (x : X n) := 0 ≤ ev b.r x ∧ b.energy x ≤ ev b.r x ^ 2
/-- The dominant row is needed. -/ theorem Hybrid.required : Needed A [g] b.r := by sorry
/-- States in the cone are permanently safe. -/ theorem Hybrid.suffices_at (x : X n) (h : b.cone x) : Good A [g] x := by sorry
/-- Exact test of the cone at a rational state. -/ def Hybrid.enters (y : Row n) :=
  0 ≤ dot b.r y ∧
    b.c * (dot b.v y ^ 2 - b.s * dot b.v y * dot b.u y + b.p * dot b.u y ^ 2) ≤ dot b.r y ^ 2
/-- `enters` is decided by exact arithmetic. -/ instance instDecidableEnters (y : Row n) : Decidable (b.enters y) := by unfold Hybrid.enters;infer_instance
/-- Safe outputs for `k` steps and then entry into the cone. -/ def Hybrid.run (b : Hybrid A g) : ℕ → Row n → Bool
  | 0,y => decide (b.enters y)
  | k+1,y => decide (0 ≤ dot g y) && b.run k (act (A b.j) y)
/-- A successful run proves permanent safety. -/ theorem Hybrid.run_ok (eq : ∀ i, i = b.j) (k : ℕ) (y : Row n) (hr : b.run k y = true) : Good A [g] (emb y) := by sorry
end
/-- The quadratic form of `P` at a rational state. -/ def qe (P : Mat n) (y : Row n) := ∑ i, y i * dot (P i) y
/-- The quadratic form of `P` at a real state. -/ noncomputable def form (P : Mat n) (x : X n) : ℝ := ∑ i, x i * ev (P i) x
/-- `form` agrees with `qe` on rational states. -/ theorem form_rat (P : Mat n) (y : Row n) : form P (emb y) = (qe P y:ℝ) := by sorry
/-- `form` of a difference. -/ theorem form_sub (P Q : Mat n) (x : X n) : form (P-Q) x = form P x - form Q x := by sorry
/-- `form` of a multiple. -/ theorem form_sc (a : ℚ) (P : Mat n) (x : X n) : form (a • P) x = a * form P x := by sorry
/-- The matrix of `x ↦ form P (A x)`. -/ def conjM (A P : Mat n) : Mat n := fun i => ∑ j, A j i • extR (P j) A
/-- `conjM` pulls a quadratic form back along a step. -/ theorem form_conj (A P : Mat n) (x : X n) : form (conjM A P) x = form P (step A x) := by sorry
/-- A weighted square of an affine form. -/ abbrev Term (d : ℕ) := {w : ℚ // 0 ≤ w} × Row d × ℚ
/-- The quadratic part of a sum of terms. -/ def gram (l : List (Term n)) : Mat n := l.foldr
  (fun z G => (fun i => (z.1.val * z.2.1 i) • z.2.1) + G) 0
/-- The linear part of a sum of terms. -/ def lin (l : List (Term n)) : Row n := l.foldr
  (fun z g => (2 * z.1.val * z.2.2) • z.2.1 + g) 0
/-- The constant part of a sum of terms. -/ def cst (l : List (Term n)) : ℚ := l.foldr (fun z a => z.1.val * z.2.2^2 + a) 0
/-- The quadratic part is nonnegative. -/ theorem gram_pos (l : List (Term n)) (x : X n) : 0 ≤ form (gram l) x := by sorry
/-- Reads one weighted square. -/ def readTerm (n : ℕ) (shift : Bool) (z : J) : Option (Term n) := do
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
/-- Reads a list of weighted squares. -/ def readTerms (n : ℕ) (shift : Bool) (z : J) : Option (List (Term n)) := do
  let l ← items z
  guard (l.length ≤ 512 && l.length * n*n ≤ 250000)
  l.mapM (readTerm n shift)
/-- States with `P` keep `g` along every word. -/ def Invariant (A : Steps n m) (P : X n → Prop) (g : X n → Prop) :=
  ∀ x, P x → Paths.Always (step ∘ A) g x
/-- The quadratic output is nonnegative. -/ def Quad (P : Mat n) (x : X n) := 0 ≤ form P x
/-- The affine output is nonnegative. -/ def Offset (g : Row n) (b : ℚ) (x : X n) := 0 ≤ ev g x + b
/-- The sublevel set `form P x ≤ r`. -/ def Inside (P : Mat n) (r : ℚ) (x : X n) := form P x ≤ r
/-- An invariant ellipsoid on which the affine output is nonnegative. -/ structure Ellip (A : Steps n m) (g : Row n) (b : ℚ) where
  P : Mat n
  r : ℚ
  pos : 0 < r
  psd : ∀ x, 0 ≤ form P x
  ok : Invariant A (Inside P r) (Offset g b)
/-- The output inequality holds on the ellipsoid. -/ theorem output_safe (P : Mat n) (g : Row n) (b r t s : ℚ) (l : List (Term n))
    (ht : 0 < t) (hs : 0 ≤ s) (hP : gram l = t • P) (hg : lin l = g)
    (hb : s + cst l = b - t*r) (x : X n) (hx : Inside P r x) : Offset g b x := by sorry
/-- Checks an ellipsoid certificate. -/ def ellipsoid (A : Steps n m) (g : Row n) (b : ℚ) (c : J) : Option (Ellip A g b) := do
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
/-- Checks a certificate that the cone `Quad Q` is invariant. -/ def quadratic (A : Steps n m) (Q : Mat n) (c : J) :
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
/-- Exponents of a monomial in three variables. -/ abbrev Key := ℕ × ℕ × ℕ
/-- Polynomials in three variables, as lists of terms. -/ abbrev Poly := List (Key × ℚ)
/-- Triples. -/ abbrev Triple (α : Type) := α × α × α
/-- Points of `ℝ³`. -/ abbrev Point := Triple ℝ
/-- The value of a monomial. -/ def mono {R : Type} [CommRing R] (k : Key) (x : Triple R) :=
  x.1^k.1 * x.2.1^k.2.1 * x.2.2^k.2.2
/-- The value of a polynomial at a real point. -/ noncomputable def pe (l : Poly) (x : Point) : ℝ :=
  (l.map (fun z => (z.2:ℝ) * mono z.1 x)).sum
/-- The value of a polynomial at a rational point. -/ def pr (l : Poly) (x : Triple ℚ) : ℚ := (l.map (fun z => z.2 * mono z.1 x)).sum
/-- A rational point as a real point. -/ noncomputable def tripleCast (x : Triple ℚ) : Point := (x.1,x.2.1,x.2.2)
/-- `pe` agrees with `pr` on rational points. -/ theorem pe_pr (l : Poly) (x : Triple ℚ) : pe l (tripleCast x) = (pr l x:ℝ) := by sorry
/-- `pe` of a sum. -/ theorem pe_append (l u : Poly) (x : Point) : pe (l++u) x = pe l x + pe u x := by sorry
/-- Adds a term, collecting equal exponents. -/ def insertTerm (z : Key × ℚ) : Poly → Poly
  | [] => [z]
  | a :: l => if z.1 = a.1 then (a.1,z.2+a.2)::l else a::insertTerm z l
/-- Collects equal exponents. -/ def polyMerge (u : Poly) := u.foldl (fun l z => insertTerm z l) []
/-- Tests whether all collected coefficients are zero. -/ def vanishes (u : Poly) : Bool := (polyMerge u).all (fun z => decide (z.2 = 0))
/-- Correctness of `vanishes`. -/ theorem pe_vanish {l : Poly} (h : vanishes l = true) (x : Point) : pe l x = 0 := by sorry
/-- Rational multiple of a polynomial. -/ def pscale (c : ℚ) (l : Poly) : Poly := l.map (fun z => (z.1,c*z.2))
/-- Term times polynomial. -/ def timesOne (a : Key × ℚ) (l : Poly) : Poly := l.map (fun z => (a.1+z.1,a.2*z.2))
/-- Product of polynomials. -/ def pmul (u l : Poly) : Poly := u.flatMap (fun a => timesOne a l)
/-- A polynomial vector field on `ℝ³`. -/ abbrev Flow := Triple Poly
/-- First partial derivative. -/ def partialX (l : Poly) : Poly := l.map fun z => ((z.1.1-1,z.1.2),z.2*z.1.1)
/-- Second partial derivative. -/ def partialY (l : Poly) : Poly := l.map fun z => ((z.1.1,z.1.2.1-1,z.1.2.2),z.2*z.1.2.1)
/-- Third partial derivative. -/ def partialZ (l : Poly) : Poly := l.map fun z => ((z.1.1,z.1.2.1,z.1.2.2-1),z.2*z.1.2.2)
/-- The Lie derivative of `l` along `f`. -/ def lie (f : Flow) (l : Poly) : Poly :=
  pmul (partialX l) f.1 ++ pmul (partialY l) f.2.1 ++ pmul (partialZ l) f.2.2
/-- The curve `x` satisfies the differential equation of `f` at time `t`. -/ def AtFlow (f : Flow) (x : ℝ → Point) (t : ℝ) :=
  HasDerivAt (fun u => (x u).1) (pe f.1 (x t)) t ∧
  HasDerivAt (fun u => (x u).2.1) (pe f.2.1 (x t)) t ∧
  HasDerivAt (fun u => (x u).2.2) (pe f.2.2 (x t)) t
/-- `lie` is the derivative along solutions. -/ theorem chain_rule (l : Poly) (f : Flow) (x : ℝ → Point) (t : ℝ) (h : AtFlow f x t) :
    HasDerivAt (fun u => pe l (x u)) (pe (lie f l) (x t)) t := by sorry
/-- `V` is not constant, and its derivative along solutions is `lie f V` and is at most `0`. -/ def Decays (f : Flow) (V : Poly) : Prop :=
  (∃ x y, pe V x ≠ pe V y) ∧ ∀ x t, AtFlow f x t →
    HasDerivAt (fun u => pe V (x u)) (pe (lie f V) (x t)) t ∧ pe (lie f V) (x t) ≤ 0
/-- `eps > 0`, `V` vanishes at the origin, and `V` is at least `eps * |x|²`. -/ def Positive (V : Poly) (eps : ℚ) : Prop := 0 < eps ∧ pe V (0,0,0) = 0 ∧
  ∀ x : Point, eps * (x.1^2 + x.2.1^2 + x.2.2^2) ≤ pe V x
/-- Exponents of degree one. -/ def basis1 : List Key := [(1,0,0),(0,1,0),(0,0,1)]
/-- Exponents of degree two. -/ def basis2 : List Key := [(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
/-- A polynomial with a nonnegative weight. -/ abbrev Square := {q : ℚ // 0 ≤ q} × Poly
/-- The weighted sum of the squares. -/ def sos (l : List Square) : Poly := l.flatMap fun s => pscale s.1.val (pmul s.2 s.2)
/-- Weighted sums of squares are nonnegative. -/ theorem sos_nonneg (l : List Square) (x : Point) : 0 ≤ pe (sos l) x := by sorry
/-- Reads weighted squares in a given basis. -/ def readSquares (base : List Key) (z : J) : Option (List Square) := do
  let l ← items z
  guard (l.length ≤ 256)
  l.mapM fun a => do
    let [w,v] ← items a | none
    let t ← num w
    let u ← ratVec base.length v
    if h : 0 ≤ t then return (⟨t,h⟩,base.zip u) else none
/-- The polynomial `|x|²`. -/ def normPoly : Poly := [((2,0,0),1),((0,2,0),1),((0,0,2),1)]
/-- A constant polynomial. -/ def unitPoly (a : ℚ) : Poly := [((0,0,0),a)]
/-- The value of a constant polynomial. -/ theorem pe_unit (a : ℚ) (x : Point) : pe (unitPoly a) x = (a:ℝ) := by sorry
/-- Reads a triple of exponents. -/ def readExp (k : String) : Option Key := do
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
/-- Reads a polynomial. -/ def readPoly (j : J) : Option Poly := do
  let .obj l := j | none
  guard (l.length ≤ 128)
  let p : Poly ← l.mapM fun (s,u) => do return (← readExp s, ← num u)
  guard (p.map Prod.fst).Nodup
  return p.filter (fun z => z.2 != 0)
/-- Checks a certificate for `Decays`. -/ def decayProof (f : Flow) (V : Poly) (c : J) : Option {_u : Unit // Decays f V} := do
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
/-- The conditions checked by `pdProof` imply `Positive V e`. -/ theorem pd_sound {V : Poly} {e : ℚ} {l m : List Square} (h : 0 < e ∧ pr V (0,0,0) = 0 ∧
      vanishes (pscale (-1) V ++ pscale e normPoly ++ sos l ++ sos m) = true) : Positive V e := by sorry
/-- Checks a certificate for `Positive`. -/ def pdProof (V : Poly) (c : J) : Option {e : ℚ // Positive V e} := do
  let e ← num (← field c "v_pos_def_eps")
  let l ← readSquares basis1 (← field c "v_minus_eps_deg2_sos")
  let m ← readSquares basis2 ((field c "v_minus_eps_deg4_sos").getD (.arr []))
  if h : 0 < e ∧ pr V (0,0,0) = 0 ∧
      vanishes (pscale (-1) V ++ pscale e normPoly ++ sos l ++ sos m) = true then
    return ⟨e,pd_sound h⟩
  else none
/-- A row with one more entry. -/ def aug (a : Row n) (q : ℚ) : Row (n+1) := Fin.snoc a q
/-- A state with last coordinate `1`. -/ noncomputable def liftX (x : X n) : X (n+1) := Fin.snoc x 1
/-- The homogenized matrix of `x ↦ M x + b`. -/ def affineMat (M : Mat n) (b : Row n) : Mat (n+1) :=
  Fin.snoc (fun i => aug (M i) (b i)) (aug 0 1)
/-- The homogenized system. -/ def affA (A : Steps n m) (b : Fin m → Row n) : Steps (n+1) m := fun i => affineMat (A i) (b i)
/-- The homogenized outputs. -/ def affG (g : List (Row n × ℚ)) : List (Row (n+1)) := g.map (fun a => aug a.1 a.2)
/-- One step `x ↦ A x + b`. -/ noncomputable def motion (A : Steps n m) (b : Fin m → Row n) (i : Fin m) (x : X n) :=
  step (A i) x + emb (b i)
/-- All affine outputs are nonnegative. -/ def guards (g : List (Row n × ℚ)) (x : X n) := ∀ a ∈ g, 0 ≤ ev a.1 x + a.2
/-- The five kinds of input problems; `init` is an optional initial state. -/ inductive Problem where
  | linear {n m : ℕ} (A : Steps n m) (g : List (Row n)) (init : Option (Row n))
  | affine {n m : ℕ} (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ))
      (init : Option (Row n))
  | offset {n m : ℕ} (A : Steps n m) (g : Row n) (b : ℚ) (init : Option (Row n))
  | quad {n m : ℕ} (A : Steps n m) (Q : Mat n) (init : Option (Row n))
  | ode (f : Flow) (V : Poly)
/-- Reads the optional initial state. -/ def readInitial (n : ℕ) (z : J) : Option (Option (Row n)) := do
  if let some v := field z "initial" then return some (← vec n v)
  else return none
/-- Reads a problem; unknown keys are rejected. -/ def readProblem (z : J) : Option Problem := do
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
/-- The problem described by a document. -/ def decode (s : String) := parseDoc s >>= readProblem
/-- The verdicts. -/ inductive Answer where
  | yes | no
  | rows (f : List (List ℚ)) (depth : Option ℕ) (sharp : Bool)
  | curved | ellipsoid | cone | lie | pd (e : ℚ)
  deriving Repr
/-- Rows as lists. -/ def printed (r : List (Row n)) : List (List ℚ) := r.map List.ofFn
/-- What a verdict asserts for a linear system. -/ def LinearConclusion (A : Steps n m) (g : List (Row n)) (sl : Bool)
    (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Good A g (emb x)
  | .no => ∃ x, y = some x ∧ ¬Good A g (emb x)
  | .rows r d s => y = none ∧ ∃ c : Criterion A g sl,
      r = printed c.rows ∧ d = c.depth ∧ s = c.sharp
  | _ => False
/-- A verdict together with a proof of what it asserts. -/ abbrev Checked (P : Answer → Prop) := {v : Answer // P v}
/-- Applies an exact criterion to the initial state, if there is one. -/ def finish (A : Steps n m) (g : List (Row n)) (sl : Bool)
    (y : Option (Row n)) (c : Criterion A g sl) :
    Checked (LinearConclusion A g sl y) :=
  match y with
  | none => ⟨.rows (printed c.rows) c.depth c.sharp,rfl,c,rfl,rfl,rfl⟩
  | some x =>
    if h : fitsAll c.rows x = true then
      ⟨.yes,x,rfl,(c.exactTest _).mpr ((fitsAll_ok _ _).mp h)⟩
    else ⟨.no,x,rfl,fun h' => h ((fitsAll_ok _ _).mpr ((c.exactTest _).mp h'))⟩
/-- Checks the closure and refutation certificates. -/ def basic (A : Steps n m) (g : List (Row n)) (sl : Bool) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (LinearConclusion A g sl y)) := do
  if k == "closed" || k == "closed_with_rays" then
    return finish A g sl y (← closeCase A g sl (k == "closed_with_rays") c)
  let r ← counter A g k c
  let x ← y
  guard (dot r.val x = (← num (← field c "value")))
  if h : y = some x ∧ dot r.val x < 0 then return ⟨.no,x,h.1,refutes r h.2⟩
  else none
/-- What a verdict asserts for an affine system. -/ def AffResult (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ))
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
/-- Transfers a verdict from the homogenized system. -/ theorem toAffine (A : Steps n m) (b : Fin m → Row n) (g : List (Row n × ℚ)) (y : Option (Row n)) (v : Answer)
    (h : LinearConclusion (affA A b) (affG g) true (y.map (fun x => aug x 1)) v) : AffResult A b g y v := by sorry
/-- What a verdict asserts for one affine output. -/ def OffsetResult (A : Steps n m) (g : Row n) (b : ℚ) (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Offset g b) (emb x)
  | .ellipsoid => y = none ∧ Nonempty (Ellip A g b)
  | _ => False
/-- What a verdict asserts for a quadratic output. -/ def QuadResult (A : Steps n m) (Q : Mat n) (y : Option (Row n)) : Answer → Prop
  | .yes => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Quad Q) (emb x)
  | .cone => y = none ∧ ∀ x, Paths.Always (step ∘ A) (Quad Q) x ↔ Quad Q x
  | _ => False
/-- What a verdict asserts for a differential equation. -/ def OdeResult (f : Flow) (V : Poly) : Answer → Prop
  | .lie => Decays f V
  | .pd e => Decays f V ∧ Positive V e
  | _ => False
/-- What a verdict asserts for a linear system, with the sufficient cone and the ellipsoid included. -/ def FullLinear (A : Steps n m) (g : List (Row n)) (y : Option (Row n)) (v : Answer) : Prop :=
  LinearConclusion A g false y v ∨ (v = .curved ∧ ∃ a, g = [a] ∧ ∃ b : Hybrid A a,
    Needed A [a] b.r ∧ ∀ x, b.cone x → Good A [a] x) ∨
    (v = .ellipsoid ∧ y = none ∧ ∃ a, g = [a] ∧ Nonempty (Ellip A a 0))
/-- What a verdict asserts for a problem. -/ def Meaning : Problem → Answer → Prop
  | .linear A g y => FullLinear A g y
  | .affine A b g y => AffResult A b g y
  | .offset A g b y => OffsetResult A g b y
  | .quad A Q y => QuadResult A Q y
  | .ode f V => OdeResult f V
/-- Checks a certificate for a quadratic output. -/ def checkQuad (A : Steps n m) (Q : Mat n) (y : Option (Row n)) (c : J) :
    Option (Checked (QuadResult A Q y)) := do
  let h ← quadratic A Q c
  match hyx : y with
  | none => return ⟨.cone,hyx,fun x => ⟨fun hx => hx [],h.property x⟩⟩
  | some x =>
    if hy : 0 ≤ qe Q x then
      return ⟨.yes,x,hyx,h.property _ (by unfold Quad;rw [form_rat];exact_mod_cast hy)⟩
    else none
/-- Checks a certificate for one affine output. -/ def checkOffset (A : Steps n m) (g : Row n) (b : ℚ) (y : Option (Row n)) (c : J) :
    Option (Checked (OffsetResult A g b y)) := do
  let h ← ellipsoid A g b c
  match hyx : y with
  | none => return ⟨.ellipsoid,hyx,⟨h⟩⟩
  | some x =>
    if hy : qe h.P x ≤ h.r then
      return ⟨.yes,x,hyx,h.ok _ (by unfold Inside;rw [form_rat];exact_mod_cast hy)⟩
    else none
/-- Checks a certificate for a differential equation. -/ def checkODE (f : Flow) (V : Poly) (c : J) : Option (Checked (OdeResult f V)) := do
  let h ← decayProof f V c
  if has c "v_pos_def_eps" then
    let e ← pdProof V c
    return ⟨.pd e.val,h.property,e.property⟩
  else return ⟨.lie,h.property⟩
/-- Offset `0` is the linear case. -/ theorem noOffset {A : Steps n m} {a : Row n} {y : Option (Row n)}
    {v : Answer} (h : OffsetResult A a 0 y v) : FullLinear A [a] y v := by sorry
/-- Checks the certificates for a single output. -/ def checkOne (A : Steps n m) (a : Row n) (y : Option (Row n)) (k : String) (c : J) :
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
/-- Applies `checkOne` when there is a single output. -/ def exactChoice (A : Steps n m) (g : List (Row n)) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (FullLinear A g y)) :=
  match g with
  | [a] => checkOne A a y k c
  | _ => none
/-- Checks a certificate for a linear system. -/ def checkLinear (A : Steps n m) (g : List (Row n)) (y : Option (Row n))
    (k : String) (c : J) : Option (Checked (FullLinear A g y)) := do
  if ["closed","closed_with_rays","witness","ray_refutation","poly_jordan_refutation"].contains k then
    let z ← basic A g false y k c
    return ⟨z.val,Or.inl z.property⟩
  exactChoice A g y k c
/-- Chooses the checker for the kind of problem and certificate. -/ def route (p : Problem) (k : String) (c : J) : Option (Checked (Meaning p)) :=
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
/-- Checks a certificate against a problem. -/ def replay (p : Problem) (c : J) : Option (Checked (Meaning p)) := do
  route p (← string (← field c "kind")) c
/-- The verdict holds for the problem described by `doc`. -/ def accepts (doc : String) (v : Answer) := ∃ p, decode doc = some p ∧ Meaning p v
/-- Decodes both documents and checks the certificate. -/ def checked (doc cert : String) : Option (Checked (accepts doc)) := do
  if h : (decode doc).isSome then
    let p := (decode doc).get h
    let a ← replay p (← parseDoc cert)
    return ⟨a.val,p, (Option.some_get h).symm,a.property⟩
  else none
/-- The verdict for two texts. -/ def decideText (doc cert : String) : Option Answer :=
  (checked doc cert).map Subtype.val
/-- Decodes at most 2000000 bytes as UTF-8. -/ def UTF (b : ByteArray) : Option String :=
  if b.size ≤ 2000000 then String.fromUTF8? b else none
/-- The verdict for two byte arrays, problem and certificate. -/ def decideBytes (p c : ByteArray) : Option Answer := do
  decideText (← UTF p) (← UTF c)
/-- The printed form of a verdict. -/ def status : Answer → String
  | .yes => "PROVED"
  | .no => "REFUTED"
  | .rows .. => "EXACT_CRITERION"
  | .curved => "SUFFICIENT_HYBRID_CONE"
  | .ellipsoid => "SUFFICIENT_ELLIPSOID"
  | .cone => "INVARIANT_QUADRATIC_CONE"
  | .lie => "PROVED_ODE_LIE_NONPOS"
  | .pd _ => "PROVED_ODE_LYAPUNOV_PD"
/-- The printed answer; `UNKNOWN` if nothing was certified. -/ def output (p c : ByteArray) : String :=
  ((decideBytes p c).map status).getD "UNKNOWN"
/-- The initial state is given and all its outputs are nonnegative after every finite word. -/ def AllSafe : Problem → Prop
  | .linear A g y => ∃ x, y = some x ∧ Good A g (emb x)
  | .affine A b g y => ∃ x, y = some x ∧ Paths.Always (motion A b) (guards g) (emb x)
  | .offset A g b y => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Offset g b) (emb x)
  | .quad A Q y => ∃ x, y = some x ∧ Paths.Always (step ∘ A) (Quad Q) (emb x)
  | .ode .. => False
/-- The initial state is given and some output is negative after some finite word. -/ def Failure : Problem → Prop
  | .linear A g y => ∃ x, y = some x ∧ ∃ w a, a ∈ g ∧ ev a (Paths.walk (step ∘ A) (emb x) w) < 0
  | .affine A b g y => ∃ x, y = some x ∧ ∃ w a, a ∈ g ∧
      ev a.1 (Paths.walk (motion A b) (emb x) w) + a.2 < 0
  | _ => False
/-- The printed answer for a problem and an optional proposed certificate. -/ def automatic (p : ByteArray) (proposal : Option ByteArray) : String :=
  match proposal with
  | none => "UNKNOWN"
  | some c => output p c
/-- Whatever certificate is proposed, the printed answer is `UNKNOWN` or a verdict that holds for the problem read from the input bytes. -/ theorem proposal_sound (p : ByteArray) (proposal : Option ByteArray) : automatic p proposal = "UNKNOWN" ∨
    ∃ s t a v c, UTF p = some s ∧ UTF c = some t ∧ decode s = some a ∧ proposal = some c ∧ decideBytes p c = some v ∧
      automatic p proposal = status v ∧ Meaning a v := by sorry
/-- For an arbitrary certificate generator: `PROVED` implies safety along every finite word, and `REFUTED` implies a violation after some finite word, for the problem read from the input bytes. -/ theorem solver_end_to_end (generate : ByteArray → Option ByteArray) (p : ByteArray) :
    let answer := automatic p (generate p)
    (answer = "PROVED" → ∃ s a, UTF p = some s ∧ decode s = some a ∧ AllSafe a) ∧
    (answer = "REFUTED" → ∃ s a, UTF p = some s ∧ decode s = some a ∧ Failure a) := by sorry
end UV
