module

public import Mathlib

@[expose] public section

/-! ### From `Core` -/

namespace AHSQ19

open scoped BigOperators

/-- A closed linear halfspace in ℝ^d: `{x | ∑ i, a i * x i ≤ b}`. -/
structure Halfspace (d : ℕ) where
  a : Fin d → ℝ
  b : ℝ

/-- A rational closed linear halfspace in ℝ^d. -/
structure RatHalfspace (d : ℕ) where
  a : Fin d → ℚ
  b : ℚ

/-- A rational halfspace viewed as a real halfspace. -/
def RatHalfspace.toReal {d : ℕ} (h : RatHalfspace d) : Halfspace d :=
  ⟨fun i => (h.a i : ℝ), (h.b : ℝ)⟩

/-- The value `∑ a_i x_i` of the linear form of the halfspace at `x`. -/
def Halfspace.eval {d : ℕ} (h : Halfspace d) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, h.a i * x i

/-- The inclusion of the integer vectors into the real vectors. -/
def intVecToReal {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (z i : ℝ)

/-- A finite list `H` of halfspaces is a relaxation of `X ⊆ ℤ^d` if
    for every `z ∈ ℤ^d`, `(∀ h ∈ H, h.eval z ≤ h.b) ↔ z ∈ X`. -/
def IsRelaxation {d : ℕ} (X : Set (Fin d → ℤ)) (H : List (Halfspace d)) : Prop :=
  ∀ z : Fin d → ℤ, (∀ h ∈ H, h.eval (intVecToReal z) ≤ h.b) ↔ z ∈ X

/-- A finite list `H` of rational halfspaces is a rational relaxation of `X ⊆ ℤ^d`. -/
def IsRatRelaxation {d : ℕ} (X : Set (Fin d → ℤ)) (H : List (RatHalfspace d)) : Prop :=
  IsRelaxation X (H.map RatHalfspace.toReal)

end AHSQ19

/-! ### From `AHS20` -/

noncomputable section

namespace AuditQ20

open AHSQ19

set_option autoImplicit false

namespace Ports

/-- Binary strings. -/
abbrev Bits := List Bool

end Ports

end AuditQ20

end

noncomputable section

namespace AuditQ20

open AHSQ19

set_option autoImplicit false

namespace Ports

/-- An input of the decision problem in dimension `3 + k`: a finite list of lattice points and a bound `limit` on the number of inequalities. -/
structure Instance (k : ℕ) where
  points : List (Fin (3+k) → ℤ)
  limit : ℕ

variable {k : ℕ}

namespace Instance

/-- The lattice set `X` listed by the input. -/
def domain (I : Instance k) := {z | z ∈ I.points}

/-- `rc(X) ≤ limit`: some relaxation of `X` by real halfspaces has at most `limit` members. -/
def realYes (I : Instance k) :=
  ∃ L : List (Halfspace (3+k)), IsRelaxation I.domain L ∧ L.length ≤ I.limit

/-- `rc_Q(X) ≤ limit`: some relaxation of `X` by rational halfspaces has at most `limit` members. -/
def ratYes (I : Instance k) :=
  ∃ L : List (RatHalfspace (3+k)), IsRatRelaxation I.domain L ∧ L.length ≤ I.limit

/-- The guarantees on the constructed inputs: the list has no repetition, `X` is finite, full-dimensional and lattice-convex, a point of `X` is interior to its convex hull, a rational relaxation exists, and every real relaxation is matched by a rational one that is no longer. -/
def proper (I : Instance k) : Prop :=
  I.points.Nodup ∧ I.domain.Finite ∧ vectorSpan ℝ (intVecToReal '' I.domain) = ⊤ ∧
  (∀ z : Fin (3+k) → ℤ, intVecToReal z ∈ convexHull ℝ (intVecToReal '' I.domain) ↔ z ∈ I.domain) ∧
  (∃ z ∈ I.domain, intVecToReal z ∈ interior (convexHull ℝ (intVecToReal '' I.domain))) ∧
  (∃ L : List (RatHalfspace (3+k)), IsRatRelaxation I.domain L) ∧
  (∀ L : List (Halfspace (3+k)), IsRelaxation I.domain L →
    ∃ P : List (RatHalfspace (3+k)), IsRatRelaxation I.domain P ∧ P.length ≤ L.length)

end Instance

end Ports

end AuditQ20

end

namespace AuditQ20.Machine

set_option autoImplicit false

section

/-- Polynomial bounds with natural coefficients. -/
inductive Cap
  | c (n : ℕ)
  | X
  | add (p q : Cap)
  | mul (p q : Cap)

/-- The value of the polynomial at `x`. -/
def Cap.atN : Cap → ℕ → ℕ
  | .c n, _ => n
  | .X, x => x
  | .add p q, x => p.atN x + q.atN x
  | .mul p q, x => p.atN x * q.atN x

/-- A binary data tree with unary signed integer leaves. -/
inductive W
  | num : ℤ → W
  | pair : W → W → W

namespace W

/-- The leaf holding a natural number. -/
def nat (n : ℕ) : W := .num (n : ℤ)

/-- A list of trees as one right-nested tree ending in the leaf `0`. -/
def list : List W → W
  | [] => .num 0
  | x :: xs => .pair x (list xs)

end W

end

section

variable {I J : Type}

/-- `b` is bounded by a polynomial in `n`. -/
def Poly (n b : I → ℕ) : Prop := ∃ p : Cap, ∀ i, b i ≤ p.atN (n i)

end

end AuditQ20.Machine

namespace AuditQ20.Ports

open AHSQ19 AuditQ20.Machine

set_option autoImplicit false

section

/-- A lattice point as a tree: the list of its coordinates. -/
def pointWord {d : ℕ} (v : Fin d → ℤ) := W.list (List.ofFn fun j => W.num (v j))

/-- The input given by its full point list: the bound paired with the list of points. -/
def Instance.word {k : ℕ} (s : Instance k) := W.pair (.nat s.limit) (.list (s.points.map pointWord))

end

section

/-- The lengths of the relaxations of `Y` by real halfspaces. -/
def rnums {d : ℕ} (Y : Set (Fin d → ℤ)) :=
  {n : ℕ | ∃ L : List (Halfspace d), IsRelaxation Y L ∧ L.length = n}

/-- The lengths of the relaxations of `Y` by rational halfspaces. -/
def qnums {d : ℕ} (Y : Set (Fin d → ℤ)) :=
  {n : ℕ | ∃ L : List (RatHalfspace d), IsRatRelaxation Y L ∧ L.length = n}

/-- The relaxation complexity `rc(Y)`: the least length of a relaxation by real halfspaces. -/
noncomputable def rc {d : ℕ} (Y : Set (Fin d → ℤ)) := sInf (rnums Y)

/-- The rational relaxation complexity `rc_Q(Y)`. -/
noncomputable def rcQ {d : ℕ} (Y : Set (Fin d → ℤ)) := sInf (qnums Y)

/-- `a` reduces the language `L` to the two decision problems: every `a x` satisfies `proper`, both complexities agree on it, and `x ∈ L` exactly when they are at most the bound. -/
def Solves (L : Bits → Prop) {k : ℕ} (a : Bits → Instance k) : Prop :=
  ∀ x, (a x).proper ∧ rc (a x).domain = rcQ (a x).domain ∧
    (L x ↔ rc (a x).domain ≤ (a x).limit) ∧ (L x ↔ rcQ (a x).domain ≤ (a x).limit)

end

end AuditQ20.Ports

namespace AuditQ20.Representation

open AHSQ19 AuditQ20.Machine AuditQ20.Ports

set_option autoImplicit false

section

/-- Integer vectors of length `d`. -/
abbrev ZV (d : ℕ) := Fin d → ℤ

/-- Real vectors of length `d`. -/
abbrev RV (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- The standard bilinear form. -/
def form {R : Type} [CommRing R] (v w : Fin d → R) := ∑ i, v i * w i

/-- The vector `v` with the entry `b` put in front. -/
def vec {R : Type} (b : R) (v : Fin d → R) : Fin (d+1) → R := Fin.cons b v

end

section

variable {d : ℕ}

/-- The vector `(1, x)`. -/
def liftR (x : RV d) := vec 1 x

/-- The affine form `v_0 + ∑ v_{i+1} x_i` at `x`. -/
def value (v : RV (d+1)) (x : RV d) := form v (liftR x)

/-- The convex hull of a finite lattice set. -/
def hull (X : Finset (ZV d)) := convexHull ℝ (intVecToReal '' (X : Set (ZV d)))

end

section

variable {I : Type} {n : I → ℕ} {x : I → W} {d : ℕ}

variable {l : I → List (ZV d)} {b : I → ℕ}

/-- `V` lists, without repetition, exactly the vertices of the convex hull of `X`. -/
def CorrectV (X : Finset (ZV d)) (V : List (ZV d)) : Prop :=
  V.Nodup ∧ hull V.toFinset = hull X ∧
  ∀ v, v ∈ V ↔ v ∈ X ∧ intVecToReal v ∉ hull (X.erase v)

/-- `H` lists, without repetition, integer inequalities that define the convex hull of `X`, and the list is irredundant: each inequality is violated at some point where all the others hold strictly. -/
def CorrectH (X : Finset (ZV d)) (H : List (ZV (d+1))) : Prop :=
  H.Nodup ∧ (∀ y, y ∈ hull X ↔ ∀ v ∈ H, 0 ≤ value (intVecToReal v) y) ∧
  ∀ v ∈ H, ∃ y, value (intVecToReal v) y < 0 ∧
    ∀ w ∈ H, w ≠ v → 0 < value (intVecToReal w) y

end

section

/-- The bound paired with a list of integer vectors. -/
def packet {d : ℕ} (m : ℕ) (l : List (ZV d)) := W.pair (.nat m) (.list (l.map pointWord))

end

end AuditQ20.Representation

/-! ### From `TapeNP` -/

noncomputable section

namespace AuditQ20.Tape

open AuditQ20.Machine AuditQ20.Ports

set_option autoImplicit false

section

/-- A list of pairs of numbers, the type of the auxiliary definitions `tandem`, `ready` and `series`. -/
abbrev OpList := List (ℕ × ℕ)

/-- The bit of `x` at position `i`, and `false` beyond the end. -/
def peek (x : Bits) (i : ℕ) := (x[i]?).getD false

end

section

variable {m k : ℕ} {p q : Bits → Prop} {s t : OpList}

/-- Auxiliary list operation used by `series`. -/
def tandem (s t : OpList) : OpList := s ++ t ++ [(t.length,0),(0,0)]

/-- Auxiliary list used by `series`. -/
def ready : OpList := [(0,0),(1,0)]

end

section


/-- Auxiliary recursion from the proof. It has no role in the meaning of the theorems; it appears here because Lean reuses its compiled pattern match in later definitions, which Comparator compares literally. -/
def series {r k : ℕ} (s : Fin r → ℕ → OpList) : ℕ → OpList
  | 0 => ready
  | j+1 =>
    let a := series (k:=k) s j
    if hj : j < r then tandem a (s ⟨j,hj⟩ (k+a.length)) else a

end

section

/-- Two-way infinite single tape. The current head is always at offset
  zero. The next head shift is -1, 0 or 1, depending on the move. -/
inductive Move
  | left | stay | right

/-- The head displacement of a move. -/
def Move.shift : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A single-tape machine with states `Q` and tape alphabet `Γ`. The Boolean argument of `step` is the nondeterministic choice. -/
structure TM (Q Γ : Type) where
  start : Q
  blank : Γ
  input : Bool → Γ
  done : Q → Bool
  step : Q → Γ → Bool → Q × Γ × Move

namespace TM

variable {Q Γ : Type} (M : TM Q Γ)

/-- One transition; a state with `done` is kept unchanged. -/
def command (c : Q × Γ) (b : Bool) :=
  if M.done c.1 then (c.1,c.2,Move.stay) else M.step c.1 c.2 b

/-- A state together with the tape contents relative to the head. -/
abbrev Config (Q Γ : Type) := Q × (ℤ → Γ)

/-- The start configuration on the input `x`. -/
def initial (x : Bits) : Config Q Γ :=
  (M.start,fun z =>
    if 0 ≤ z ∧ z.toNat < x.length then M.input (peek x z.toNat) else M.blank)

/-- One step with the choice bit `b`. -/
def tick (c : Config Q Γ) (b : Bool) : Config Q Γ :=
  let d := M.command (c.1,c.2 0) b
  (d.1,fun z => if z + d.2.2.shift = 0 then d.2.1 else c.2 (z+d.2.2.shift))

/-- The configuration after a number of steps with the choice bits `u`. -/
def traj (x : Bits) (u : ℕ → Bool) : ℕ → Config Q Γ
  | 0 => M.initial x
  | t+1 => M.tick (traj x u t) (u t)

/-- Some sequence of choices reaches a `done` state after `T` steps. -/
def accepts (x : Bits) (T : ℕ) :=
  ∃ u : ℕ → Bool, M.done (M.traj x u T).1 = true

end TM

/-- Polynomially clocked single-tape nondeterminism with binary branching.
    Accepting configurations have an absorbing transition. -/
def InTapeNP (L : Bits → Prop) :=
  ∃ (q a : ℕ) (M : TM (Fin q) (Fin a)) (p : Cap),
    ∀ x, L x ↔ M.accepts x (p.atN x.length)

end

end AuditQ20.Tape

end

/-! ### From `SingleTape` -/

noncomputable section

namespace AuditQ20.Bit

open AuditQ20.Machine AuditQ20.Ports

set_option autoImplicit false

section

/-- Fixed tape alphabet, with a distinct blank represented by none. -/
inductive A where
  | z | pos | neg | fork | more | bit (b : Bool)
  deriving DecidableEq, Fintype

/-- Five tracks. -/
abbrev B (α : Type) := α × α × α × α × α

/-- Words over the alphabet `A`. -/
abbrev S := List A

/-- One letter or blank on each of five tracks. -/
abbrev View := B (Option A)

end

section

/-- The letter used for the units of `a`. -/
def sign (a : ℤ) := if a < 0 then A.neg else A.pos

/-- Prefix encoding of a tree; integers are written in signed unary. -/
def enc : W → S
  | .num a => List.replicate a.natAbs (sign a) ++ [.z]
  | .pair l r => .fork :: (enc l ++ enc r)

end

section

/-- The two bits that encode a letter. -/
def digits : A → Bool × Bool
  | .pos => (false,true)
  | .neg => (true,false)
  | .fork => (true,true)
  | _ => (false,false)

/-- The letter encoded by two bits. -/
def letter (a b : Bool) := if a then (if b then A.fork else .neg) else (if b then .pos else .z)

/-- The bit string of a word, two bits for each letter. -/
def binary (s : S) := s.flatMap (fun v => [(digits v).1,(digits v).2])

/-- The bit string of a tree. Since integers are written in unary, hardness for these strings is strong hardness. -/
def bitW (w : W) := binary (enc w)

/-- The word encoded by a bit string, read two bits at a time. -/
def ungroup : Bits → S
  | a::b::s => letter a b :: ungroup s
  | _ => []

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

/-- The decoder of trees. It rejects every string that is not the encoding of a tree. -/
def readWord (s : Bits) : Option W :=
  match (ungroup s).foldr reduceToken [] with
  | [w] => if bitW w = s then some w else none
  | _ => none

/-- Decoding inverts encoding. -/
theorem binary_roundtrip (w : W) : readWord (bitW w) = some w := by
  sorry

/-- The decoder accepts exactly the encodings. -/
theorem accepted_encoding (s : Bits) (w : W) : readWord s = some w ↔ bitW w = s := by
  sorry

end

section

open AuditQ20.Representation

/-- The encoding determines the bound and the list of vectors. -/
theorem packet_unique {d m n : ℕ} {v w : List (ZV d)}
    (h : bitW (packet m v) = bitW (packet n w)) : m=n ∧ v=w := by
  sorry

end

section

/-- The blank letter on all five tracks. -/
def empty : View := (none,none,none,none,none)

end

section

/-- A fixed finite alphabet. Blank is (false,empty), the two input letters
use the first track. The extra bit marks column zero during a return sweep. -/
abbrev Letter := Bool × View

/-- The contents of a two-way infinite tape. -/
abbrev Reel := ℤ → Letter

/-- The blank tape square. -/
def blank : Letter := (false,empty)

/-- The tape square holding an input or output bit. -/
def stripe (x : Bool) : Letter := (false,some (.bit x),none,none,none,none)

/-- The tape holding exactly the string `x` from square `0` on. -/
def onTape (x : Bits) : Reel := fun i =>
  if 0 ≤ i then ((x[i.toNat]?).map stripe).getD blank else blank

/-- A control state, the head position and the tape. -/
abbrev State (Q : Type) := Q × ℤ × Reel

/-- A deterministic partial transition table. -/
abbrev Table (Q : Type) := Q → Letter → Option (Q × Letter × Tape.Move)

variable {Q : Type}

/-- The tape with square `i` replaced by `x`. -/
def overwrite (a : Reel) (i : ℤ) (x : Letter) : Reel := fun j => if j = i then x else a j

/-- A transition reads and writes just the scanned square. Failure to
have a transition is halting. -/
def tick (δ : Table Q) (c : State Q) : Option (State Q) :=
  (δ c.1 (c.2.2 c.2.1)).map fun r =>
    (r.1,c.2.1+r.2.2.shift,overwrite c.2.2 c.2.1 r.2.1)

/-- `b` is reached from `a` in at most `n` steps. -/
def reaches (δ : Table Q) (a b : State Q) (n : ℕ) : Prop :=
  ∃ j ≤ n, (fun v : Option (State Q) => v.bind (tick δ))^[j] (some a) = some b

variable {δ : Table Q} {a b c : State Q} {s t : ℕ}

/-- A single two-way infinite tape, one head, a finite transition table,
    a polynomial number of actual moves, and exactly the output on a
    clean tape with the head returned to zero. -/
def PolynomialTime (f : Bits → Bits) :=
  ∃ (Q : Type) (_ : Finite Q) (δ : Table Q) (start halt : Q) (p : Cap),
    (∀ s, δ halt s = none) ∧
    ∀ x, reaches δ (start,0,onTape x) (halt,0,onTape (f x)) (p.atN x.length)

end

section

open AHSQ19 AuditQ20.Representation AuditQ20.Tape

/-- The three encodings of the lattice set: its full point list, the vertices of its convex hull, or an irredundant list of inequalities of its convex hull. -/
inductive Format where
  | points | vertices | walls

/-- Whether the relaxations use real or rational coefficients. -/
inductive FieldChoice where
  | real | rational

variable {k : ℕ}

/-- The hypotheses on inputs: no repeated points, full dimension and lattice convexity. -/
def validInput (a : Instance k) : Prop :=
  a.points.Nodup ∧ vectorSpan ℝ (intVecToReal '' a.domain) = ⊤ ∧
  ∀ z, intVecToReal z ∈ hull a.points.toFinset ↔ z ∈ a.domain

/-- The string `bits` is the encoding of the input `a` in the given format. -/
def describes (a : Instance k) (bits : Bits) : Format → Prop
  | .points => bits = bitW a.word
  | .vertices => ∃ V, CorrectV a.points.toFinset V ∧ bits = bitW (packet a.limit V)
  | .walls => ∃ H, CorrectH a.points.toFinset H ∧ bits = bitW (packet a.limit H)

/-- The answer of the decision problem on `a`: `rc(X) ≤ limit` or `rc_Q(X) ≤ limit`. -/
def yes (a : Instance k) : FieldChoice → Prop
  | .real => a.realYes
  | .rational => a.ratYes

/-- The language of the decision problem in dimension `3 + k`: the encodings, in the given format, of valid inputs with answer yes. Strings that encode no valid input are not in the language. -/
def target (k : ℕ) (e : Format) (f : FieldChoice) (bits : Bits) :=
  ∃ a : Instance k, validInput a ∧ describes a bits e ∧ yes a f

/-- On an encoding of a valid input, membership in the language is the answer of the decision problem. -/
theorem target_iff {a : Instance k} {v : Bits} {e : Format} (f : FieldChoice)
    (h : validInput a) (g : describes a v e) : target k e f v ↔ yes a f := by
  sorry

/-- The tree that encodes the input in the given format, from its vertex list `V` and inequality list `H`. -/
def encode (a : Instance k) (V : List (ZV (3+k))) (H : List (ZV (3+k+1))) : Format → W
  | .points => a.word
  | .vertices => packet a.limit V
  | .walls => packet a.limit H

end

section

open AHSQ19 AuditQ20.Representation AuditQ20.Tape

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

/-- The main theorem in every dimension `3 + k`: every language in NP has one reduction that is computable in polynomial time in all three encodings and correct for both coefficient fields. -/
theorem all_binary_reductions (k : ℕ) : StandardStrong k := by
  sorry

/-- Standard language many-one hardness, independent of the promise. -/
def NPHard (B : Bits → Prop) : Prop :=
  ∀ L : Bits → Prop, InTapeNP L → ∃ f : Bits → Bits,
    PolynomialTime f ∧ ∀ x, L x ↔ B (f x)

/-- For every dimension `3 + k`, every encoding and both coefficient fields the decision problem is NP-hard, with all integers written in unary. -/
theorem hard_each (k : ℕ) (e : Format) (j : FieldChoice) : NPHard (target k e j) := by
  sorry

/-- The main theorem in dimension three. -/
theorem journal_standard : StandardStrong 0 := by
  sorry

/-- Dimension three with rational coefficients: NP-hardness in each of the three encodings. This is the case of Question 20 of Averkov, Hojny and Schymura. -/
theorem journal_hardness (e : Format) : NPHard (target 0 e .rational) := by
  sorry

end

end AuditQ20.Bit

end
