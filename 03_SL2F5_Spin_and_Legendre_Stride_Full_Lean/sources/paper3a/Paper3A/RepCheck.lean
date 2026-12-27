module

public import Paper3A.RepData

@[expose] public section


/-!
# Kernel checks for the quaternion realization of `U`

`qG g` : doubled coordinates `(A, B, C, D)` (in `ZPhi`) of the image of `g` in the binary icosahedral
group `2I ⊂ ℍ`, read from `quatData`.  The kernel checks:

* `check_words` : every element is a product of the generators `S`, `T` (`wordData`);
* `check_right` : `2 · q(g s) = q(g) ⋆ q(s)` (Hamilton product) for every `g` and `s ∈ {S, T}`;
* `check_one`, `check_norm` (`A² + B² + C² + D² = 4`), `check_trace` (`A = χ_U`).
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Quaternions `a + b i + c j + d k` over `R`. -/
structure Quat (R : Type) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq

/-- Hamilton product. -/
def ham {R : Type} [CommRing R] (p q : Quat R) : Quat R :=
  ⟨p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d,
   p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c,
   p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b,
   p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a⟩

def dblQ {R : Type} [CommRing R] (p : Quat R) : Quat R := ⟨2 * p.a, 2 * p.b, 2 * p.c, 2 * p.d⟩

def qnorm {R : Type} [CommRing R] (p : Quat R) : R :=
  p.a * p.a + p.b * p.b + p.c * p.c + p.d * p.d

def Quat.map {R S : Type} (f : R → S) (p : Quat R) : Quat S := ⟨f p.a, f p.b, f p.c, f p.d⟩

theorem ham_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p q : Quat R) :
    (ham p q).map f = ham (p.map f) (q.map f) := by
  simp [ham, Quat.map, map_add, map_sub, map_mul]

theorem dblQ_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : Quat R) :
    (dblQ p).map f = dblQ (p.map f) := by
  simp [dblQ, Quat.map, map_mul, map_ofNat]

theorem qnorm_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : Quat R) :
    f (qnorm p) = qnorm (p.map f) := by
  simp [qnorm, Quat.map, map_add, map_mul]

def zget (k i : ℕ) : ZPhi := ⟨quatData.getD (8 * k + 2 * i) 0, quatData.getD (8 * k + 2 * i + 1) 0⟩

def qOf (k : ℕ) : Quat ZPhi := ⟨zget k 0, zget k 1, zget k 2, zget k 3⟩

/-- Quaternion (doubled coordinates) attached to `g : G120`. -/
def qG (g : G120) : Quat ZPhi := qOf (fin120OfSL2F5 g).val

/-- Generators `S` (`false`) and `T` (`true`). -/
def gen (b : Bool) : G120 := if b then sl2F5GenT else sl2F5GenS

/-- Word product, last letter first: `wordProd (b :: w) = wordProd w * gen b`. -/
def wordProd : List Bool → G120
  | [] => 1
  | b :: w => wordProd w * gen b

theorem check_words : ∀ k : Fin 120, wordProd (wordData.getD k.val []) = sl2F5OfFin120 k := by
  decide +kernel

theorem check_right : ∀ k : Fin 120, ∀ b : Bool,
    dblQ (qG (sl2F5OfFin120 k * gen b)) = ham (qOf k.val) (qG (gen b)) := by
  decide +kernel

theorem check_one : qG 1 = ⟨2, 0, 0, 0⟩ := by decide +kernel

theorem check_norm : ∀ k : Fin 120, qnorm (qOf k.val) = 4 := by decide +kernel

theorem check_trace : ∀ k : Fin 120,
    (qOf k.val).a = charTableSL2F5 5 (sl2F5ClassIdx (sl2F5OfFin120 k)) := by
  decide +kernel

end Paper3A
