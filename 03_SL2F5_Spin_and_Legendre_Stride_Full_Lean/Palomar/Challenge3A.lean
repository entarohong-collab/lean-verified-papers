module

public import Mathlib

@[expose] public section

/-! ### From `SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters.SL2F5Order120UniqueCentralInvolutionAndQuaternionSubgroup` -/

set_option maxRecDepth 20000

namespace SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Concrete order-`120` binary icosahedral group `SL_2(𝔽_5)`. -/
abbrev G120 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)

end SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-! ### From `Paper3A.NewtonLambda` -/

namespace Paper3A

open Finset

section Newton

variable {K : Type*} [Field K]

/-- Newton sequence attached to `q`: `newton q 0 = 1` and
`(n+1) * newton q (n+1) = ∑_{i<n+1} q (i+1) * newton q (n-i)`. -/
noncomputable def newton (q : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => ((n : K) + 1)⁻¹ * ∑ i ∈ range (n + 1), q (i + 1) * newton q (n - i)
decreasing_by omega

open PowerSeries

/-- Exterior powers via Newton: `(n+1) λ_{n+1} = ∑_{i=0}^{n} (-1)^i p_{i+1} λ_{n-i}`. -/
noncomputable def lamSeq (p : ℕ → K) : ℕ → K := newton (fun i => (-1) ^ (i + 1) * p i)

/-- Symmetric powers via Newton: `(n+1) σ_{n+1} = ∑_{i=0}^{n} p_{i+1} σ_{n-i}`. -/
noncomputable def symSeq (p : ℕ → K) : ℕ → K := newton p

end Newton

end Paper3A

/-! ### From `Paper3A.SpinCompute` -/

set_option maxRecDepth 20000

namespace SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Off-diagonal quadratic tag in `ZMod 5` (`1` on squares `{1, 4}`, `4` on non-squares `{2, 3}`). -/
def sl2F5QuadTag (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) : ZMod 5 :=
  if M 1 0 ≠ 0 then M 1 0 ^ 2 else M 0 1 ^ 2

/-- Intrinsic conjugacy-class index in `Fin 9` for `g : G120`:
`0: 1A (ord 1, tr 2)`, `1: 2A (-I, ord 2, tr 3)`, `2: 4A (ord 4, tr 0)`,
`3: 6A (ord 6, tr 1)`, `4: 3A (ord 3, tr 4)`, `5: 5A (ord 5, tr 2, tag 1)`,
`6: 5B (ord 5, tr 2, tag 4)`, `7: 10A (ord 10, tr 3, tag 1)`, `8: 10B (ord 10, tr 3, tag 4)`. -/
def sl2F5ClassIdx (g : G120) : Fin 9 :=
  if g = 1 then 0
  else if g = -1 then 1
  else if Matrix.trace g.1 = 0 then 2
  else if Matrix.trace g.1 = 1 then 3
  else if Matrix.trace g.1 = 4 then 4
  else if Matrix.trace g.1 = 2 then
    if sl2F5QuadTag g.1 = 1 then 5 else 6
  else
    if sl2F5QuadTag g.1 = 1 then 7 else 8

/-- Sizes `[1, 1, 30, 20, 20, 12, 12, 12, 12]` of the `9` conjugacy classes of `G120`. -/
def sl2F5ClassSize : Fin 9 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 30
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 20
  | ⟨5, _⟩ => 12
  | ⟨6, _⟩ => 12
  | ⟨7, _⟩ => 12
  | ⟨8, _⟩ => 12

end SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

set_option maxRecDepth 20000

namespace SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Golden quadratic integer ring `ℤ[φ]` with `φ^2 = φ + 1`. -/
structure ZPhi where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace ZPhi

/-- Two elements of `ℤ[φ]` with equal coordinates are equal. -/
@[ext] theorem ext {x y : ZPhi} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  sorry

/-- The zero `0 + 0 φ`. -/
instance instZero : Zero ZPhi := ⟨⟨0, 0⟩⟩

/-- The unit `1 + 0 φ`. -/
instance instOne : One ZPhi := ⟨⟨1, 0⟩⟩

/-- Coordinatewise addition. -/
instance instAdd : Add ZPhi := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩

/-- Coordinatewise negation. -/
instance instNeg : Neg ZPhi := ⟨fun u => ⟨-u.re, -u.im⟩⟩

/-- Coordinatewise subtraction. -/
instance instSub : Sub ZPhi := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩

/-- Multiplication with `φ^2 = φ + 1`. -/
instance instMul : Mul ZPhi :=
  ⟨fun u v => ⟨u.re * v.re + u.im * v.im, u.re * v.im + u.im * v.re + u.im * v.im⟩⟩

/-- Natural numbers as elements of `ℤ[φ]`. -/
instance instNatCast : NatCast ZPhi := ⟨fun n => ⟨(n : ℤ), 0⟩⟩

/-- Integers as elements of `ℤ[φ]`. -/
instance instIntCast : IntCast ZPhi := ⟨fun k => ⟨k, 0⟩⟩

/-- Natural multiples. -/
instance instSMulNat : SMul ℕ ZPhi := ⟨fun n z => ⟨(n : ℤ) * z.re, (n : ℤ) * z.im⟩⟩

/-- Integer multiples. -/
instance instSMulInt : SMul ℤ ZPhi := ⟨fun k z => ⟨k * z.re, k * z.im⟩⟩

/-! Coordinate rules for `simp`, used by the ring instance below. -/

@[simp] private theorem zero_re : (0 : ZPhi).re = 0 := rfl
@[simp] private theorem zero_im : (0 : ZPhi).im = 0 := rfl
@[simp] private theorem one_re : (1 : ZPhi).re = 1 := rfl
@[simp] private theorem one_im : (1 : ZPhi).im = 0 := rfl
@[simp] private theorem add_re (u v : ZPhi) : (u + v).re = u.re + v.re := rfl
@[simp] private theorem add_im (u v : ZPhi) : (u + v).im = u.im + v.im := rfl
@[simp] private theorem neg_re (u : ZPhi) : (-u).re = -u.re := rfl
@[simp] private theorem neg_im (u : ZPhi) : (-u).im = -u.im := rfl
@[simp] private theorem sub_re (u v : ZPhi) : (u - v).re = u.re - v.re := rfl
@[simp] private theorem sub_im (u v : ZPhi) : (u - v).im = u.im - v.im := rfl
@[simp] private theorem mul_re (u v : ZPhi) :
    (u * v).re = u.re * v.re + u.im * v.im := rfl
@[simp] private theorem mul_im (u v : ZPhi) :
    (u * v).im = u.re * v.im + u.im * v.re + u.im * v.im := rfl
@[simp] private theorem natCast_re (n : ℕ) : (n : ZPhi).re = (n : ℤ) := rfl
@[simp] private theorem natCast_im (n : ℕ) : (n : ZPhi).im = 0 := rfl
@[simp] private theorem intCast_re (k : ℤ) : (k : ZPhi).re = k := rfl
@[simp] private theorem intCast_im (k : ℤ) : (k : ZPhi).im = 0 := rfl
@[simp] private theorem nsmul_re (n : ℕ) (z : ZPhi) : (n • z).re = (n : ℤ) * z.re := rfl
@[simp] private theorem nsmul_im (n : ℕ) (z : ZPhi) : (n • z).im = (n : ℤ) * z.im := rfl
@[simp] private theorem zsmul_re (k : ℤ) (z : ZPhi) : (k • z).re = k * z.re := rfl
@[simp] private theorem zsmul_im (k : ℤ) (z : ZPhi) : (k • z).im = k * z.im := rfl

/-- `ℤ[φ]` is a commutative ring. -/
instance instCommRing : CommRing ZPhi where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n z := n • z
  nsmul_zero z := by ext <;> simp
  nsmul_succ n z := by ext <;> simp <;> ring
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul k z := k • z
  zsmul_zero' z := by ext <;> simp
  zsmul_succ' n z := by ext <;> simp <;> ring
  zsmul_neg' n z := by ext <;> simp [Int.negSucc_eq] <;> ring
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast n := (n : ZPhi)
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast k := (k : ZPhi)
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]
  mul_comm a b := by ext <;> simp <;> ring

end ZPhi

/-- Golden generator `φ` (`(1 + √5)/2`) in `ZPhi`. -/
def phiVal : ZPhi := ⟨0, 1⟩

/-- Galois conjugate `φ' = 1 - φ` (`(1 - √5)/2`) in `ZPhi`. -/
def phiConjVal : ZPhi := ⟨1, -1⟩

/-- `9 × 9` irreducible character table of `SL_2(𝔽_5)` over `ZPhi`:
- Rows `0..4` (even projective `A_5` sector, `χ(-g) = χ(g)`): degrees `1, 3, 3, 4, 5`
- Rows `5..8` (odd faithful spinor sector, `χ(-g) = -χ(g)`): degrees `2, 2, 4, 6`
- Columns `0..8`: classes `1A, 2A(-I), 4A, 6A, 3A, 5A, 5B, 10A, 10B`. -/
def charTableSL2F5 : Fin 9 → Fin 9 → ZPhi
  | ⟨0, _⟩ => ![1, 1, 1, 1, 1, 1, 1, 1, 1]
  | ⟨1, _⟩ => ![3, 3, -1, 0, 0, phiVal, phiConjVal, phiVal, phiConjVal]
  | ⟨2, _⟩ => ![3, 3, -1, 0, 0, phiConjVal, phiVal, phiConjVal, phiVal]
  | ⟨3, _⟩ => ![4, 4, 0, 1, 1, -1, -1, -1, -1]
  | ⟨4, _⟩ => ![5, 5, 1, -1, -1, 0, 0, 0, 0]
  | ⟨5, _⟩ => ![2, -2, 0, 1, -1, -phiVal, -phiConjVal, phiVal, phiConjVal]
  | ⟨6, _⟩ => ![2, -2, 0, 1, -1, -phiConjVal, -phiVal, phiConjVal, phiVal]
  | ⟨7, _⟩ => ![4, -4, 0, -1, 1, -1, -1, 1, 1]
  | ⟨8, _⟩ => ![6, -6, 0, 0, 0, 1, 1, -1, -1]

/-- Irreducible character `i : Fin 9` evaluated at `g : G120`. -/
def charSL2F5 (i : Fin 9) (g : G120) : ZPhi :=
  charTableSL2F5 i (sl2F5ClassIdx g)

end SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

open Finset

/-- The rational part of a sum. -/
theorem zre_add (u v : ZPhi) : (u + v).re = u.re + v.re := rfl

/-- The `φ` part of a sum. -/
theorem zim_add (u v : ZPhi) : (u + v).im = u.im + v.im := rfl

/-- The rational part of a product. -/
theorem zre_mul (u v : ZPhi) : (u * v).re = u.re * v.re + u.im * v.im := rfl

/-- The `φ` part of a product. -/
theorem zim_mul (u v : ZPhi) : (u * v).im = u.re * v.im + u.im * v.re + u.im * v.im := rfl

/-- The rational part of `1` is `1`. -/
theorem zre_one : (1 : ZPhi).re = 1 := by
  sorry

/-- The `φ` part of `1` is `0`. -/
theorem zim_one : (1 : ZPhi).im = 0 := by
  sorry

/-- The rational part of `0` is `0`. -/
theorem zre_zero : (0 : ZPhi).re = 0 := by
  sorry

/-- The `φ` part of `0` is `0`. -/
theorem zim_zero : (0 : ZPhi).im = 0 := by
  sorry

/-- The golden ratio `(1 + √5) / 2` as a complex number. -/
noncomputable def phiC : ℂ := (Real.goldenRatio : ℂ)

/-- The golden ratio satisfies `φ^2 = φ + 1`. -/
theorem phiC_sq : phiC ^ 2 = phiC + 1 := by
  sorry

/-- The ring embedding `ℤ[φ] → ℂ`, `a + b φ ↦ a + b (1 + √5)/2`. -/
noncomputable def zphiToC : ZPhi →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * phiC
  map_one' := by
    show ((1 : ZPhi).re : ℂ) + ((1 : ZPhi).im : ℂ) * phiC = 1
    rw [zre_one, zim_one]
    simp
  map_mul' u v := by
    simp only [zre_mul, zim_mul]
    push_cast
    linear_combination (-(↑u.im * ↑v.im) : ℂ) * phiC_sq
  map_zero' := by
    show ((0 : ZPhi).re : ℂ) + ((0 : ZPhi).im : ℂ) * phiC = 0
    rw [zre_zero, zim_zero]
    simp
  map_add' u v := by
    simp only [zre_add, zim_add]
    push_cast
    ring

/-- The nine characters of the imported table as complex class functions on `G120`. -/
noncomputable def chi (i : Fin 9) (g : G120) : ℂ := zphiToC (charSL2F5 i g)

/-- The virtual character `X = a U + b U' + c W + d V`, where `U, U', W, V` are the four faithful irreducible characters (rows `5, 6, 7, 8` of the table, degrees `2, 2, 4, 6`). -/
noncomputable def spinChar (a b c d : ℤ) (g : G120) : ℂ :=
  a * chi 5 g + b * chi 6 g + c * chi 7 g + d * chi 8 g

/-- Degree `N = 2a + 2b + 4c + 6d`. -/
def degree (a b c d : ℤ) : ℤ := 2 * a + 2 * b + 4 * c + 6 * d

/-- `Λ^j f` : `g ↦ λ_j` of the power sums `f (g ^ i)` (Adams operations `ψ^i`). -/
noncomputable def extPow (j : ℕ) (f : G120 → ℂ) (g : G120) : ℂ := lamSeq (fun i => f (g ^ i)) j

/-- `Sym^j f` : `g ↦ σ_j` of the power sums `f (g ^ i)`. -/
noncomputable def symPow (j : ℕ) (f : G120 → ℂ) (g : G120) : ℂ := symSeq (fun i => f (g ^ i)) j

/-- Tensor power `X^{⊗ j}`. -/
noncomputable def tensPow (j : ℕ) (f : G120 → ℂ) (g : G120) : ℂ := f g ^ j

end Paper3A

/-! ### From `Paper3A.Enum` -/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

open Finset

/-- The six degree-`8` seeds of the paper. -/
def sixSeeds : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 0, -1, 2), (-1, -1, 0, 2), (-1, 0, 1, 1), (0, -1, 1, 1), (-1, 1, 2, 0), (1, -1, 2, 0)]

end Paper3A

/-! ### From `Paper3A.Main` -/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

open Finset

/-- The restriction cone: five integer inequalities on the coefficients `(a, b, c, d)`. -/
def LocCone (a b c d : ℤ) : Prop :=
  0 ≤ d ∧ 0 ≤ c + d ∧ 0 ≤ a + c + d ∧ 0 ≤ b + c + d ∧ 0 ≤ a + b + d

end Paper3A

/-! ### From `Paper3A.MainRep` -/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Character of an actual finite-dimensional complex representation. -/
def IsRepChar (f : G120 → ℂ) : Prop := ∃ V : FDRep ℂ G120, V.character = f

/-- The hypothesis of Theorem 1(2) for a class function `f` of degree `N`: every tensor power and every symmetric power of order `j ≥ 2`, and every exterior power of order `2 ≤ j ≤ N - 2`, is the character of an actual representation. -/
def AllPowersRep (f : G120 → ℂ) (N : ℤ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → IsRepChar (tensPow j f)) ∧
  (∀ j : ℕ, 2 ≤ j → IsRepChar (symPow j f)) ∧
  (∀ j : ℕ, 2 ≤ j → (j : ℤ) ≤ N - 2 → IsRepChar (extPow j f))

end Paper3A

/-! ### From `Paper3A.LocalGenuine` -/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

open Finset

/-- Local genuineness: the restriction to every proper subgroup is the character of an actual
finite-dimensional complex representation. -/
def LocallyGenuine (f : G120 → ℂ) : Prop :=
  ∀ H : Subgroup G120, H ≠ ⊤ → ∃ V : FDRep ℂ H, ∀ h : H, V.character h = f h


/-- Proposition 5: `X` restricts to the character of an actual representation on every proper subgroup if and only if its coefficients lie in the restriction cone. -/
theorem locallyGenuine_iff_cone (a b c d : ℤ) :
    LocallyGenuine (spinChar a b c d) ↔ LocCone a b c d := by
  sorry

end Paper3A

/-! ### From `Paper3A.MainLocal` -/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Theorem 1(1): if `X` has positive degree, is not the character of a representation, is genuine on every proper subgroup, and has genuine exterior and symmetric squares, then its degree is at least `6`, and degree `6` forces `X = U + U' - W + V`. -/
theorem paper3A_theorem1_local (a b c d : ℤ) (hpos : 0 < degree a b c d)
    (hng : ¬ IsRepChar (spinChar a b c d)) (hloc : LocallyGenuine (spinChar a b c d))
    (hL2 : IsRepChar (extPow 2 (spinChar a b c d)))
    (hS2 : IsRepChar (symPow 2 (spinChar a b c d))) :
    6 ≤ degree a b c d ∧ (degree a b c d = 6 → a = 1 ∧ b = 1 ∧ c = -1 ∧ d = 1) := by
  sorry

/-- Theorem 1(1), the example of degree `6`: `U + U' - W + V` satisfies these hypotheses, its exterior cube is `3U + 3U' - W + 2V`, and that cube is not genuine. -/
theorem paper3A_theorem1_example_local :
    degree 1 1 (-1) 1 = 6 ∧ ¬ IsRepChar (spinChar 1 1 (-1) 1) ∧
    LocallyGenuine (spinChar 1 1 (-1) 1) ∧
    IsRepChar (extPow 2 (spinChar 1 1 (-1) 1)) ∧ IsRepChar (symPow 2 (spinChar 1 1 (-1) 1)) ∧
    extPow 3 (spinChar 1 1 (-1) 1) = spinChar 3 3 (-1) 2 ∧
    ¬ IsRepChar (extPow 3 (spinChar 1 1 (-1) 1)) := by
  sorry

/-- Theorem 1(2): if in addition all powers in `AllPowersRep` are genuine, then the degree is at least `8`, and in degree `8` the coefficients are one of six. -/
theorem paper3A_theorem2_local (a b c d : ℤ) (hpos : 0 < degree a b c d)
    (hng : ¬ IsRepChar (spinChar a b c d)) (hloc : LocallyGenuine (spinChar a b c d))
    (hall : AllPowersRep (spinChar a b c d) (degree a b c d)) :
    8 ≤ degree a b c d ∧ (degree a b c d = 8 → (a, b, c, d) ∈ sixSeeds) := by
  sorry

/-- Theorem 1(2), converse: in degree `8` the hypotheses hold exactly for the six coefficient vectors of `sixSeeds`. -/
theorem paper3A_theorem2_exactly_six_local (a b c d : ℤ) (hdeg : degree a b c d = 8) :
    (¬ IsRepChar (spinChar a b c d) ∧ LocallyGenuine (spinChar a b c d) ∧
      AllPowersRep (spinChar a b c d) (degree a b c d)) ↔ (a, b, c, d) ∈ sixSeeds := by
  sorry

/-- Theorem 1(3): for each of the six seeds and every `t ≥ 0`, the virtual character `X + t V` has degree `8 + 6 t` and satisfies the same hypotheses. -/
theorem paper3A_theorem3_local (a b c d : ℤ) (hs : (a, b, c, d) ∈ sixSeeds) (t : ℕ) :
    0 < degree a b c (d + t) ∧ degree a b c (d + t) = 8 + 6 * t ∧
      ¬ IsRepChar (spinChar a b c (d + t)) ∧ LocallyGenuine (spinChar a b c (d + t)) ∧
      AllPowersRep (spinChar a b c (d + t)) (degree a b c (d + t)) := by
  sorry

end Paper3A
