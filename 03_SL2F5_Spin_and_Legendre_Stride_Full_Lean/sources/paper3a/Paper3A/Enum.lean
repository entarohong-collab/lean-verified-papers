module

public import Paper3A.Propagate

@[expose] public section


/-!
# Finite enumeration of the restriction cone in degrees `≤ 8` (paper §2)

The cone `d ≥ 0, c + d ≥ 0, a + c + d ≥ 0, b + c + d ≥ 0, a + b + d ≥ 0` is parametrized by
`A = a + c + d`, `B = b + c + d`, `C = c + d`, `D = d` with `A + B + D = n = N / 2` and
`2 C ≤ n`.  For every such point with `0 < n ≤ 4` the kernel evaluates `X`, `Λ² X`, `Sym² X`,
`Λ³ X` on the nine classes and checks the statement `EnumCase`.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
open Finset

/-- `σ_2 = p_1 ^ 2 - λ_2`. -/
theorem symSeq_two (p : ℕ → ℂ) : symSeq p 2 = p 1 ^ 2 - lamSeq p 2 := by
  have h1 := symSeq_succ p 1
  have h2 := lamSeq_succ p 1
  norm_num [sum_range_succ, symSeq_one, symSeq_zero, lamSeq_one, lamSeq_zero] at h1 h2
  linear_combination (h1 + h2) / 2

theorem symPow_two (f : G120 → ℂ) (g : G120) : symPow 2 f g = f g * f g - extPow 2 f g := by
  unfold symPow extPow
  rw [symSeq_two]
  simp only [pow_one]
  ring

theorem extPow_classFn_newton (F : Fin 9 → ZPhi) (J : ℕ) (hok : ∀ c, NewtonOK F c J) (j : ℕ)
    (hj : j ≤ J) : extPow j (classFn F) = classFn (fun c => lamZ F c J j) := by
  funext g
  simp only [extPow, classFn_pow_apply]
  exact lam_classFn F _ J (hok _) j hj

def lam2v (F : Fin 9 → ZPhi) (c : Fin 9) : ZPhi := lamZ F c 3 2
def lam3v (F : Fin 9 → ZPhi) (c : Fin 9) : ZPhi := lamZ F c 3 3
def sym2v (F : Fin 9 → ZPhi) (c : Fin 9) : ZPhi := F c * F c - lamZ F c 3 2

theorem sym2_classFn (F : Fin 9 → ZPhi) (hok : ∀ c, NewtonOK F c 3) :
    symPow 2 (classFn F) = classFn (sym2v F) := by
  funext g
  rw [symPow_two, extPow_classFn_newton F 3 hok 2 (by norm_num)]
  simp [classFn, sym2v, map_sub, map_mul]

/-- `X`, `Λ² X`, `Sym² X` do not all behave as in Theorem (1). -/
def T1Fail (F : Fin 9 → ZPhi) : Prop :=
  genB F = true ∨ genB (lam2v F) = false ∨ genB (sym2v F) = false

instance (F : Fin 9 → ZPhi) : Decidable (T1Fail F) := by unfold T1Fail; infer_instance

/-- The six degree-`8` seeds of the paper. -/
def sixSeeds : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 0, -1, 2), (-1, -1, 0, 2), (-1, 0, 1, 1), (0, -1, 1, 1), (-1, 1, 2, 0), (1, -1, 2, 0)]

/-- What the kernel checks at one cone point of half-degree `n`. -/
def EnumCase (a b c d : ℤ) (n : ℕ) : Prop :=
  (∀ k : Fin 9, NewtonOK (spinVec a b c d) k 3) ∧
  (n ≤ 1 → genB (spinVec a b c d) = true ∨ genB (sym2v (spinVec a b c d)) = false) ∧
  (n ≤ 3 → T1Fail (spinVec a b c d) ∨ (n = 3 ∧ a = 1 ∧ b = 1 ∧ c = -1 ∧ d = 1)) ∧
  (T1Fail (spinVec a b c d) ∨ (3 ≤ n ∧ genB (lam3v (spinVec a b c d)) = false) ∨
    (n = 4 ∧ (a, b, c, d) ∈ sixSeeds))

instance (a b c d : ℤ) (n : ℕ) : Decidable (EnumCase a b c d n) := by
  unfold EnumCase; infer_instance

/-- One cone point `(A, B, C, D)`. -/
def EnumPt (A B C D : ℕ) : Prop :=
  A + B + D ≤ 4 → 2 * C ≤ A + B + D → 0 < A + B + D →
    EnumCase ((A : ℤ) - C) ((B : ℤ) - C) ((C : ℤ) - D) (D : ℤ) (A + B + D)

instance (A B C D : ℕ) : Decidable (EnumPt A B C D) := by
  unfold EnumPt; infer_instance

/-- The finite enumeration of the cone in degrees `2, 4, 6, 8`. -/
theorem enum_check : ∀ A, A < 5 → ∀ B, B < 5 → ∀ C, C < 3 → ∀ D, D < 5 → EnumPt A B C D := by
  decide +kernel

end Paper3A
