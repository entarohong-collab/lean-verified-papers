module

public import Paper3A.Main
public import Paper3A.RepBridge

@[expose] public section


/-!
# Paper 3A, main theorem (1), (2), (3), stated with actual representations

`IsRepChar f` : `f` is the character of a finite-dimensional complex representation of `G120`
(Mathlib `FDRep ℂ G120`).  By `isGenuine_iff_rep` it coincides with `IsGenuine f`, so the main
theorems hold verbatim with "genuine" read as "character of an actual representation".
The spin basis `U, U', W, V` (`chi 5 … chi 8`) consists of characters of explicit representations
(`RepBridge`: `U` from `SL₂(F₅) ≅ 2I ⊂ ℍ`, `U'` its Galois conjugate, `W = Sym³ U`, `V = U' ⊗ Sym² U`).
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Character of an actual finite-dimensional complex representation. -/
def IsRepChar (f : G120 → ℂ) : Prop := ∃ V : FDRep ℂ G120, V.character = f

theorem isRepChar_eq : IsRepChar = IsGenuine :=
  funext fun f => propext (isGenuine_iff_rep f).symm

def AllPowersRep (f : G120 → ℂ) (N : ℤ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → IsRepChar (tensPow j f)) ∧
  (∀ j : ℕ, 2 ≤ j → IsRepChar (symPow j f)) ∧
  (∀ j : ℕ, 2 ≤ j → (j : ℤ) ≤ N - 2 → IsRepChar (extPow j f))

theorem allPowersRep_eq : AllPowersRep = AllPowersGenuine := by
  unfold AllPowersRep AllPowersGenuine
  rw [isRepChar_eq]

/-- The table rows are the characters of the explicit representations `Wrep i`. -/
theorem rows_are_rep_chars : ∀ i : Fin 9, IsRepChar (chi i) :=
  fun i => ⟨Wrep i, chi_is_rep_char i⟩

/-- Theorem (1), representation form. -/
theorem paper3A_theorem1_rep (a b c d : ℤ) (hpos : 0 < degree a b c d)
    (hng : ¬ IsRepChar (spinChar a b c d)) (hloc : LocCone a b c d)
    (hL2 : IsRepChar (extPow 2 (spinChar a b c d)))
    (hS2 : IsRepChar (symPow 2 (spinChar a b c d))) :
    6 ≤ degree a b c d ∧ (degree a b c d = 6 → a = 1 ∧ b = 1 ∧ c = -1 ∧ d = 1) := by
  rw [isRepChar_eq] at hng hL2 hS2
  exact paper3A_theorem1 a b c d hpos hng hloc hL2 hS2

/-- Theorem (1), the example, representation form. -/
theorem paper3A_theorem1_example_rep :
    degree 1 1 (-1) 1 = 6 ∧ ¬ IsRepChar (spinChar 1 1 (-1) 1) ∧ LocCone 1 1 (-1) 1 ∧
    IsRepChar (extPow 2 (spinChar 1 1 (-1) 1)) ∧ IsRepChar (symPow 2 (spinChar 1 1 (-1) 1)) ∧
    extPow 3 (spinChar 1 1 (-1) 1) = spinChar 3 3 (-1) 2 ∧
    ¬ IsRepChar (extPow 3 (spinChar 1 1 (-1) 1)) := by
  rw [isRepChar_eq]
  exact paper3A_theorem1_example

/-- Theorem (2), representation form. -/
theorem paper3A_theorem2_rep (a b c d : ℤ) (hpos : 0 < degree a b c d)
    (hng : ¬ IsRepChar (spinChar a b c d)) (hloc : LocCone a b c d)
    (hall : AllPowersRep (spinChar a b c d) (degree a b c d)) :
    8 ≤ degree a b c d ∧ (degree a b c d = 8 → (a, b, c, d) ∈ sixSeeds) := by
  rw [isRepChar_eq] at hng
  rw [allPowersRep_eq] at hall
  exact paper3A_theorem2 a b c d hpos hng hloc hall

/-- Theorem (3), representation form. -/
theorem paper3A_theorem3_rep (a b c d : ℤ) (hs : (a, b, c, d) ∈ sixSeeds) (t : ℕ) :
    0 < degree a b c (d + t) ∧ degree a b c (d + t) = 8 + 6 * t ∧
      ¬ IsRepChar (spinChar a b c (d + t)) ∧ LocCone a b c (d + t) ∧
      AllPowersRep (spinChar a b c (d + t)) (degree a b c (d + t)) := by
  rw [isRepChar_eq, allPowersRep_eq]
  exact paper3A_theorem3 a b c d hs t

/-- Theorem (2), "exactly six", representation form. -/
theorem paper3A_theorem2_exactly_six_rep (a b c d : ℤ) (hdeg : degree a b c d = 8) :
    (¬ IsRepChar (spinChar a b c d) ∧ LocCone a b c d ∧
      AllPowersRep (spinChar a b c d) (degree a b c d)) ↔ (a, b, c, d) ∈ sixSeeds := by
  rw [isRepChar_eq, allPowersRep_eq]
  exact paper3A_theorem2_exactly_six a b c d hdeg

end Paper3A
