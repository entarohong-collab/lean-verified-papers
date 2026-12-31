module

public import Paper3A.LocalGenuine

@[expose] public section


/-!
# Paper 3A, main theorem (1), (2), (3), in the manuscript's form

The hypothesis "`X` restricts genuinely to every proper subgroup of `G`" is
`LocallyGenuine X` : for every subgroup `H ≠ ⊤` there is `V : FDRep ℂ H` with
`V.character h = X h` for all `h ∈ H`; "genuine" on `G` is `IsRepChar` (character of some
`V : FDRep ℂ G120`).  Both are about actual representations; by `locallyGenuine_iff_cone`
the local hypothesis is equivalent to the cone `LocCone` used in `Main` / `MainRep`.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- Theorem (1). -/
theorem paper3A_theorem1_local (a b c d : ℤ) (hpos : 0 < degree a b c d)
    (hng : ¬ IsRepChar (spinChar a b c d)) (hloc : LocallyGenuine (spinChar a b c d))
    (hL2 : IsRepChar (extPow 2 (spinChar a b c d)))
    (hS2 : IsRepChar (symPow 2 (spinChar a b c d))) :
    6 ≤ degree a b c d ∧ (degree a b c d = 6 → a = 1 ∧ b = 1 ∧ c = -1 ∧ d = 1) :=
  paper3A_theorem1_rep a b c d hpos hng ((locallyGenuine_iff_cone a b c d).1 hloc) hL2 hS2

/-- Theorem (1), the degree-6 example `U + U' - W + V` and its exterior cube `(3, 3, -1, 2)`. -/
theorem paper3A_theorem1_example_local :
    degree 1 1 (-1) 1 = 6 ∧ ¬ IsRepChar (spinChar 1 1 (-1) 1) ∧
    LocallyGenuine (spinChar 1 1 (-1) 1) ∧
    IsRepChar (extPow 2 (spinChar 1 1 (-1) 1)) ∧ IsRepChar (symPow 2 (spinChar 1 1 (-1) 1)) ∧
    extPow 3 (spinChar 1 1 (-1) 1) = spinChar 3 3 (-1) 2 ∧
    ¬ IsRepChar (extPow 3 (spinChar 1 1 (-1) 1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := paper3A_theorem1_example_rep
  exact ⟨h1, h2, (locallyGenuine_iff_cone _ _ _ _).2 h3, h4, h5, h6, h7⟩

/-- Theorem (2). -/
theorem paper3A_theorem2_local (a b c d : ℤ) (hpos : 0 < degree a b c d)
    (hng : ¬ IsRepChar (spinChar a b c d)) (hloc : LocallyGenuine (spinChar a b c d))
    (hall : AllPowersRep (spinChar a b c d) (degree a b c d)) :
    8 ≤ degree a b c d ∧ (degree a b c d = 8 → (a, b, c, d) ∈ sixSeeds) :=
  paper3A_theorem2_rep a b c d hpos hng ((locallyGenuine_iff_cone a b c d).1 hloc) hall

/-- Theorem (2), "exactly six": at degree 8 the conditions hold iff `(a, b, c, d)` is a seed. -/
theorem paper3A_theorem2_exactly_six_local (a b c d : ℤ) (hdeg : degree a b c d = 8) :
    (¬ IsRepChar (spinChar a b c d) ∧ LocallyGenuine (spinChar a b c d) ∧
      AllPowersRep (spinChar a b c d) (degree a b c d)) ↔ (a, b, c, d) ∈ sixSeeds := by
  rw [locallyGenuine_iff_cone]
  exact paper3A_theorem2_exactly_six_rep a b c d hdeg

/-- Theorem (3): every `X + tV` (`t ≥ 0`) over a seed satisfies the same conditions. -/
theorem paper3A_theorem3_local (a b c d : ℤ) (hs : (a, b, c, d) ∈ sixSeeds) (t : ℕ) :
    0 < degree a b c (d + t) ∧ degree a b c (d + t) = 8 + 6 * t ∧
      ¬ IsRepChar (spinChar a b c (d + t)) ∧ LocallyGenuine (spinChar a b c (d + t)) ∧
      AllPowersRep (spinChar a b c (d + t)) (degree a b c (d + t)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := paper3A_theorem3_rep a b c d hs t
  exact ⟨h1, h2, h3, (locallyGenuine_iff_cone _ _ _ _).2 h4, h5⟩

end Paper3A
