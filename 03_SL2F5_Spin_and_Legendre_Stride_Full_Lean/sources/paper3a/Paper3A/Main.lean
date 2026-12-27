module

public import Paper3A.Enum
public import Paper3A.CertSeed1
public import Paper3A.CertSeed2
public import Paper3A.CertSeed3
public import Paper3A.CertSeed4
public import Paper3A.CertSeed5
public import Paper3A.CertSeed6

@[expose] public section


/-!
# Paper 3A, main theorem (1), (2), (3)

Objects (all on the actual group `G120 = SL₂(ZMod 5)` of the imported package):

* `chi i` (`i : Fin 9`): the nine class functions of the imported character table, valued in `ℂ`
  through `ℤ[φ] → ℂ`, `φ ↦ (1 + √5) / 2`.  The package proves that they are class functions on
  `G120` and orthonormal; that they are the characters of actual representations is *not* proved
  there (see `RECORD.md`).
* `IsGenuine f` : `f` is a `ℕ`-combination of the nine `chi i`.
* `spinChar a b c d = a U + b U' + c W + d V` (rows `5, 6, 7, 8`), `degree = 2a + 2b + 4c + 6d`.
* `tensPow j f g = f g ^ j`; `extPow j f`, `symPow j f` are `λ_j`, `σ_j` of the power sums
  `i ↦ f (g ^ i)` (Adams operations), i.e. Newton's identities — the `λ`-ring operations of the paper.
* `LocCone a b c d` : the five inequalities that the paper (§2) proves equivalent to
  "restricts genuinely to every proper subgroup" (that equivalence is *not* formalized here).
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
open Finset

/-- The restriction cone of the paper (§2). -/
def LocCone (a b c d : ℤ) : Prop :=
  0 ≤ d ∧ 0 ≤ c + d ∧ 0 ≤ a + c + d ∧ 0 ≤ b + c + d ∧ 0 ≤ a + b + d

/-- Hypothesis of Theorem (2): all tensor and symmetric powers of order `≥ 2`, and the exterior
powers of order `2 … N - 2`, are genuine. -/
def AllPowersGenuine (f : G120 → ℂ) (N : ℤ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → IsGenuine (tensPow j f)) ∧
  (∀ j : ℕ, 2 ≤ j → IsGenuine (symPow j f)) ∧
  (∀ j : ℕ, 2 ≤ j → (j : ℤ) ≤ N - 2 → IsGenuine (extPow j f))

theorem cone_param (a b c d : ℤ) (h : LocCone a b c d) (hN : degree a b c d ≤ 8)
    (hpos : 0 < degree a b c d) :
    ∃ A B C D : ℕ, A < 5 ∧ B < 5 ∧ C < 3 ∧ D < 5 ∧
      (A : ℤ) - C = a ∧ (B : ℤ) - C = b ∧ (C : ℤ) - D = c ∧ (D : ℤ) = d ∧
      degree a b c d = 2 * ((A + B + D : ℕ) : ℤ) ∧ 2 * C ≤ A + B + D ∧ 0 < A + B + D := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold degree at hN hpos ⊢
  refine ⟨(a + c + d).toNat, (b + c + d).toNat, (c + d).toNat, d.toNat, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `degree a b c d` is the degree `X(1)` of `X = a U + b U' + c W + d V`. -/
theorem spinChar_one (a b c d : ℤ) : spinChar a b c d 1 = (degree a b c d : ℂ) := by
  have h1 : sl2F5ClassIdx (1 : G120) = 0 := by decide +kernel
  have e5 : charTableSL2F5 5 0 = 2 := by decide +kernel
  have e6 : charTableSL2F5 6 0 = 2 := by decide +kernel
  have e7 : charTableSL2F5 7 0 = 4 := by decide +kernel
  have e8 : charTableSL2F5 8 0 = 6 := by decide +kernel
  have h2 : spinVec a b c d 0 = ((degree a b c d : ℤ) : ZPhi) := by
    unfold spinVec degree
    rw [e5, e6, e7, e8]
    push_cast
    ring
  rw [spinChar_eq, classFn, h1, h2, map_intCast]

theorem genB_of_genuine (F : Fin 9 → ZPhi) (h : IsGenuine (classFn F)) : genB F = true :=
  (genuine_iff_genB F).1 h

theorem genB_false_of_not_genuine (F : Fin 9 → ZPhi) (h : ¬ IsGenuine (classFn F)) :
    genB F = false := by
  cases hb : genB F
  · rfl
  · exact absurd ((genuine_iff_genB F).2 hb) h

/-- Theorem (1). -/
theorem paper3A_theorem1 (a b c d : ℤ) (hpos : 0 < degree a b c d)
    (hng : ¬ IsGenuine (spinChar a b c d)) (hloc : LocCone a b c d)
    (hL2 : IsGenuine (extPow 2 (spinChar a b c d))) (hS2 : IsGenuine (symPow 2 (spinChar a b c d))) :
    6 ≤ degree a b c d ∧ (degree a b c d = 6 → a = 1 ∧ b = 1 ∧ c = -1 ∧ d = 1) := by
  by_cases hN : degree a b c d ≤ 6
  · obtain ⟨A, B, C, D, hA, hB, hC, hD, ea, eb, ec, ed, edeg, h2C, hn0⟩ :=
      cone_param a b c d hloc (by omega) hpos
    have E := enum_check A hA B hB C hC D hD (by omega) h2C hn0
    rw [ea, eb, ec, ed] at E
    obtain ⟨hok, _, E1, _⟩ := E
    rw [spinChar_eq] at hng hL2 hS2
    rw [extPow_classFn_newton _ 3 hok 2 (by norm_num)] at hL2
    rw [sym2_classFn _ hok] at hS2
    have hX := genB_false_of_not_genuine _ hng
    have hl2 : genB (lam2v (spinVec a b c d)) = true := genB_of_genuine _ hL2
    have hs2 := genB_of_genuine _ hS2
    rcases E1 (by omega) with hf | ⟨hn3, rfl, rfl, rfl, rfl⟩
    · exfalso
      rcases hf with hf | hf | hf
      · rw [hX] at hf; exact absurd hf (by decide)
      · rw [hl2] at hf; exact absurd hf (by decide)
      · rw [hs2] at hf; exact absurd hf (by decide)
    · exact ⟨by unfold degree; norm_num, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨by omega, fun h => absurd h (by omega)⟩

/-- Theorem (1), the example: `(1, 1, -1, 1)` satisfies the hypotheses, and
`Λ³ X = (3, 3, -1, 2)` is not genuine. -/
theorem example_newton : ∀ k : Fin 9, NewtonOK (spinVec 1 1 (-1) 1) k 3 := by decide +kernel

theorem example_checks :
    genB (spinVec 1 1 (-1) 1) = false ∧ genB (lam2v (spinVec 1 1 (-1) 1)) = true ∧
    genB (sym2v (spinVec 1 1 (-1) 1)) = true ∧
    (∀ k : Fin 9, lam3v (spinVec 1 1 (-1) 1) k = spinVec 3 3 (-1) 2 k) ∧
    genB (spinVec 3 3 (-1) 2) = false := by
  decide +kernel

theorem paper3A_theorem1_example :
    degree 1 1 (-1) 1 = 6 ∧ ¬ IsGenuine (spinChar 1 1 (-1) 1) ∧ LocCone 1 1 (-1) 1 ∧
    IsGenuine (extPow 2 (spinChar 1 1 (-1) 1)) ∧ IsGenuine (symPow 2 (spinChar 1 1 (-1) 1)) ∧
    extPow 3 (spinChar 1 1 (-1) 1) = spinChar 3 3 (-1) 2 ∧
    ¬ IsGenuine (extPow 3 (spinChar 1 1 (-1) 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := example_checks
  have e3 : extPow 3 (spinChar 1 1 (-1) 1) = spinChar 3 3 (-1) 2 := by
    rw [spinChar_eq, spinChar_eq, extPow_classFn_newton _ 3 example_newton 3 le_rfl]
    congr 1
    funext k
    exact h4 k
  refine ⟨by unfold degree; norm_num, ?_, ?_, ?_, ?_, e3, ?_⟩
  · rw [spinChar_eq, genuine_iff_genB, h1]; decide
  · unfold LocCone; norm_num
  · rw [spinChar_eq, extPow_classFn_newton _ 3 example_newton 2 (by norm_num)]
    exact (genuine_iff_genB _).2 h2
  · rw [spinChar_eq, sym2_classFn _ example_newton]
    exact (genuine_iff_genB _).2 h3
  · rw [e3, spinChar_eq, genuine_iff_genB, h5]; decide

/-- Theorem (2). -/
theorem paper3A_theorem2 (a b c d : ℤ) (hpos : 0 < degree a b c d)
    (hng : ¬ IsGenuine (spinChar a b c d)) (hloc : LocCone a b c d)
    (hall : AllPowersGenuine (spinChar a b c d) (degree a b c d)) :
    8 ≤ degree a b c d ∧ (degree a b c d = 8 → (a, b, c, d) ∈ sixSeeds) := by
  by_cases hN : degree a b c d ≤ 8
  · obtain ⟨A, B, C, D, hA, hB, hC, hD, ea, eb, ec, ed, edeg, h2C, hn0⟩ :=
      cone_param a b c d hloc hN hpos
    have E := enum_check A hA B hB C hC D hD (by omega) h2C hn0
    rw [ea, eb, ec, ed] at E
    obtain ⟨hok, E0, _, E2⟩ := E
    have hS2 := hall.2.1 2 le_rfl
    have hng' := hng
    rw [spinChar_eq] at hng' hS2
    rw [sym2_classFn _ hok] at hS2
    have hX := genB_false_of_not_genuine _ hng'
    have hs2 := genB_of_genuine _ hS2
    by_cases hn1 : A + B + D ≤ 1
    · exfalso
      rcases E0 hn1 with hf | hf
      · rw [hX] at hf; exact absurd hf (by decide)
      · rw [hs2] at hf; exact absurd hf (by decide)
    have hL2 := hall.2.2 2 le_rfl (by omega)
    rw [spinChar_eq, extPow_classFn_newton _ 3 hok 2 (by norm_num)] at hL2
    have hl2 : genB (lam2v (spinVec a b c d)) = true := genB_of_genuine _ hL2
    rcases E2 with hf | ⟨hn3, hl3⟩ | ⟨hn4, hmem⟩
    · exfalso
      rcases hf with hf | hf | hf
      · rw [hX] at hf; exact absurd hf (by decide)
      · rw [hl2] at hf; exact absurd hf (by decide)
      · rw [hs2] at hf; exact absurd hf (by decide)
    · exfalso
      have hL3 := hall.2.2 3 (by norm_num) (by omega)
      rw [spinChar_eq, extPow_classFn_newton _ 3 hok 3 le_rfl] at hL3
      have h3 : genB (lam3v (spinVec a b c d)) = true := genB_of_genuine _ hL3
      rw [h3] at hl3
      exact absurd hl3 (by decide)
    · exact ⟨by omega, fun _ => hmem⟩
  · exact ⟨by omega, fun h => absurd h (by omega)⟩

/-- Coefficients of a spin vector in the table basis. -/
theorem spinVec_comb (a b c d : ℤ) :
    spinVec a b c d = fun k => ∑ i, ((![0, 0, 0, 0, 0, a, b, c, d] i : ℤ) : ZPhi) *
      charTableSL2F5 i k := by
  funext k
  simp [spinVec, Fin.sum_univ_succ, add_assoc]

theorem not_genuine_of_neg (a b c d : ℤ) (h : a < 0 ∨ b < 0 ∨ c < 0 ∨ d < 0) :
    ¬ IsGenuine (spinChar a b c d) := by
  rw [spinChar_eq, genuine_iff, spinVec_comb]
  intro hall
  have key : ∀ l : Fin 9, 0 ≤ (![0, 0, 0, 0, 0, a, b, c, d] l : ℤ) := by
    intro l
    have := (hall l).2.1
    rw [multZ_comb, zre_mul, zre_intCast, zim_intCast, zim_120, mul_zero, add_zero, zre_120]
      at this
    omega
  have k5 := key 5
  have k6 := key 6
  have k7 := key 7
  have k8 := key 8
  simp at k5 k6 k7 k8
  omega

/-- Conclusion of Theorem (3) for one seed and one `t`. -/
def Thm3Concl (a b c d : ℤ) (t : ℕ) : Prop :=
  degree a b c (d + t) = 8 + 6 * t ∧ ¬ IsGenuine (spinChar a b c (d + t)) ∧
    LocCone a b c (d + t) ∧ AllPowersGenuine (spinChar a b c (d + t)) (degree a b c (d + t))

theorem thm3_of_seed (a b c d : ℤ) (F : Fin 9 → ZPhi) (hF : F = spinVec a b c d)
    (H : SeedHyp (classFn F) (classFn vecV)) (hneg : a < 0 ∨ b < 0 ∨ c < 0)
    (hloc : LocCone a b c d) (hdeg : degree a b c d = 8) (t : ℕ) : Thm3Concl a b c d t := by
  have hY : spinChar a b c (d + t) = Yt (classFn F) (classFn vecV) t := by
    funext g
    rw [Yt, hF, ← spinChar_eq, classFn_vecV]
    simp only [spinChar]
    push_cast
    ring
  have hdeg' : degree a b c (d + t) = 8 + 6 * t := by
    unfold degree at hdeg ⊢
    linarith
  obtain ⟨hT, hS, hE⟩ := H.propagate t
  refine ⟨hdeg', not_genuine_of_neg _ _ _ _ (by omega), ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hloc
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rw [hY, hdeg']
    refine ⟨hT, hS, fun j hj2 hjN => hE j hj2 (by omega)⟩

/-- Theorem (3): every seed of (2) and every `t ≥ 0` give `X + t V` of degree `8 + 6 t`
satisfying all hypotheses of (2) while remaining nongenuine. -/
theorem paper3A_theorem3 (a b c d : ℤ) (hs : (a, b, c, d) ∈ sixSeeds) (t : ℕ) :
    0 < degree a b c (d + t) ∧ Thm3Concl a b c d t := by
  suffices h : Thm3Concl a b c d t by
    refine ⟨?_, h⟩
    rw [h.1]
    positivity
  simp only [sixSeeds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact thm3_of_seed _ _ _ _ seed1 seed1_eq seed1_hyp (by norm_num)
      (by unfold LocCone; norm_num) (by unfold degree; norm_num) t
  · exact thm3_of_seed _ _ _ _ seed2 seed2_eq seed2_hyp (by norm_num)
      (by unfold LocCone; norm_num) (by unfold degree; norm_num) t
  · exact thm3_of_seed _ _ _ _ seed3 seed3_eq seed3_hyp (by norm_num)
      (by unfold LocCone; norm_num) (by unfold degree; norm_num) t
  · exact thm3_of_seed _ _ _ _ seed4 seed4_eq seed4_hyp (by norm_num)
      (by unfold LocCone; norm_num) (by unfold degree; norm_num) t
  · exact thm3_of_seed _ _ _ _ seed5 seed5_eq seed5_hyp (by norm_num)
      (by unfold LocCone; norm_num) (by unfold degree; norm_num) t
  · exact thm3_of_seed _ _ _ _ seed6 seed6_eq seed6_hyp (by norm_num)
      (by unfold LocCone; norm_num) (by unfold degree; norm_num) t

/-- Theorem (2), completeness at degree `8`: the six seeds are exactly the solutions. -/
theorem paper3A_theorem2_exactly_six (a b c d : ℤ) (hdeg : degree a b c d = 8) :
    (¬ IsGenuine (spinChar a b c d) ∧ LocCone a b c d ∧
      AllPowersGenuine (spinChar a b c d) (degree a b c d)) ↔ (a, b, c, d) ∈ sixSeeds := by
  constructor
  · rintro ⟨hng, hloc, hall⟩
    exact (paper3A_theorem2 a b c d (by omega) hng hloc hall).2 hdeg
  · intro hs
    obtain ⟨_, _, hng, hloc, hall⟩ := paper3A_theorem3 a b c d hs 0
    simp only [Nat.cast_zero, add_zero] at hng hloc hall
    exact ⟨hng, hloc, hall⟩

end Paper3A
