module

public import Paper3A.Propagate

@[expose] public section


/-!
# Literal class vectors of the six degree-8 seeds and of `V`

Literal tables make the kernel certificates cheap; each is proved equal to the defining
combination `a U + b U' + c W + d V` of the imported character table.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

/-- `V = Sym^5 U` (row `8`). -/
def vecV : Fin 9 → ZPhi
  | 0 => ⟨6, 0⟩ | 1 => ⟨-6, 0⟩ | 2 => ⟨0, 0⟩ | 3 => ⟨0, 0⟩ | 4 => ⟨0, 0⟩
  | 5 => ⟨1, 0⟩ | 6 => ⟨1, 0⟩ | 7 => ⟨-1, 0⟩ | 8 => ⟨-1, 0⟩

/-- Seed `(0, 0, -1, 2)`. -/
def seed1 : Fin 9 → ZPhi
  | 0 => ⟨8, 0⟩ | 1 => ⟨-8, 0⟩ | 2 => ⟨0, 0⟩ | 3 => ⟨1, 0⟩ | 4 => ⟨-1, 0⟩
  | 5 => ⟨3, 0⟩ | 6 => ⟨3, 0⟩ | 7 => ⟨-3, 0⟩ | 8 => ⟨-3, 0⟩

/-- Seed `(-1, -1, 0, 2)`. -/
def seed2 : Fin 9 → ZPhi
  | 0 => ⟨8, 0⟩ | 1 => ⟨-8, 0⟩ | 2 => ⟨0, 0⟩ | 3 => ⟨-2, 0⟩ | 4 => ⟨2, 0⟩
  | 5 => ⟨3, 0⟩ | 6 => ⟨3, 0⟩ | 7 => ⟨-3, 0⟩ | 8 => ⟨-3, 0⟩

/-- Seed `(-1, 0, 1, 1)`. -/
def seed3 : Fin 9 → ZPhi
  | 0 => ⟨8, 0⟩ | 1 => ⟨-8, 0⟩ | 2 => ⟨0, 0⟩ | 3 => ⟨-2, 0⟩ | 4 => ⟨2, 0⟩
  | 5 => ⟨0, 1⟩ | 6 => ⟨1, -1⟩ | 7 => ⟨0, -1⟩ | 8 => ⟨-1, 1⟩

/-- Seed `(0, -1, 1, 1)`. -/
def seed4 : Fin 9 → ZPhi
  | 0 => ⟨8, 0⟩ | 1 => ⟨-8, 0⟩ | 2 => ⟨0, 0⟩ | 3 => ⟨-2, 0⟩ | 4 => ⟨2, 0⟩
  | 5 => ⟨1, -1⟩ | 6 => ⟨0, 1⟩ | 7 => ⟨-1, 1⟩ | 8 => ⟨0, -1⟩

/-- Seed `(-1, 1, 2, 0)`. -/
def seed5 : Fin 9 → ZPhi
  | 0 => ⟨8, 0⟩ | 1 => ⟨-8, 0⟩ | 2 => ⟨0, 0⟩ | 3 => ⟨-2, 0⟩ | 4 => ⟨2, 0⟩
  | 5 => ⟨-3, 2⟩ | 6 => ⟨-1, -2⟩ | 7 => ⟨3, -2⟩ | 8 => ⟨1, 2⟩

/-- Seed `(1, -1, 2, 0)`. -/
def seed6 : Fin 9 → ZPhi
  | 0 => ⟨8, 0⟩ | 1 => ⟨-8, 0⟩ | 2 => ⟨0, 0⟩ | 3 => ⟨-2, 0⟩ | 4 => ⟨2, 0⟩
  | 5 => ⟨-1, -2⟩ | 6 => ⟨-3, 2⟩ | 7 => ⟨1, 2⟩ | 8 => ⟨3, -2⟩

theorem vecV_eq : vecV = charTableSL2F5 8 := by
  funext k; revert k; decide +kernel

theorem seed1_eq : seed1 = spinVec 0 0 (-1) 2 := by
  funext k; revert k; decide +kernel
theorem seed2_eq : seed2 = spinVec (-1) (-1) 0 2 := by
  funext k; revert k; decide +kernel
theorem seed3_eq : seed3 = spinVec (-1) 0 1 1 := by
  funext k; revert k; decide +kernel
theorem seed4_eq : seed4 = spinVec 0 (-1) 1 1 := by
  funext k; revert k; decide +kernel
theorem seed5_eq : seed5 = spinVec (-1) 1 2 0 := by
  funext k; revert k; decide +kernel
theorem seed6_eq : seed6 = spinVec 1 (-1) 2 0 := by
  funext k; revert k; decide +kernel

theorem classFn_vecV : classFn vecV = chi 8 := by
  rw [vecV_eq]; rfl

end Paper3A
