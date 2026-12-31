module

public import Paper3A.CertV
-- imported only so that Lake compiles these memory-heavy files one after another
import Paper3A.CertSeed3

@[expose] public section


/-!
# Kernel certificates for the seed (0, -1, 1, 1)
-/

namespace Paper3A

theorem seed4_lam : LamOK seed4 8 := by decide +kernel

theorem seed4_pal : PalOK seed4 8 := by decide +kernel

/-- `Sym^j X` genuine for `j ≥ 2`: finite differences of order `< 8` on every residue mod `60`. -/
theorem seed4_sym : SymCertOK seed4 (fun _ => 1) 8 2 := by decide +kernel

/-- `X · Sym^j V` genuine for `j ≥ 1`: finite differences of order `< 6` on every residue mod `60`. -/
theorem seed4_xsymV : SymCertOK vecV seed4 6 1 := by decide +kernel

theorem seed4_fin : SeedFinOK seed4 := by decide +kernel

theorem seed4_hyp : SeedHyp (classFn seed4) (classFn vecV) :=
  seedHyp_of seed4 seed4_lam seed4_pal seed4_sym seed4_xsymV seed4_fin

end Paper3A
