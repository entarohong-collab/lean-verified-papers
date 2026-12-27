module

public import Paper3A.CertV
-- imported only so that Lake compiles these memory-heavy files one after another
import Paper3A.CertSeed1

@[expose] public section


/-!
# Kernel certificates for the seed (-1, -1, 0, 2)
-/

namespace Paper3A

theorem seed2_lam : LamOK seed2 8 := by decide +kernel

theorem seed2_pal : PalOK seed2 8 := by decide +kernel

/-- `Sym^j X` genuine for `j ≥ 2`: finite differences of order `< 8` on every residue mod `60`. -/
theorem seed2_sym : SymCertOK seed2 (fun _ => 1) 8 2 := by decide +kernel

/-- `X · Sym^j V` genuine for `j ≥ 1`: finite differences of order `< 6` on every residue mod `60`. -/
theorem seed2_xsymV : SymCertOK vecV seed2 6 1 := by decide +kernel

theorem seed2_fin : SeedFinOK seed2 := by decide +kernel

theorem seed2_hyp : SeedHyp (classFn seed2) (classFn vecV) :=
  seedHyp_of seed2 seed2_lam seed2_pal seed2_sym seed2_xsymV seed2_fin

end Paper3A
