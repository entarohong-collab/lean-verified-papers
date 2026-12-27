module

public import Paper3A.CertV
-- imported only so that Lake compiles these memory-heavy files one after another
import Paper3A.CertSeed2

@[expose] public section


/-!
# Kernel certificates for the seed (-1, 0, 1, 1)
-/

namespace Paper3A

theorem seed3_lam : LamOK seed3 8 := by decide +kernel

theorem seed3_pal : PalOK seed3 8 := by decide +kernel

/-- `Sym^j X` genuine for `j ≥ 2`: finite differences of order `< 8` on every residue mod `60`. -/
theorem seed3_sym : SymCertOK seed3 (fun _ => 1) 8 2 := by decide +kernel

/-- `X · Sym^j V` genuine for `j ≥ 1`: finite differences of order `< 6` on every residue mod `60`. -/
theorem seed3_xsymV : SymCertOK vecV seed3 6 1 := by decide +kernel

theorem seed3_fin : SeedFinOK seed3 := by decide +kernel

theorem seed3_hyp : SeedHyp (classFn seed3) (classFn vecV) :=
  seedHyp_of seed3 seed3_lam seed3_pal seed3_sym seed3_xsymV seed3_fin

end Paper3A
