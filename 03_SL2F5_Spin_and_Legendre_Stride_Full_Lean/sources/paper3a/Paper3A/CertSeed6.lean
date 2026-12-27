module

public import Paper3A.CertV
-- imported only so that Lake compiles these memory-heavy files one after another
import Paper3A.CertSeed5

@[expose] public section


/-!
# Kernel certificates for the seed (1, -1, 2, 0)
-/

namespace Paper3A

theorem seed6_lam : LamOK seed6 8 := by decide +kernel

theorem seed6_pal : PalOK seed6 8 := by decide +kernel

/-- `Sym^j X` genuine for `j ≥ 2`: finite differences of order `< 8` on every residue mod `60`. -/
theorem seed6_sym : SymCertOK seed6 (fun _ => 1) 8 2 := by decide +kernel

/-- `X · Sym^j V` genuine for `j ≥ 1`: finite differences of order `< 6` on every residue mod `60`. -/
theorem seed6_xsymV : SymCertOK vecV seed6 6 1 := by decide +kernel

theorem seed6_fin : SeedFinOK seed6 := by decide +kernel

theorem seed6_hyp : SeedHyp (classFn seed6) (classFn vecV) :=
  seedHyp_of seed6 seed6_lam seed6_pal seed6_sym seed6_xsymV seed6_fin

end Paper3A
