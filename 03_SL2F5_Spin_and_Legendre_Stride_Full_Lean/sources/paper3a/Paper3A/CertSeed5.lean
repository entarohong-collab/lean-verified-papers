module

public import Paper3A.CertV
-- imported only so that Lake compiles these memory-heavy files one after another
import Paper3A.CertSeed4

@[expose] public section


/-!
# Kernel certificates for the seed (-1, 1, 2, 0)
-/

namespace Paper3A

theorem seed5_lam : LamOK seed5 8 := by decide +kernel

theorem seed5_pal : PalOK seed5 8 := by decide +kernel

/-- `Sym^j X` genuine for `j ≥ 2`: finite differences of order `< 8` on every residue mod `60`. -/
theorem seed5_sym : SymCertOK seed5 (fun _ => 1) 8 2 := by decide +kernel

/-- `X · Sym^j V` genuine for `j ≥ 1`: finite differences of order `< 6` on every residue mod `60`. -/
theorem seed5_xsymV : SymCertOK vecV seed5 6 1 := by decide +kernel

theorem seed5_fin : SeedFinOK seed5 := by decide +kernel

theorem seed5_hyp : SeedHyp (classFn seed5) (classFn vecV) :=
  seedHyp_of seed5 seed5_lam seed5_pal seed5_sym seed5_xsymV seed5_fin

end Paper3A
