module

public import Paper3A.CertV

@[expose] public section


/-!
# Kernel certificates for the seed (0, 0, -1, 2)
-/

namespace Paper3A

theorem seed1_lam : LamOK seed1 8 := by decide +kernel

theorem seed1_pal : PalOK seed1 8 := by decide +kernel

/-- `Sym^j X` genuine for `j ≥ 2`: finite differences of order `< 8` on every residue mod `60`. -/
theorem seed1_sym : SymCertOK seed1 (fun _ => 1) 8 2 := by decide +kernel

/-- `X · Sym^j V` genuine for `j ≥ 1`: finite differences of order `< 6` on every residue mod `60`. -/
theorem seed1_xsymV : SymCertOK vecV seed1 6 1 := by decide +kernel

theorem seed1_fin : SeedFinOK seed1 := by decide +kernel

theorem seed1_hyp : SeedHyp (classFn seed1) (classFn vecV) :=
  seedHyp_of seed1 seed1_lam seed1_pal seed1_sym seed1_xsymV seed1_fin

end Paper3A
