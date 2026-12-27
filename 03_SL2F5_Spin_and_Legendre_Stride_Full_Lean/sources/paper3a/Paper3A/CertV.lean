module

public import Paper3A.Data

@[expose] public section


/-!
# Kernel certificates for `V`, and assembly of `SeedHyp` from per-seed certificates
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters
open Finset

theorem lamV_ok : LamOK vecV 6 := by decide +kernel

theorem palV_ok : PalOK vecV 6 := by decide +kernel

/-- `Sym^j V` is genuine for all `j ≥ 0` (finite-difference certificate, `D = 6`). -/
theorem symV_ok : SymCertOK vecV (fun _ => 1) 6 0 := by decide +kernel

theorem lamV_gen_check : ∀ q, q < 7 → genB (fun c => lamZ vecV c 6 q) = true := by decide +kernel

theorem genV_check : genB vecV = true := by decide +kernel

theorem V_genuine : IsGenuine (classFn vecV) := isGenuine_classFn_of_genB _ genV_check

theorem lamV_genuine : ∀ q, q ≤ 6 → IsGenuine (extPow q (classFn vecV)) := by
  intro q hq
  rw [extPow_classFn_le vecV 6 lamV_ok q hq]
  exact isGenuine_classFn_of_genB _ (lamV_gen_check q (by omega))

theorem symV_genuine : ∀ j, IsGenuine (symPow j (classFn vecV)) := fun j =>
  symPow_genuine vecV 6 0 (by norm_num) (by norm_num) (by norm_num) lamV_ok symV_ok j (Nat.zero_le j)

/-- The finite checks needed for one seed `F` (class vector of `X`). -/
def SeedFinOK (F : Fin 9 → ZPhi) : Prop :=
  genB (fun c => F c * F c) = true ∧
  genB (fun c => F c * F c * F c) = true ∧
  genB (fun c => F c * vecV c) = true ∧
  (∀ q, q < 5 → genB (fun c => F c * lamZ vecV c 6 (q + 1)) = true) ∧
  (∀ j, j < 5 → genB (fun c => lamZ F c 8 (j + 2)) = true) ∧
  genB (fun c => lamZ F c 8 2 * vecV c + 2 * F c) = true ∧
  genB (fun c => lamZ F c 8 2 * vecV c + F c) = true

instance (F : Fin 9 → ZPhi) : Decidable (SeedFinOK F) := by
  unfold SeedFinOK; infer_instance

theorem zphiToC_two : zphiToC 2 = 2 := by
  rw [zphiToC_apply, show (2 : ZPhi).re = 2 from rfl, show (2 : ZPhi).im = 0 from rfl]
  simp

theorem classFn_mul (F G : Fin 9 → ZPhi) (g : G120) :
    classFn (fun c => F c * G c) g = classFn F g * classFn G g := by
  simp [classFn, map_mul]

/-- Assembly: the five kernel-checked propositions give all hypotheses of the propagation. -/
theorem seedHyp_of (F : Fin 9 → ZPhi) (hl : LamOK F 8) (hp : PalOK F 8)
    (hs : SymCertOK F (fun _ => 1) 8 2) (hxs : SymCertOK vecV F 6 1) (hf : SeedFinOK F) :
    SeedHyp (classFn F) (classFn vecV) := by
  obtain ⟨h2, h3, hxv, hxl, hlx, hl2v2, hl2v⟩ := hf
  refine
    { palX := pal_extPow F 8 hl hp
      palV := pal_extPow vecV 6 lamV_ok palV_ok
      genV := V_genuine
      symX := symPow_genuine F 8 2 (by norm_num) (by norm_num) (by norm_num) hl hs
      symV := symV_genuine
      xSymV := mul_symPow_genuine vecV F 6 1 (by norm_num) (by norm_num) (by norm_num) lamV_ok hxs
      x2 := ?_
      x3 := ?_
      xV := ?_
      xLamV := ?_
      lamV := lamV_genuine
      lamX := ?_
      l2V2X := ?_
      l2VX := ?_ }
  · exact (isGenuine_classFn_of_genB _ h2).congr (fun g => classFn_mul F F g)
  · exact (isGenuine_classFn_of_genB _ h3).congr (fun g => by simp [classFn, map_mul])
  · exact (isGenuine_classFn_of_genB _ hxv).congr (fun g => classFn_mul F vecV g)
  · intro q hq1 hq5
    have := isGenuine_classFn_of_genB _ (hxl (q - 1) (by omega))
    refine this.congr (fun g => ?_)
    rw [extPow_classFn_le vecV 6 lamV_ok q (by omega), show q - 1 + 1 = q by omega]
    exact classFn_mul F _ g
  · intro j hj2 hj6
    rw [extPow_classFn_le F 8 hl j (by omega)]
    have := hlx (j - 2) (by omega)
    rw [show j - 2 + 2 = j by omega] at this
    exact isGenuine_classFn_of_genB _ this
  · refine (isGenuine_classFn_of_genB _ hl2v2).congr (fun g => ?_)
    rw [extPow_classFn_le F 8 hl 2 (by norm_num)]
    simp [classFn, map_mul, map_add, zphiToC_two]
  · refine (isGenuine_classFn_of_genB _ hl2v).congr (fun g => ?_)
    rw [extPow_classFn_le F 8 hl 2 (by norm_num)]
    simp [classFn, map_mul, map_add]

end Paper3A
