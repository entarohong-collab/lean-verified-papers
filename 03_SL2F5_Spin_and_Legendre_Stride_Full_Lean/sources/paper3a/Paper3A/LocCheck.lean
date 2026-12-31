module

public import Paper3A.LocData

@[expose] public section


/-!
# Kernel checks for local genuineness

All statements are closed by `decide +kernel` on the explicit data of `LocData`.

* `cls_tab` : the class table; `powClass_119` : `g ^ 119 = g⁻¹` stays in its class.
* `N_*`, `L_*` : `N = N_G(⟨x5⟩)` is closed under right multiplication by its generators `x5, yN`,
  every element of `N` is a word in them, and `L` is multiplicative along those steps,
  with trace `Lint` and no element of the classes `6A, 3A`.
* `T_*` : the same closure data for `T = N_G(Q8)`.
* `sum_N_*`, `sum_T_*` : the class sums over `N`, `T` used for the inner products.
* `cert1` : every element `x` of order 5 or 10 has a power `x ^ m = g x5 g⁻¹`.
* `certB` : for `y ∉ N`, `y x5 y⁻¹ = q ∈ Q` (`y x5 = q y`).
* `certQ` : for `q ∈ Q`, `S` and `T` are words in `x5, q`.
-/

namespace Paper3A

open SpecialLinearTwoF5Order120BinaryIcosahedralPerfectionAndSpinorCharacters

theorem cls_tab : ∀ k : Fin 120, sl2F5ClassIdx (sl2F5OfFin120 k) = clsTab k := by decide +kernel

theorem powClass_119 : ∀ c : Fin 9, powClass 119 c = c := by decide +kernel

/-! ## `N = N_G(⟨x5⟩)` and its representation `L` -/

theorem N_one : memN (ix 1) = true := by decide +kernel

theorem N_right : ∀ k : Fin 120, memN k = true →
    memN (ix (sl2F5OfFin120 k * x5)) = true ∧ memN (ix (sl2F5OfFin120 k * yN)) = true := by
  decide +kernel

theorem N_words : ∀ k : Fin 120, memN k = true → evalW x5 yN (wdN k) = sl2F5OfFin120 k := by
  decide +kernel

theorem L_one : Ld (ix 1) = ⟨1, 0, 0, 1⟩ := by decide +kernel

theorem L_right : ∀ k : Fin 120, memN k = true →
    Ld (ix (sl2F5OfFin120 k * x5)) = m2mul (Ld k) (Ld (ix x5)) ∧
      Ld (ix (sl2F5OfFin120 k * yN)) = m2mul (Ld k) (Ld (ix yN)) := by
  decide +kernel

theorem L_trace : ∀ k : Fin 120, memN k = true →
    (Ld k).p + (Ld k).s = Lint (clsTab k) ∧ (clsTab k).val ≠ 3 ∧ (clsTab k).val ≠ 4 := by
  decide +kernel

theorem N_wit : memN ⟨2, by decide⟩ = false := by decide

/-! ## `T = N_G(Q8)` -/

theorem T_one : memT (ix 1) = true := by decide +kernel

theorem T_right : ∀ k : Fin 120, memT k = true →
    memT (ix (sl2F5OfFin120 k * aT)) = true ∧ memT (ix (sl2F5OfFin120 k * bT)) = true := by
  decide +kernel

theorem T_words : ∀ k : Fin 120, memT k = true → evalW aT bT (wdT k) = sl2F5OfFin120 k := by
  decide +kernel

theorem T_wit : memT ⟨3, by decide⟩ = false := by decide

/-! ## Table identities on the classes met by the subgroups -/

/-- On the classes `1A, 2A, 4A, 6A, 3A`: `U' = U` and `V = U + W`. -/
theorem row_low : ∀ c : Fin 9, c.val ≤ 4 →
    charTableSL2F5 6 c = charTableSL2F5 5 c ∧
      charTableSL2F5 8 c = charTableSL2F5 5 c + charTableSL2F5 7 c := by
  decide +kernel

/-- Off the classes `6A, 3A`: `W = U + U'` and `V = U + U' + L`. -/
theorem row_N : ∀ c : Fin 9, c.val ≠ 3 → c.val ≠ 4 →
    charTableSL2F5 7 c = charTableSL2F5 5 c + charTableSL2F5 6 c ∧
      charTableSL2F5 8 c = charTableSL2F5 5 c + charTableSL2F5 6 c + LZ c := by
  decide +kernel

/-! ## Class sums over `N` and `T` -/

/-- `∑_{k ∈ mask} F (class k)`. -/
def sumMask (m : Fin 120 → Bool) (F : Fin 9 → ZPhi) : ZPhi :=
  ∑ k : Fin 120, if m k = true then F (clsTab k) else 0

def rw2 (i j : Fin 9) (c : Fin 9) : ZPhi := charTableSL2F5 i c * charTableSL2F5 j c

def rwL (i : Fin 9) (c : Fin 9) : ZPhi := charTableSL2F5 i c * LZ c

theorem sum_N_card : sumMask memN (fun _ => 1) = ⟨20, 0⟩ := by decide +kernel

theorem sum_N_U : sumMask memN (rw2 5 5) = ⟨20, 0⟩ ∧ sumMask memN (rw2 6 5) = ⟨0, 0⟩ ∧
    sumMask memN (rw2 7 5) = ⟨20, 0⟩ ∧ sumMask memN (rw2 8 5) = ⟨20, 0⟩ := by decide +kernel

theorem sum_N_U' : sumMask memN (rw2 5 6) = ⟨0, 0⟩ ∧ sumMask memN (rw2 6 6) = ⟨20, 0⟩ ∧
    sumMask memN (rw2 7 6) = ⟨20, 0⟩ ∧ sumMask memN (rw2 8 6) = ⟨20, 0⟩ := by decide +kernel

theorem sum_N_L : sumMask memN (rwL 5) = ⟨0, 0⟩ ∧ sumMask memN (rwL 6) = ⟨0, 0⟩ ∧
    sumMask memN (rwL 7) = ⟨0, 0⟩ ∧ sumMask memN (rwL 8) = ⟨40, 0⟩ := by decide +kernel

theorem sum_T_card : sumMask memT (fun _ => 1) = ⟨24, 0⟩ := by decide +kernel

theorem sum_T_U : sumMask memT (rw2 5 5) = ⟨24, 0⟩ ∧ sumMask memT (rw2 6 5) = ⟨24, 0⟩ ∧
    sumMask memT (rw2 7 5) = ⟨0, 0⟩ ∧ sumMask memT (rw2 8 5) = ⟨24, 0⟩ := by decide +kernel

theorem sum_T_W : sumMask memT (rw2 5 7) = ⟨0, 0⟩ ∧ sumMask memT (rw2 6 7) = ⟨0, 0⟩ ∧
    sumMask memT (rw2 7 7) = ⟨48, 0⟩ ∧ sumMask memT (rw2 8 7) = ⟨48, 0⟩ := by decide +kernel

/-! ## Sylow-type certificates -/

theorem cert1 : ∀ k : Fin 120, 5 ≤ (clsTab k).val →
    el (cg k) * x5 = sl2F5OfFin120 k ^ cm k * el (cg k) := by
  decide +kernel

theorem certB : ∀ k : Fin 120, memN k = false →
    memQ ⟨qConj k % 120, Nat.mod_lt _ (by decide)⟩ = true ∧
      sl2F5OfFin120 k * x5 = el (qConj k) * sl2F5OfFin120 k := by
  decide +kernel

theorem certQ : ∀ k : Fin 120, memQ k = true →
    evalW x5 (sl2F5OfFin120 k) (wQS k) = sl2F5GenS ∧
      evalW x5 (sl2F5OfFin120 k) (wQT k) = sl2F5GenT := by
  decide +kernel

end Paper3A
