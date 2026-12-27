module

public import StrideSwar

@[expose] public section


/-!
# Paper 3B — the example `p = 13`: `K(13,h) = 5, 3, 3, 3, 2, 3` for `h = 1, …, 6`

Upper bounds: `coreCheck` with the exact lane bounds (`g = 2`, lane `m` is `h = 2^m`).
Lower bounds: `T_h(j1) - T_h(j2)` evaluated by a scalar loop proved equal to `T`.
-/

namespace LegendreStride.Swar

open Finset LegendreStride

/-- `∑_{v=u}^{u+k-1} tbl[h v mod p]`. -/
noncomputable def tAux (p tbl h : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ acc => acc)
    (fun _ ih u acc => ih (Nat.add u 1) (Nat.add acc (dig tbl (Nat.mod (Nat.mul h u) p))))

noncomputable def tS (p tbl h j : Nat) : Nat := tAux p tbl h j 1 0

theorem tAux_eq (p tbl h : ℕ) : ∀ k u acc,
    tAux p tbl h k u acc = acc + ∑ v ∈ Ico u (u + k), dig tbl (h * v % p) := by
  intro k
  induction k with
  | zero => intro u acc; simp [tAux]
  | succ k ih =>
    intro u acc
    have e : tAux p tbl h (k + 1) u acc = tAux p tbl h k (u + 1) (acc + dig tbl (h * u % p)) := rfl
    rw [e, ih, sum_eq_sum_Ico_succ_bot (by omega : u < u + (k + 1)),
      show u + (k + 1) = u + 1 + k by ring]
    ring

variable {p : ℕ} [hp : Fact p.Prime]

theorem tS_T (hp2 : p ≠ 2) {tbl : ℕ} (hS : checkS p tbl = true) (h j : ℕ) :
    (tS p tbl h j : ℤ) = T p (h : ZMod p) j + 64 * j := by
  unfold tS; rw [tAux_eq, zero_add]
  have e1 : Ico 1 (1 + j) = Icc 1 j := by ext v; simp only [mem_Ico, mem_Icc]; omega
  rw [e1]
  unfold T
  push_cast
  have e : ∀ v ∈ Icc 1 j, ((dig tbl (h * v % p) : ℕ) : ℤ) = S p ((h : ZMod p) * (v : ZMod p)) + 64 := by
    intro v _
    rw [(checkS_sound hp2 hS _ (Nat.mod_lt _ hp.out.pos)).1]
    congr 2
    rw [ZMod.natCast_mod, Nat.cast_mul]
  rw [sum_congr rfl e, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Lower bound `K(p,h) ≥ val` from two positions. -/
noncomputable def lowCheck (p h j1 j2 val : Nat) : Bool :=
  Nat.blt j1 p && Nat.blt j2 p &&
  Nat.beq (Nat.add (tS p (mkS p) h j1) (Nat.mul 64 j2)) (Nat.add (Nat.add (tS p (mkS p) h j2) (Nat.mul 64 j1)) val)

theorem low_sound (hp2 : p ≠ 2) (hS : checkS p (mkS p) = true) {h j1 j2 val : ℕ}
    (hc : lowCheck p h j1 j2 val = true) : (val : ℤ) ≤ K p (h : ZMod p) := by
  unfold lowCheck at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
  obtain ⟨⟨hj1, hj2⟩, heq⟩ := hc
  have e1 := tS_T hp2 hS h j1
  have e2 := tS_T hp2 hS h j2
  have heq' : ((tS p (mkS p) h j1 : ℕ) : ℤ) + 64 * j2 = (tS p (mkS p) h j2 : ℤ) + 64 * j1 + val := by
    exact_mod_cast heq
  unfold K
  have a := Finset.le_sup' (T p (h : ZMod p)) (mem_range.mpr hj1)
  have b := Finset.inf'_le (T p (h : ZMod p)) (mem_range.mpr hj2)
  linarith

/-- Exact lane bounds for `p = 13`, `g = 2`: lane `m` is `h = 2^m mod 13`. -/
noncomputable def bd13 (m : Nat) : Nat := List.getD [5, 3, 3, 2, 3, 3, 5, 3, 3, 2, 3, 3] m 0

theorem ex13_upper : coreCheck 13 2 0x400340014000400240034005400040024002400140004000 bd13 = true := by
  decide +kernel

theorem ex13_lower :
    (lowCheck 13 1 5 0 5 && lowCheck 13 2 9 0 3 && lowCheck 13 3 1 8 3 && lowCheck 13 4 1 6 3 &&
      lowCheck 13 5 6 0 2 && lowCheck 13 6 7 0 3) = true := by
  decide +kernel

/-- **The example of the abstract**: at `p = 13`, `K(13,h)` for `h = 1, …, 6` is `5, 3, 3, 3, 2, 3`. -/
theorem example13 (hp13 : p = 13) :
    K p 1 = 5 ∧ K p 2 = 3 ∧ K p 3 = 3 ∧ K p 4 = 3 ∧ K p 5 = 2 ∧ K p 6 = 3 := by
  subst hp13
  have hp2 : (13 : ℕ) ≠ 2 := by norm_num
  have hS : checkS 13 (mkS 13) = true := by
    have hc := ex13_upper
    unfold coreCheck at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.1.1.1.1.1.1.1.1
  obtain ⟨-, hbd⟩ := core_sound hp2 ex13_upper
  have hlow := ex13_lower
  simp only [Bool.and_eq_true] at hlow
  obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩ := hlow
  have u1 := hbd 0 (by norm_num)
  have u2 := hbd 1 (by norm_num)
  have u3 := hbd 4 (by norm_num)
  have u4 := hbd 2 (by norm_num)
  have u5 := hbd 9 (by norm_num)
  have u6 := hbd 5 (by norm_num)
  have e1 : ((2 : ℕ) : ZMod 13) ^ 0 = ((1 : ℕ) : ZMod 13) := by rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']; norm_num
  have e2 : ((2 : ℕ) : ZMod 13) ^ 1 = ((2 : ℕ) : ZMod 13) := by rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']; norm_num
  have e3 : ((2 : ℕ) : ZMod 13) ^ 4 = ((3 : ℕ) : ZMod 13) := by rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']; norm_num
  have e4 : ((2 : ℕ) : ZMod 13) ^ 2 = ((4 : ℕ) : ZMod 13) := by rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']; norm_num
  have e5 : ((2 : ℕ) : ZMod 13) ^ 9 = ((5 : ℕ) : ZMod 13) := by rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']; norm_num
  have e6 : ((2 : ℕ) : ZMod 13) ^ 5 = ((6 : ℕ) : ZMod 13) := by rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']; norm_num
  rw [e1] at u1; rw [e2] at u2; rw [e3] at u3; rw [e4] at u4; rw [e5] at u5; rw [e6] at u6
  have v1 := low_sound hp2 hS l1
  have v2 := low_sound hp2 hS l2
  have v3 := low_sound hp2 hS l3
  have v4 := low_sound hp2 hS l4
  have v5 := low_sound hp2 hS l5
  have v6 := low_sound hp2 hS l6
  simp only [Nat.cast_ofNat, Nat.cast_one] at u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6
  have b0 : bd13 0 = 5 := rfl
  have b1 : bd13 1 = 3 := rfl
  have b4 : bd13 4 = 3 := rfl
  have b2 : bd13 2 = 3 := rfl
  have b9 : bd13 9 = 2 := rfl
  have b5 : bd13 5 = 3 := rfl
  rw [b0] at u1; rw [b1] at u2; rw [b4] at u3; rw [b2] at u4; rw [b9] at u5; rw [b5] at u6
  push_cast at u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end LegendreStride.Swar
