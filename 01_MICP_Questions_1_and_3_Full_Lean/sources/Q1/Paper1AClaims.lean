import TwoColor
import Mathlib.Data.Set.Card

/-!
# Paper 1A: Kernel verification of three additional claims

Target: Paper 1A manuscript (Theorems 4.1, 5.1, Proposition 4.2, Lemma 1.4).
Imports `PellMidpoint`, `PellBands`, and `TwoColor`.

1. Sharpness of Theorem 4.1: max forbidden-midpoint family size in `T` is exactly 2.
2. Proposition 4.2: the reversed quantifier statement is false.
3. Theorem 5.1: non-representability without closedness of `K` and with arbitrary real vector space `F`.
      Proved via the general form of Lemma 1.4.
      Uses the exact inequality `m + m^D <= m^{D+1} + 1` (valid for all `D >= 0`, including `D = 0`).

-/

universe u

namespace Paper1A
open Lift PellMid PellWide
noncomputable section
set_option maxHeartbeats 2000000

/-- Local `midpoint` instance matching `PellMid` and `PellWide`. -/
local instance : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)

/-! ## Claim 1. Sharpness of Theorem 4.1 -/

theorem loss_zero : loss 0 = 1/8 := by
  have lo : 4/(denom 0 : ℝ) ≤ loss 0 := loss_prefix (by unfold size; omega)
  have e : (denom 0 : ℝ) = 32 := by norm_num [denom]
  rw [e] at lo
  exact le_antisymm (loss_bound 0) (by linarith)

theorem h_zero : PellWide.h 0 = 7/8 := by
  unfold PellWide.h
  rw [loss_zero, t_zero]
  norm_num

theorem tip_zero : PellWide.tip 0 = (1, 7/8) := by
  unfold PellWide.tip
  rw [t_zero, h_zero]

/-- The witness point `q = (3/4, 9/16)`. -/
def capPoint : Plane := (3/4, 9/16)

theorem capPoint_mem : capPoint ∈ T :=
  ⟨boxed.mpr (by norm_num [capPoint]), .inl (by norm_num [cap, capPoint])⟩

theorem midpoint_value : midpoint ℝ (PellWide.tip 0) capPoint = (7/8, 23/32) := by
  rw [← mid_std, tip_zero]
  norm_num [PellMid.mid, capPoint]

theorem literal_out : ((7/8:ℝ), (23/32:ℝ)) ∉ T := by
  apply PellWide.hole 0
  · rw [t_zero]; norm_num
  · rw [h_zero]; norm_num
  · norm_num

theorem midpoint_out : midpoint ℝ (PellWide.tip 0) capPoint ∉ T := by
  rw [midpoint_value]
  exact literal_out

theorem tip_ne_capPoint : PellWide.tip 0 ≠ capPoint := by
  rw [tip_zero]
  norm_num [capPoint]

/-- Explicit points and midpoint witnessing sharpness in Theorem 4.1. -/
theorem T_sharp_literal :
    ((1:ℝ), (7/8:ℝ)) ∈ T ∧ ((3/4:ℝ), (9/16:ℝ)) ∈ T ∧
      midpoint ℝ ((1:ℝ), (7/8:ℝ)) ((3/4:ℝ), (9/16:ℝ)) = ((7/8:ℝ), (23/32:ℝ)) ∧
      ((7/8:ℝ), (23/32:ℝ)) ∉ T := by
  refine ⟨?_, capPoint_mem, ?_, ?_⟩
  · rw [← tip_zero]
    exact tip_in 0
  · rw [← tip_zero]
    exact midpoint_value
  · exact literal_out

lemma pair_forbidden {X : Set Plane} {p q : Plane} (o : midpoint ℝ p q ∉ X) :
    ∀ a ∈ ({p, q} : Set Plane), ∀ b ∈ ({p, q} : Set Plane), a ≠ b → midpoint ℝ a b ∉ X := by
  intro a ha b hb ab
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl ab
  · exact o
  · rw [midpoint_comm]
    exact o
  · exact absurd rfl ab

lemma pair_card {p q : Plane} (ne : p ≠ q) : Nat.card ({p, q} : Set Plane) = 2 := by
  rw [Nat.card_coe_set_eq, Set.ncard_pair ne]

/-- A single forbidden-midpoint pair refutes `MidpointBound X 1`. -/
theorem pair_family {X : Set Plane} {p q : Plane} (hp : p ∈ X) (hq : q ∈ X) (ne : p ≠ q)
    (o : midpoint ℝ p q ∉ X) : ¬ MidpointBound X 1 := by
  intro hb
  have c := (hb _ (Set.insert_subset hp (Set.singleton_subset_iff.mpr hq))
    (pair_forbidden o)).2
  rw [pair_card ne] at c
  omega

/-- Sharpness of Theorem 4.1 via `MidpointBound`: 2 holds and 1 fails. -/
theorem exactly_two : MidpointBound T 2 ∧ ¬ MidpointBound T 1 :=
  ⟨midpoint_bound, pair_family (tip_in 0) capPoint_mem tip_ne_capPoint midpoint_out⟩

/-- Set of cardinalities of finite forbidden-midpoint families. -/
def ForbiddenSizes (X : Set Plane) : Set ℕ :=
  {w | ∃ R : Set Plane, R ⊆ X ∧ (∀ p ∈ R, ∀ q ∈ R, p ≠ q → midpoint ℝ p q ∉ X) ∧
    R.Finite ∧ Nat.card R = w}

/-- Sharpness of Theorem 4.1: the maximum forbidden-midpoint family size is exactly 2. -/
theorem max_forbidden_family_eq_two : IsGreatest (ForbiddenSizes T) 2 := by
  refine ⟨⟨{PellWide.tip 0, capPoint},
    Set.insert_subset (tip_in 0) (Set.singleton_subset_iff.mpr capPoint_mem),
    pair_forbidden midpoint_out, Set.toFinite _, pair_card tip_ne_capPoint⟩, ?_⟩
  rintro w ⟨R, sub, bad, _, rfl⟩
  exact (midpoint_bound R sub bad).2

/-! ## Claim 2. Proposition 4.2 (quantifier order) -/

/-- A fixed coloring `c` is safe on `[delta, 1 - delta]`. `SafeBand X delta n <-> exists c, SafeFor X c delta`. -/
def SafeFor (X : Set Plane) {n : ℕ} (c : X → Fin n) (δ : ℝ) : Prop :=
  ∀ p q : X, c p = c q → ∀ a b : ℝ, δ ≤ a → δ ≤ b → a+b=1 → a • p.val + b • q.val ∈ X

theorem safeBand_iff (X : Set Plane) (δ : ℝ) (n : ℕ) :
    SafeBand X δ n ↔ ∃ c : X → Fin n, SafeFor X c δ := Iff.rfl

/-- Window exclusion: for `0 < b`, `2b <= ell_i`, and `i < j`, `(1-b) v_i + b v_j` is outside `T`. -/
theorem tip_mix_out {i j : ℕ} (lt : i < j) {b : ℝ} (b0 : 0 < b) (bl : 2*b ≤ loss i) :
    (1-b) • PellWide.tip i + b • PellWide.tip j ∉ T := by
  have b1 : b ≤ 1/16 := by linarith [loss_bound i]
  have w : (1-b) * PellWide.h i + b * PellWide.h j < PellWide.h i := by
    nlinarith only [mul_lt_mul_of_pos_left (h_strict lt) b0]
  have x : t i/10 < (1-b)*t i+b*t j := by
    nlinarith only [mul_le_mul_of_nonneg_right b1 (t_pos i).le,t_pos i,mul_pos b0 (t_pos j)]
  apply PellWide.hole i _ x w
  change (1-b)*PellWide.h i + b*PellWide.h j < ((1-b)*t i + b*t j)^2
  have aux : 1-loss i ≤ (1-b)^2 := by nlinarith [sq_nonneg b]
  have z : 0 ≤ (1-b)*t i := mul_nonneg (by linarith) (t_pos i).le
  apply lt_of_lt_of_le w
  have l : PellWide.h i ≤ ((1-b)*t i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right aux (by positivity)
  exact l.trans (pow_le_pow_left₀ z (le_add_of_nonneg_right (mul_pos b0 (t_pos j)).le) 2)

/-- Proposition 4.2: no single finite coloring is safe for all `delta in (0, 1/2]`. -/
theorem reversed_quantifier_false :
    ¬ ∃ n : ℕ, ∃ c : T → Fin n, ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → SafeFor T c δ := by
  rintro ⟨n, c, hc⟩
  have key : ∀ a b : ℕ, a < b →
      c ⟨PellWide.tip a, tip_in a⟩ = c ⟨PellWide.tip b, tip_in b⟩ → False := by
    intro a b lt same
    have β0 : 0 < loss a / 2 := half_pos (loss_pos a)
    have βh : loss a / 2 ≤ 1/2 := by linarith [loss_bound a]
    have mem := hc (loss a / 2) β0 βh ⟨PellWide.tip a, tip_in a⟩ ⟨PellWide.tip b, tip_in b⟩
      same (1 - loss a / 2) (loss a / 2) (by linarith) le_rfl (by ring)
    exact tip_mix_out lt β0 (by linarith) mem
  obtain ⟨i, j, ne, e⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => c ⟨PellWide.tip k, tip_in k⟩)
  rcases lt_or_gt_of_ne ne with hl | hl
  · exact key i j hl e
  · exact key j i hl e.symm

/-- Per-coloring formulation: for every `n, c`, some `delta in (0, 1/2]` fails. -/
theorem each_coloring_fails (n : ℕ) (c : T → Fin n) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ¬ SafeFor T c δ := by
  by_contra hne
  exact reversed_quantifier_false ⟨n, c, fun δ h1 h2 =>
    Classical.byContradiction fun hs => hne ⟨δ, h1, h2, hs⟩⟩

/-- Theorem 4.1 (`forall delta, exists c`) contrasted with Proposition 4.2 (`not exists c, forall delta`). -/
theorem quantifier_order :
    (∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∃ c : T → Fin n, SafeFor T c δ) ∧
    ¬ (∃ n : ℕ, ∃ c : T → Fin n, ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → SafeFor T c δ) :=
  ⟨fun δ pos => every_band δ pos, reversed_quantifier_false⟩

/-! ## Claim 3. General Lemma 1.4 and wide Theorem 5.1 -/

lemma grid_integral {d m : ℕ} (hm : 0 < m) (u v : Witness d)
    (same : ∀ r, u r % (m:ℤ) = v r % (m:ℤ)) (k : ℕ) :
    ∃ w : Witness d, embed w = (1-(k:ℝ)/m) • embed u + ((k:ℝ)/m) • embed v := by
  have dv : ∀ r, (m:ℤ) ∣ v r - u r := fun r => Int.ModEq.dvd (same r)
  choose g hg using dv
  refine ⟨fun r => u r + k * g r, ?_⟩
  funext r
  have mR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : (v r : ℝ) - u r = m * g r := by exact_mod_cast hg r
  have hv : (v r : ℝ) = u r + m * g r := by linarith
  have c : (k:ℝ)/m * (m * g r) = k * g r := by field_simp
  simp only [embed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [hv]
  linear_combination (-1:ℝ) * c

/-- Lemma 1.4: any set `X` represented by a convex set `K` (not assumed closed) with arbitrary real vector space `F`
        passes the residue test `R(X, d)` (`|Fin d -> Fin m| = m^d`). -/
theorem residue_necessary {d : ℕ} {F : Type u} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × Code d) × F)) (X : Set Plane) (cv : Convex ℝ K) (rep : Realizes K X)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : X → (Fin d → Fin m), ∀ p q : X, c p = c q → ∀ k : ℕ, k ≤ m →
      (1 - (k:ℝ)/m) • p.val + ((k:ℝ)/m) • q.val ∈ X := by
  choose z y mem using fun p : X => (rep p.val).mp p.property
  have pos : 0 < (m:ℤ) := by omega
  let code : X → (Fin d → Fin m) := fun p r =>
    ⟨((z p r) % (m:ℤ)).toNat, by
      have := Int.emod_lt_of_pos (z p r) pos
      have := Int.emod_nonneg (z p r) pos.ne'
      omega⟩
  refine ⟨code, ?_⟩
  intro p q same k hk
  have res : ∀ r, z p r % (m:ℤ) = z q r % (m:ℤ) := by
    intro r
    have e := congrArg Fin.val (congrFun same r)
    simp only [code] at e
    have a := Int.emod_nonneg (z p r) pos.ne'
    have b := Int.emod_nonneg (z q r) pos.ne'
    omega
  obtain ⟨w, ew⟩ := grid_integral (by omega) (z p) (z q) res k
  have mR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have kR : (k:ℝ)/m ≤ 1 := by rw [div_le_one mR]; exact_mod_cast hk
  have cm := cv (mem p) (mem q) (by linarith : (0:ℝ) ≤ 1-(k:ℝ)/m)
    (div_nonneg (Nat.cast_nonneg k) mR.le : (0:ℝ) ≤ (k:ℝ)/m) (by ring)
  apply (rep _).mpr
  refine ⟨w, (1-(k:ℝ)/m) • y p + ((k:ℝ)/m) • y q, ?_⟩
  rw [ew]
  exact cm

/-- Corollary of Lemma 1.4: `N` points with pairwise forbidden divisions satisfy `N <= m^d`. -/
theorem forbidden_count {d : ℕ} {F : Type u} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × Code d) × F)) (X : Set Plane) (cv : Convex ℝ K) (rep : Realizes K X)
    {m N : ℕ} (hm : 2 ≤ m) (P : Fin N → Plane) (mem : ∀ i, P i ∈ X)
    (bad : ∀ i j : Fin N, i < j →
      ∃ k : ℕ, k ≤ m ∧ (1 - (k:ℝ)/m) • P i + ((k:ℝ)/m) • P j ∉ X) :
    N ≤ m^d := by
  obtain ⟨c, hc⟩ := residue_necessary K X cv rep m hm
  have inj : Function.Injective (fun i : Fin N => c ⟨P i, mem i⟩) := by
    intro i j e
    by_contra ne
    rcases lt_or_gt_of_ne ne with hl | hl
    · obtain ⟨k, hk, o⟩ := bad i j hl
      exact o (hc ⟨P i, mem i⟩ ⟨P j, mem j⟩ e k hk)
    · obtain ⟨k, hk, o⟩ := bad j i hl
      exact o (hc ⟨P j, mem j⟩ ⟨P i, mem i⟩ e.symm k hk)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

/-- The unshifted inequality `m + m^D <= m^{D+1}` fails at `D = 0` for every `m`. -/
theorem tex_step_false_D0 (m : ℕ) : ¬ (m + m^0 ≤ m^(0+1)) := by
  rw [pow_zero, zero_add, pow_one]
  omega

/-- Valid inequality: for `m >= 1`, `m + m^D <= m^{D+1} + 1` for all `D`. -/
theorem tex_step_fixed (m D : ℕ) (hm : 1 ≤ m) : m + m^D ≤ m^(D+1) + 1 := by
  obtain ⟨a, ha⟩ : ∃ a, m^D = a + 1 := ⟨m^D - 1, by have := Nat.one_le_pow D m hm; omega⟩
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ, ha, hk]
  nlinarith [Nat.zero_le (a*k)]

/-- Corrected bound chain: for `D = N + d` and `m = m_D`, `N + m^d < m + m^D <= m^{D+1} + 1 = B_D`. -/
theorem tex_chain_fixed (N d : ℕ) :
    N + denom (N+d) ^ d < denom (N+d) + denom (N+d) ^ (N+d) ∧
    denom (N+d) + denom (N+d) ^ (N+d) ≤ size (N+d) := by
  have a : N + 2 ≤ denom (N+d) := by unfold denom; omega
  have g : denom (N+d) ^ d ≤ denom (N+d) ^ (N+d) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  unfold size
  exact tex_step_fixed _ _ (by omega)

/-- Wide non-representability in Theorem 5.1: for all `N, d`, any real vector space `F`,
        and any convex `K` (not assumed closed), via `forbidden_count`. -/
theorem cut_not_wide (N : ℕ) {d : ℕ} {F : Type u} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × Code d) × F)) (cv : Convex ℝ K) : ¬ Realizes K (PellTail.cut N) := by
  intro rep
  have hm : 2 ≤ denom (N+d) := by unfold denom; omega
  have bad : ∀ i j : Fin (denom (N+d) ^ d + 1), i < j → ∃ k : ℕ, k ≤ denom (N+d) ∧
      (1 - (k:ℝ)/((denom (N+d) : ℕ) : ℝ)) • PellWide.tip (N + i.val) +
        ((k:ℝ)/((denom (N+d) : ℕ) : ℝ)) • PellWide.tip (N + j.val) ∉ PellTail.cut N := by
    intro i j lt
    refine ⟨1, by omega, fun inX => ?_⟩
    have lt' : N + i.val < N + j.val := Nat.add_lt_add_left lt N
    have r : N + i.val < size (N+d) :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) N) (PellTail.room N d)
    apply out (N+d) lt' r
    have hw : weight (N+d) = ((1:ℕ):ℝ)/((denom (N+d) : ℕ) : ℝ) := by
      unfold weight
      rw [Nat.cast_one]
    rw [hw]
    exact inX.1
  have := forbidden_count K (PellTail.cut N) cv rep hm (fun i => PellWide.tip (N + i.val))
    (fun _ => PellTail.tip_tail (Nat.le_add_right N _)) bad
  omega

/-- Wide Theorem 5.1 with the exact cutoff `N` defining `X_delta = T cap (P cup {x <= t_N})`. -/
theorem theorem_5_1_wide {δ : ℝ} (pos : 0 < δ) (N : ℕ) (s : ∀ i ≥ N, loss i ≤ δ^2/2) :
    PellTail.cut N ⊆ T ∧ IsCompact (PellTail.cut N) ∧ StarConvex ℝ (0,1) (PellTail.cut N) ∧
      SafeBand (PellTail.cut N) δ 2 ∧
      ∀ (d : ℕ) (F : Type u) [AddCommGroup F] [Module ℝ F] (K : Set ((Plane × Code d) × F)),
        Convex ℝ K → ¬ Realizes K (PellTail.cut N) :=
  ⟨Set.inter_subset_left, PellTail.compact N, PellTail.star N, PellTail.two N pos s,
    fun _ _ _ _ K cv => cut_not_wide N K cv⟩

theorem small_tail {δ : ℝ} (pos : 0 < δ) : ∃ N : ℕ, ∀ i ≥ N, loss i ≤ δ^2/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/δ^2)
  refine ⟨size k, ?_⟩
  intro i hi
  apply (loss_tail hi).trans
  have klt : 8/δ^2 < (denom k:ℝ) := by
    apply hk.trans_le
    exact_mod_cast (show k ≤ denom k by unfold denom; omega)
  rw [div_lt_iff₀ (by positivity)] at klt
  rw [div_le_iff₀ (by unfold denom; positivity)]
  nlinarith

/-- Existential form of wide Theorem 5.1. -/
theorem two_color_counterexample_wide {δ : ℝ} (pos : 0 < δ) :
    ∃ X : Set Plane, X ⊆ T ∧ IsCompact X ∧ StarConvex ℝ (0,1) X ∧ SafeBand X δ 2 ∧
      ∀ (d : ℕ) (F : Type u) [AddCommGroup F] [Module ℝ F] (K : Set ((Plane × Code d) × F)),
        Convex ℝ K → ¬ Realizes K X := by
  obtain ⟨N, s⟩ := small_tail pos
  exact ⟨PellTail.cut N, theorem_5_1_wide pos N s⟩

/-- Wide MICP-R predicate: `d` integer variables, arbitrary real vector space `F`, convex `K` without closedness. -/
def MICPWide (X : Set Plane) : Prop :=
  ∃ (d : ℕ) (F : Type) (_ : AddCommGroup F) (_ : Module ℝ F)
    (K : Set ((Plane × Code d) × F)), Convex ℝ K ∧ Realizes K X

/-- The narrow definition (closed `K`, `F = Fin p -> R`) implies the wide definition. -/
theorem micp_to_wide {X : Set Plane} (hX : MICP X) : MICPWide X := by
  obtain ⟨p, d, K, _, cv, rep⟩ := hX
  exact ⟨d, Fin p → ℝ, inferInstance, inferInstance, K, cv, rep⟩

theorem cut_not_micpWide (N : ℕ) : ¬ MICPWide (PellTail.cut N) := by
  rintro ⟨d, F, _, _, K, cv, rep⟩
  exact cut_not_wide N K cv rep

theorem cut_not_micp (N : ℕ) : ¬ MICP (PellTail.cut N) :=
  fun hX => cut_not_micpWide N (micp_to_wide hX)

/-- Non-representability of `T` (Theorem 4.1) in the same wide sense. -/
theorem T_not_wide {d : ℕ} {F : Type u} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × Code d) × F)) (cv : Convex ℝ K) : ¬ Realizes K T :=
  fun rep => no_prefix K T cv rep (Set.Subset.refl _) (fun i _ => tip_in i)

end
end Paper1A

#print axioms Paper1A.loss_zero
#print axioms Paper1A.h_zero
#print axioms Paper1A.tip_zero
#print axioms Paper1A.capPoint_mem
#print axioms Paper1A.midpoint_value
#print axioms Paper1A.literal_out
#print axioms Paper1A.midpoint_out
#print axioms Paper1A.tip_ne_capPoint
#print axioms Paper1A.T_sharp_literal
#print axioms Paper1A.pair_forbidden
#print axioms Paper1A.pair_card
#print axioms Paper1A.pair_family
#print axioms Paper1A.exactly_two
#print axioms Paper1A.max_forbidden_family_eq_two
#print axioms Paper1A.safeBand_iff
#print axioms Paper1A.tip_mix_out
#print axioms Paper1A.reversed_quantifier_false
#print axioms Paper1A.each_coloring_fails
#print axioms Paper1A.quantifier_order
#print axioms Paper1A.grid_integral
#print axioms Paper1A.residue_necessary
#print axioms Paper1A.forbidden_count
#print axioms Paper1A.tex_step_false_D0
#print axioms Paper1A.tex_step_fixed
#print axioms Paper1A.tex_chain_fixed
#print axioms Paper1A.cut_not_wide
#print axioms Paper1A.theorem_5_1_wide
#print axioms Paper1A.small_tail
#print axioms Paper1A.two_color_counterexample_wide
#print axioms Paper1A.micp_to_wide
#print axioms Paper1A.cut_not_micpWide
#print axioms Paper1A.cut_not_micp
#print axioms Paper1A.T_not_wide
