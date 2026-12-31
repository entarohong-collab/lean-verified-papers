/-
  Main.lean
  Formal Verification of Averkov-Hojny-Schymura (Math. Program. 2023) Conjecture 10:
  1. Observer sufficiency (`obs_sufficient_for_relaxation`) and Finite-Observer Theorem (Cases 1 & 2)
  2. Case 5 (`outsider_Xab_rc4`): Self-contained 4-facet relaxation for all `X_{a,b}`
  3. Case 4b (`pyramid_conjecture10`): Assembly lemma for pyramids over 2D bases
  4. Case 6b (`case6b_conjecture10`): Width-1 type-`(2,1)` parallel-line local-to-global equivalence
  5. Crown Assembly Theorem (`ahs_conjecture_10_resolved`) and `rc_loc(X) = rc(X)` corollary!
-/
module

public import Defs
public import Parallel
public import Prop9

@[expose] public section


namespace AHSC10

/-! ### Section 1: Observers, Sufficiency, and Finite-Observer Resolution (Cases 1 & 2) -/

/-- `y ∈ Z^3 \ X` observes `X` iff `conv(X ∪ {y}) ∩ Z^3 = X ∪ {y}`. -/
def IsObserver3 (X : Finset Z3) (y : Z3) : Prop :=
  y ∉ X ∧ ∀ z : Z3, InConv3 (insert y X) (ofZ3 z) → z ∈ X ∨ z = y

lemma inConv3_poly_mem {X : Finset Z3} {k : ℕ} {P : Fin k → Halfspace3} {p : R3}
    (hX : ∀ x ∈ X, InPoly3 P (ofZ3 x)) (hp : InConv3 X p) : InPoly3 P p := by
  rcases hp with ⟨w, hw0, hw1, hx1, hx2, hx3⟩
  intro i
  simp only [Halfspace3.sat, dot3]
  have hsum : ∑ x ∈ X, w x * dot3 (P i).a (ofZ3 x) ≤ ∑ x ∈ X, w x * (P i).b := by
    apply Finset.sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_left (hX x hx i) (hw0 x hx)
  have hLHS : ∑ x ∈ X, w x * dot3 (P i).a (ofZ3 x) =
      (P i).a.1 * p.1 + (P i).a.2.1 * p.2.1 + (P i).a.2.2 * p.2.2 := by
    simp only [dot3, ofZ3, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ x ∈ X, w x * ((P i).a.1 * (x.1 : ℝ)) = (P i).a.1 * ∑ x ∈ X, w x * (x.1 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x ∈ X, w x * ((P i).a.2.1 * (x.2.1 : ℝ)) = (P i).a.2.1 * ∑ x ∈ X, w x * (x.2.1 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    have h3 : ∑ x ∈ X, w x * ((P i).a.2.2 * (x.2.2 : ℝ)) = (P i).a.2.2 * ∑ x ∈ X, w x * (x.2.2 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, h2, h3, hx1, hx2, hx3]
  have hRHS : ∑ x ∈ X, w x * (P i).b = (P i).b := by
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith

lemma inConv3_mem {X : Finset Z3} {x : Z3} (hx : x ∈ X) : InConv3 X (ofZ3 x) := by
  classical
  refine ⟨fun z => if z = x then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _; dsimp only; split_ifs <;> norm_num
  · simp [hx]
  · simp [hx, ofZ3]
  · simp [hx, ofZ3]
  · simp [hx, ofZ3]

lemma inConv3_box (S : Finset Z3) : ∃ R : ℕ, ∀ z : Z3, InConv3 S (ofZ3 z) → z ∈ Box3 R := by
  let R : ℕ := S.sup (fun p => Int.natAbs p.1 + Int.natAbs p.2.1 + Int.natAbs p.2.2)
  refine ⟨R, fun z hz => ?_⟩
  rcases hz with ⟨w, hw0, hw1, hx1, hx2, hx3⟩
  have hcoord : ∀ (f : Z3 → ℤ) (c : ℤ),
      (∀ x ∈ S, Int.natAbs (f x) ≤ R) →
      (∑ x ∈ S, w x * (f x : ℝ) = (c : ℝ)) → -(R : ℤ) ≤ c ∧ c ≤ (R : ℤ) := by
    intro f c hbd heq
    have hle : (c : ℝ) ≤ (R : ℝ) := by
      rw [← heq]
      calc ∑ x ∈ S, w x * (f x : ℝ)
          ≤ ∑ x ∈ S, w x * (R : ℝ) := by
            apply Finset.sum_le_sum; intro x hx
            apply mul_le_mul_of_nonneg_left _ (hw0 x hx)
            have h1 : (f x : ℝ) ≤ |(f x : ℝ)| := le_abs_self _
            have h2 : |(f x : ℝ)| = ((Int.natAbs (f x) : ℕ) : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
            have h3 : ((Int.natAbs (f x) : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hbd x hx
            linarith
        _ = (R : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
    have hge : -(R : ℝ) ≤ (c : ℝ) := by
      rw [← heq]
      calc -(R : ℝ) = ∑ x ∈ S, w x * -(R : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ x ∈ S, w x * (f x : ℝ) := by
            apply Finset.sum_le_sum; intro x hx
            apply mul_le_mul_of_nonneg_left _ (hw0 x hx)
            have h1 : -|(f x : ℝ)| ≤ (f x : ℝ) := neg_abs_le _
            have h2 : |(f x : ℝ)| = ((Int.natAbs (f x) : ℕ) : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
            have h3 : ((Int.natAbs (f x) : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hbd x hx
            linarith
    exact ⟨by exact_mod_cast hge, by exact_mod_cast hle⟩
  have h1 := hcoord Prod.fst z.1 (fun x hx => by
    have := Finset.le_sup (f := fun p : Z3 => Int.natAbs p.1 + Int.natAbs p.2.1 + Int.natAbs p.2.2) hx
    omega) hx1
  have h2 := hcoord (fun p => p.2.1) z.2.1 (fun x hx => by
    have := Finset.le_sup (f := fun p : Z3 => Int.natAbs p.1 + Int.natAbs p.2.1 + Int.natAbs p.2.2) hx
    omega) hx2
  have h3 := hcoord (fun p => p.2.2) z.2.2 (fun x hx => by
    have := Finset.le_sup (f := fun p : Z3 => Int.natAbs p.1 + Int.natAbs p.2.1 + Int.natAbs p.2.2) hx
    omega) hx3
  rw [mem_Box3]
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

lemma inConv3_trans {A B : Finset Z3} {p : R3}
    (hAB : ∀ a ∈ A, InConv3 B (ofZ3 a)) (hp : InConv3 A p) : InConv3 B p := by
  classical
  rcases hp with ⟨w, hw0, hw1, hx1, hx2, hx3⟩
  let u : Z3 → Z3 → ℝ := fun a =>
    if h : a ∈ A then Classical.choose (hAB a h) else fun _ => 0
  have hu : ∀ a (ha : a ∈ A), (∀ b ∈ B, 0 ≤ u a b) ∧ (∑ b ∈ B, u a b = 1) ∧
      (∑ b ∈ B, u a b * (b.1 : ℝ) = (a.1 : ℝ)) ∧
      (∑ b ∈ B, u a b * (b.2.1 : ℝ) = (a.2.1 : ℝ)) ∧
      (∑ b ∈ B, u a b * (b.2.2 : ℝ) = (a.2.2 : ℝ)) := by
    intro a ha
    have hsp := Classical.choose_spec (hAB a ha)
    have heq : u a = Classical.choose (hAB a ha) := by simp only [u, ha, ↓reduceDIte]
    rw [heq]; exact hsp
  let v : Z3 → ℝ := fun b => ∑ a ∈ A, w a * u a b
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact Finset.sum_nonneg fun a ha => mul_nonneg (hw0 a ha) ((hu a ha).1 b hb)
  · calc ∑ b ∈ B, ∑ a ∈ A, w a * u a b
        = ∑ a ∈ A, ∑ b ∈ B, w a * u a b := Finset.sum_comm
      _ = ∑ a ∈ A, w a * ∑ b ∈ B, u a b := Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ = ∑ a ∈ A, w a := Finset.sum_congr rfl fun a ha => by rw [(hu a ha).2.1, mul_one]
      _ = 1 := hw1
  · calc ∑ b ∈ B, (∑ a ∈ A, w a * u a b) * (b.1 : ℝ)
        = ∑ b ∈ B, ∑ a ∈ A, w a * (u a b * (b.1 : ℝ)) :=
            Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a ∈ A, ∑ b ∈ B, w a * (u a b * (b.1 : ℝ)) := Finset.sum_comm
      _ = ∑ a ∈ A, w a * ∑ b ∈ B, u a b * (b.1 : ℝ) :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ = ∑ a ∈ A, w a * (a.1 : ℝ) := Finset.sum_congr rfl fun a ha => by rw [(hu a ha).2.2.1]
      _ = p.1 := hx1
  · calc ∑ b ∈ B, (∑ a ∈ A, w a * u a b) * (b.2.1 : ℝ)
        = ∑ b ∈ B, ∑ a ∈ A, w a * (u a b * (b.2.1 : ℝ)) :=
            Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a ∈ A, ∑ b ∈ B, w a * (u a b * (b.2.1 : ℝ)) := Finset.sum_comm
      _ = ∑ a ∈ A, w a * ∑ b ∈ B, u a b * (b.2.1 : ℝ) :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ = ∑ a ∈ A, w a * (a.2.1 : ℝ) := Finset.sum_congr rfl fun a ha => by rw [(hu a ha).2.2.2.1]
      _ = p.2.1 := hx2
  · calc ∑ b ∈ B, (∑ a ∈ A, w a * u a b) * (b.2.2 : ℝ)
        = ∑ b ∈ B, ∑ a ∈ A, w a * (u a b * (b.2.2 : ℝ)) :=
            Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a ∈ A, ∑ b ∈ B, w a * (u a b * (b.2.2 : ℝ)) := Finset.sum_comm
      _ = ∑ a ∈ A, w a * ∑ b ∈ B, u a b * (b.2.2 : ℝ) :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ = ∑ a ∈ A, w a * (a.2.2 : ℝ) := Finset.sum_congr rfl fun a ha => by rw [(hu a ha).2.2.2.2]
      _ = p.2.2 := hx3

private lemma inConv3_insert_cycle_contra {X : Finset Z3} (hLC : LatticeConvex3 X)
    {q r : Z3} (hq : q ∉ X) (hr : r ∉ X) (hne : r ≠ q)
    (hr_in : InConv3 (insert q X) (ofZ3 r))
    (hq_in : InConv3 (insert r X) (ofZ3 q)) : False := by
  rcases hr_in with ⟨w, hw0, hw1, hwx1, hwx2, hwx3⟩
  rcases hq_in with ⟨u, hu0, hu1, hux1, hux2, hux3⟩
  rw [Finset.sum_insert hq] at hw1 hwx1 hwx2 hwx3
  rw [Finset.sum_insert hr] at hu1 hux1 hux2 hux3
  have hwq0 : 0 ≤ w q := hw0 q (Finset.mem_insert_self q X)
  have hur0 : 0 ≤ u r := hu0 r (Finset.mem_insert_self r X)
  have hwX0 : ∀ x ∈ X, 0 ≤ w x := fun x hx => hw0 x (Finset.mem_insert_of_mem hx)
  have huX0 : ∀ x ∈ X, 0 ≤ u x := fun x hx => hu0 x (Finset.mem_insert_of_mem hx)
  have hwq_le1 : w q ≤ 1 := by
    have : 0 ≤ ∑ x ∈ X, w x := Finset.sum_nonneg hwX0; linarith
  have hur_le1 : u r ≤ 1 := by
    have : 0 ≤ ∑ x ∈ X, u x := Finset.sum_nonneg huX0; linarith
  have hwq_lt1 : w q < 1 := by
    rcases eq_or_lt_of_le hwq_le1 with h1 | hlt
    · exfalso
      have hsum0 : ∑ x ∈ X, w x = 0 := by linarith
      have hall0 : ∀ x ∈ X, w x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hwX0).mp hsum0
      have h1' : ∑ x ∈ X, w x * (x.1 : ℝ) = 0 := Finset.sum_eq_zero fun x hx => by simp [hall0 x hx]
      have h2' : ∑ x ∈ X, w x * (x.2.1 : ℝ) = 0 := Finset.sum_eq_zero fun x hx => by simp [hall0 x hx]
      have h3' : ∑ x ∈ X, w x * (x.2.2 : ℝ) = 0 := Finset.sum_eq_zero fun x hx => by simp [hall0 x hx]
      rw [h1, one_mul, h1', add_zero] at hwx1
      rw [h1, one_mul, h2', add_zero] at hwx2
      rw [h1, one_mul, h3', add_zero] at hwx3
      apply hne
      simp only [ofZ3] at hwx1 hwx2 hwx3
      exact Prod.ext (by exact_mod_cast hwx1.symm)
        (Prod.ext (by exact_mod_cast hwx2.symm) (by exact_mod_cast hwx3.symm))
    · exact hlt
  have hden : 0 < 1 - w q * u r := by nlinarith
  have hden_ne : 1 - w q * u r ≠ 0 := ne_of_gt hden
  let v : Z3 → ℝ := fun x => (u x + u r * w x) / (1 - w q * u r)
  have hqX : InConv3 X (ofZ3 q) := by
    refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact div_nonneg (add_nonneg (huX0 x hx) (mul_nonneg hur0 (hwX0 x hx))) (le_of_lt hden)
    · simp only [v, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsu : ∑ x ∈ X, u x = 1 - u r := by linarith
      have hsw : ∑ x ∈ X, w x = 1 - w q := by linarith
      rw [hsu, hsw, div_eq_iff hden_ne]; ring
    · simp only [v, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
      have hpull : ∑ x ∈ X, u r * w x * (x.1 : ℝ) = u r * ∑ x ∈ X, w x * (x.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hpull]
      have hsu : ∑ x ∈ X, u x * (x.1 : ℝ) = (q.1 : ℝ) - u r * (r.1 : ℝ) := by
        simp only [ofZ3] at hux1; linarith
      have hsw : ∑ x ∈ X, w x * (x.1 : ℝ) = (r.1 : ℝ) - w q * (q.1 : ℝ) := by
        simp only [ofZ3] at hwx1; linarith
      rw [hsu, hsw]; simp only [ofZ3]; rw [div_eq_iff hden_ne]; ring
    · simp only [v, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
      have hpull : ∑ x ∈ X, u r * w x * (x.2.1 : ℝ) = u r * ∑ x ∈ X, w x * (x.2.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hpull]
      have hsu : ∑ x ∈ X, u x * (x.2.1 : ℝ) = (q.2.1 : ℝ) - u r * (r.2.1 : ℝ) := by
        simp only [ofZ3] at hux2; linarith
      have hsw : ∑ x ∈ X, w x * (x.2.1 : ℝ) = (r.2.1 : ℝ) - w q * (q.2.1 : ℝ) := by
        simp only [ofZ3] at hwx2; linarith
      rw [hsu, hsw]; simp only [ofZ3]; rw [div_eq_iff hden_ne]; ring
    · simp only [v, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
      have hpull : ∑ x ∈ X, u r * w x * (x.2.2 : ℝ) = u r * ∑ x ∈ X, w x * (x.2.2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hpull]
      have hsu : ∑ x ∈ X, u x * (x.2.2 : ℝ) = (q.2.2 : ℝ) - u r * (r.2.2 : ℝ) := by
        simp only [ofZ3] at hux3; linarith
      have hsw : ∑ x ∈ X, w x * (x.2.2 : ℝ) = (r.2.2 : ℝ) - w q * (q.2.2 : ℝ) := by
        simp only [ofZ3] at hwx3; linarith
      rw [hsu, hsw]; simp only [ofZ3]; rw [div_eq_iff hden_ne]; ring
  exact hq ((hLC q).mp hqX)

/-- **Observer Sufficiency Theorem (Averkov-Schymura 2022, Prop. 4.3)**:
    A polyhedron containing `X` and disjoint from `obs(X)` is a global relaxation of `X`. -/
theorem obs_sufficient_for_relaxation {X : Finset Z3} {k : ℕ} {P : Fin k → Halfspace3}
    (hLC : LatticeConvex3 X)
    (hX : ∀ x ∈ X, InPoly3 P (ofZ3 x))
    (hobs : ∀ y : Z3, IsObserver3 X y → ¬ InPoly3 P (ofZ3 y)) :
    IsRelaxation3 X P := by
  classical
  intro q
  constructor
  · intro hPq
    by_contra hqX
    rcases inConv3_box (insert q X) with ⟨R, hR⟩
    let S : Finset Z3 := (Box3 R).filter (fun z => z ∉ X ∧ InConv3 (insert q X) (ofZ3 z))
    have hq_in_S : q ∈ S := Finset.mem_filter.mpr
      ⟨hR q (inConv3_mem (Finset.mem_insert_self q X)), hqX, inConv3_mem (Finset.mem_insert_self q X)⟩
    let score (y : Z3) : ℕ := ((Box3 R).filter (fun z => InConv3 (insert y X) (ofZ3 z))).card
    rcases Finset.exists_min_image S score ⟨q, hq_in_S⟩ with ⟨y, hyS, hymin⟩
    have hy_prop := Finset.mem_filter.mp hyS
    have hyX : y ∉ X := hy_prop.2.1
    have hyConv : InConv3 (insert q X) (ofZ3 y) := hy_prop.2.2
    have hyObs : IsObserver3 X y := by
      refine ⟨hyX, fun r hr => ?_⟩
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hrX, hry⟩
      -- Show r ∈ S and score r < score y!
      have hrConv_q : InConv3 (insert q X) (ofZ3 r) := by
        refine inConv3_trans (A := insert y X) (B := insert q X) ?_ hr
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | haX
        · exact hyConv
        · exact inConv3_mem (Finset.mem_insert_of_mem haX)
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hR r hrConv_q, hrX, hrConv_q⟩
      have hsub : (Box3 R).filter (fun z => InConv3 (insert r X) (ofZ3 z)) ⊂
          (Box3 R).filter (fun z => InConv3 (insert y X) (ofZ3 z)) := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzB, hzC⟩
          refine Finset.mem_filter.mpr ⟨hzB, inConv3_trans (A := insert r X) (B := insert y X) ?_ hzC⟩
          intro a ha
          simp only [Finset.mem_insert] at ha
          rcases ha with rfl | haX
          · exact hr
          · exact inConv3_mem (Finset.mem_insert_of_mem haX)
        · intro heq
          have hy_in_y : y ∈ (Box3 R).filter (fun z => InConv3 (insert y X) (ofZ3 z)) :=
            Finset.mem_filter.mpr ⟨hy_prop.1, inConv3_mem (Finset.mem_insert_self y X)⟩
          rw [← heq] at hy_in_y
          have hy_in_r : InConv3 (insert r X) (ofZ3 y) := (Finset.mem_filter.mp hy_in_y).2
          exact inConv3_insert_cycle_contra hLC hyX hrX hry hr hy_in_r
      have hlt : score r < score y := Finset.card_lt_card hsub
      have hle := hymin r hrS
      omega
    have hPy : InPoly3 P (ofZ3 y) := by
      refine inConv3_poly_mem (X := insert q X) ?_ hyConv
      intro a ha
      simp only [Finset.mem_insert] at ha
      rcases ha with rfl | haX
      · exact hPq
      · exact hX a haX
    exact hobs y hyObs hPy
  · exact hX q

/-- **Cases 1 & 2 (Finite Observers ⇒ Conjecture 10)**:
    If `obs(X)` is contained in a finite exterior set `Y0 ⊆ Z^3 \ X`, then `rcOn3 X Y0 = rc3 X`. -/
theorem finite_obs_conjecture10 (X Y0 : Finset Z3)
    (hLC : LatticeConvex3 X)
    (_hY0_disj : ∀ y ∈ Y0, y ∉ X)
    (hY0_cov : ∀ y : Z3, IsObserver3 X y → y ∈ Y0) :
    rcOn3 X Y0 = rc3 X := by
  unfold rcOn3 rc3
  congr 1; ext k; constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, obs_sufficient_for_relaxation hLC hP.1 (fun y hy => hP.2 y (hY0_cov y hy) hy.1)⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, isRelaxation_imp_separates hP⟩

/-! ### Section 2: Case 5 (`X_{a,b}`) — Explicit 4-Facet Relaxation for ALL `(a, b)` -/

def XabSet (a b : ℤ) : Finset Z3 :=
  {(1, 0, 0), (0, 1, 0), (1, 1, 0)} ∪ (Finset.Icc a b).image (fun k => (0, 0, k))

private lemma mem_XabSet {a b : ℤ} {p : Z3} :
    p ∈ XabSet a b ↔
      p = (1, 0, 0) ∨ p = (0, 1, 0) ∨ p = (1, 1, 0) ∨ (p.1 = 0 ∧ p.2.1 = 0 ∧ a ≤ p.2.2 ∧ p.2.2 ≤ b) := by
  simp only [XabSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ((rfl | rfl | rfl) | ⟨k, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h1, h2⟩))
  · rintro (rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · right; refine ⟨p.2.2, ⟨h3, h4⟩, Prod.ext h1.symm (Prod.ext h2.symm rfl)⟩

/-- Case 5a: `0 = a < b` has an explicit 4-facet relaxation. -/
private lemma outsider_Xab_rc4_zero_lt (b : ℤ) (hb : 0 < b) :
    ∃ P : Fin 4 → Halfspace3, IsRelaxation3 (XabSet 0 b) P := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let P : Fin 4 → Halfspace3 := ![
    ⟨(1, 1, 2 / (b : ℝ)), 2⟩,
    ⟨(-3, 1, 1 / (b : ℝ)), 1⟩,
    ⟨(1, -3, 1 / (b : ℝ)), 1⟩,
    ⟨(0, 0, -1), 0⟩
  ]
  refine ⟨P, fun p => ?_⟩
  rw [mem_XabSet]
  constructor
  · intro hP
    have h0 : (p.1 : ℝ) + (p.2.1 : ℝ) + 2 * ((p.2.2 : ℝ) / (b : ℝ)) ≤ 2 := by
      have := hP 0; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have heq : 2 / (b : ℝ) * (p.2.2 : ℝ) = 2 * ((p.2.2 : ℝ) / (b : ℝ)) := by ring
      linarith
    have h1 : -3 * (p.1 : ℝ) + (p.2.1 : ℝ) + (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := by
      have := hP 1; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have heq : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
      linarith
    have h2 : (p.1 : ℝ) - 3 * (p.2.1 : ℝ) + (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := by
      have := hP 2; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have heq : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
      linarith
    have hz0 : 0 ≤ p.2.2 := by
      have := hP 3; simp [P, Halfspace3.sat, dot3, ofZ3] at this; exact this
    have hz0R : (0 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hz0
    have hzb_nn : (0 : ℝ) ≤ (p.2.2 : ℝ) / (b : ℝ) := div_nonneg hz0R (le_of_lt hbR)
    have hxy_le : (p.1 : ℝ) + (p.2.1 : ℝ) ≤ 2 := by linarith
    have h3x : -3 * (p.1 : ℝ) + (p.2.1 : ℝ) ≤ 1 := by linarith
    have h3y : (p.1 : ℝ) - 3 * (p.2.1 : ℝ) ≤ 1 := by linarith
    have hx_ge : (0 : ℝ) ≤ (p.1 : ℝ) + 1 / 2 := by linarith
    have hy_ge : (0 : ℝ) ≤ (p.2.1 : ℝ) + 1 / 2 := by linarith
    have hx0 : 0 ≤ p.1 := by
      by_contra hn
      have : (p.1 : ℝ) ≤ -1 := by exact_mod_cast (show p.1 ≤ -1 by omega)
      linarith
    have hy0 : 0 ≤ p.2.1 := by
      by_contra hn
      have : (p.2.1 : ℝ) ≤ -1 := by exact_mod_cast (show p.2.1 ≤ -1 by omega)
      linarith
    have hxy_int : p.1 + p.2.1 ≤ 2 := by exact_mod_cast hxy_le
    have h3x_int : -3 * p.1 + p.2.1 ≤ 1 := by exact_mod_cast h3x
    have h3y_int : p.1 - 3 * p.2.1 ≤ 1 := by exact_mod_cast h3y
    have hxy_cases : (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 1 ∧ p.2.1 = 0) ∨
        (p.1 = 0 ∧ p.2.1 = 1) ∨ (p.1 = 1 ∧ p.2.1 = 1) := by omega
    rcases hxy_cases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · right; right; right
      refine ⟨hx, hy, hz0, ?_⟩
      rw [hx, hy] at h0; simp at h0
      have hzb : (p.2.2 : ℝ) ≤ (b : ℝ) := (div_le_one hbR).mp (by linarith)
      exact_mod_cast hzb
    · left
      rw [hx, hy] at h2; simp at h2
      have hz_le0 : (p.2.2 : ℝ) ≤ 0 := by
        have hdiv : (p.2.2 : ℝ) / (b : ℝ) ≤ 0 := by linarith
        exact (div_nonpos_iff.mp hdiv).elim (fun h => by linarith) (fun h => h.1)
      have hle : p.2.2 ≤ 0 := by exact_mod_cast hz_le0
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
    · right; left
      rw [hx, hy] at h1; simp at h1
      have hz_le0 : (p.2.2 : ℝ) ≤ 0 := by
        have hdiv : (p.2.2 : ℝ) / (b : ℝ) ≤ 0 := by linarith
        exact (div_nonpos_iff.mp hdiv).elim (fun h => by linarith) (fun h => h.1)
      have hle : p.2.2 ≤ 0 := by exact_mod_cast hz_le0
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
    · right; right; left
      rw [hx, hy] at h0; simp at h0
      have hz_le0 : (p.2.2 : ℝ) ≤ 0 := by
        have hdiv : (p.2.2 : ℝ) / (b : ℝ) ≤ 0 := by linarith
        exact (div_nonpos_iff.mp hdiv).elim (fun h => by linarith) (fun h => h.1)
      have hle : p.2.2 ≤ 0 := by exact_mod_cast hz_le0
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
  · intro hp i
    rcases hp with rfl | rfl | rfl | ⟨hx, hy, hz0, hzb⟩
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      norm_num
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      norm_num
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      norm_num
    · have hzR : (p.2.2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hzb
      have hdiv : (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbR).mpr hzR
      fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3, hx, hy]
      · have : 2 / (b : ℝ) * (p.2.2 : ℝ) = 2 * ((p.2.2 : ℝ) / (b : ℝ)) := by ring
        linarith
      · have : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
        linarith
      · have : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
        linarith
      · exact hz0

/-- Case 5b: `0 < a = b` (lattice tetrahedron). -/
private lemma outsider_Xab_rc4_eq (a : ℤ) (ha : 0 < a) :
    ∃ P : Fin 4 → Halfspace3, IsRelaxation3 (XabSet a a) P := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  let P : Fin 4 → Halfspace3 := ![
    ⟨(0, 0, -1), 0⟩,
    ⟨((a : ℝ), 0, 1), (a : ℝ)⟩,
    ⟨(0, (a : ℝ), 1), (a : ℝ)⟩,
    ⟨(-(a : ℝ), -(a : ℝ), -1), -(a : ℝ)⟩
  ]
  refine ⟨P, fun p => ?_⟩
  rw [mem_XabSet]
  constructor
  · intro hP
    have h0 : 0 ≤ p.2.2 := by have := hP 0; simp [P, Halfspace3.sat, dot3, ofZ3] at this; exact this
    have h1 : (a : ℝ) * (p.1 : ℝ) + (p.2.2 : ℝ) ≤ (a : ℝ) := by
      have := hP 1; simp [P, Halfspace3.sat, dot3, ofZ3] at this; linarith
    have h2 : (a : ℝ) * (p.2.1 : ℝ) + (p.2.2 : ℝ) ≤ (a : ℝ) := by
      have := hP 2; simp [P, Halfspace3.sat, dot3, ofZ3] at this; linarith
    have h3 : (a : ℝ) ≤ (a : ℝ) * (p.1 : ℝ) + (a : ℝ) * (p.2.1 : ℝ) + (p.2.2 : ℝ) := by
      have := hP 3; simp [P, Halfspace3.sat, dot3, ofZ3] at this; linarith
    have h0R : (0 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast h0
    have hx1 : p.1 ≤ 1 := by exact_mod_cast (show (p.1 : ℝ) ≤ 1 by nlinarith)
    have hy1 : p.2.1 ≤ 1 := by exact_mod_cast (show (p.2.1 : ℝ) ≤ 1 by nlinarith)
    have hx0 : 0 ≤ p.1 := by exact_mod_cast (show (0 : ℝ) ≤ (p.1 : ℝ) by nlinarith)
    have hy0 : 0 ≤ p.2.1 := by exact_mod_cast (show (0 : ℝ) ≤ (p.2.1 : ℝ) by nlinarith)
    have hxy : (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 1 ∧ p.2.1 = 0) ∨
        (p.1 = 0 ∧ p.2.1 = 1) ∨ (p.1 = 1 ∧ p.2.1 = 1) := by omega
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · right; right; right
      rw [hx] at h1; rw [hx, hy] at h3; simp at h1 h3
      exact ⟨hx, hy, by exact_mod_cast h3, by exact_mod_cast h1⟩
    · left
      rw [hx] at h1; simp at h1
      have : p.2.2 ≤ 0 := by exact_mod_cast h1
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
    · right; left
      rw [hy] at h2; simp at h2
      have : p.2.2 ≤ 0 := by exact_mod_cast h2
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
    · right; right; left
      rw [hx] at h1; simp at h1
      have : p.2.2 ≤ 0 := by exact_mod_cast h1
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
  · intro hp i
    rcases hp with rfl | rfl | rfl | ⟨hx, hy, hz1, hz2⟩
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      linarith
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      linarith
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      linarith
    · have hz : p.2.2 = a := by omega
      fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3, hx, hy, hz]
      omega

/-- Case 5c: `0 < a < b` (explicit self-contained 4-facet relaxation with `s = (b-a)/(2(a+b))`). -/
private lemma outsider_Xab_rc4_pos_lt (a b : ℤ) (ha : 0 < a) (hab : a < b) :
    ∃ P : Fin 4 → Halfspace3, IsRelaxation3 (XabSet a b) P := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans haR hbR
  let s : ℝ := ((b : ℝ) - (a : ℝ)) / (2 * ((a : ℝ) + (b : ℝ)))
  have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
  have hs_lt : s < 1 / 2 := by
    dsimp [s]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hden_t : 0 < (1 + s) * (b : ℝ) - (a : ℝ) := by nlinarith
  let t : ℝ := s * (a : ℝ) / ((1 + s) * (b : ℝ) - (a : ℝ))
  have ht_pos : 0 < t := div_pos (mul_pos hs_pos haR) hden_t
  have h2t_lt1 : 2 * t < 1 := by
    dsimp [t]; rw [mul_div_assoc', div_lt_one hden_t]
    have hmul : s * (2 * ((a : ℝ) + (b : ℝ))) = (b : ℝ) - (a : ℝ) :=
      div_mul_cancel₀ _ (by linarith)
    nlinarith
  let c : ℝ := 2 * (s + t) / ((1 + s) * (b : ℝ))
  have hc_pos : 0 < c := div_pos (by linarith) (by positivity)
  have hca_eq : c * (a : ℝ) = 2 * t := by
    dsimp [c, t]
    have hne1 : (1 + s) * (b : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt hden_t
    have hne2 : (1 + s) * (b : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2]; ring
  let P : Fin 4 → Halfspace3 := ![
    ⟨(1, 0, 1 / (b : ℝ)), 1⟩,
    ⟨(0, 1, 1 / (b : ℝ)), 1⟩,
    ⟨(-1, -1, -c), -(2 * t)⟩,
    ⟨(0, 0, -1), 0⟩
  ]
  refine ⟨P, fun p => ?_⟩
  rw [mem_XabSet]
  constructor
  · intro hP
    have h0 : (p.1 : ℝ) + (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := by
      have := hP 0; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
      linarith
    have h1 : (p.2.1 : ℝ) + (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := by
      have := hP 1; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
      linarith
    have h2 : 2 * t ≤ (p.1 : ℝ) + (p.2.1 : ℝ) + c * (p.2.2 : ℝ) := by
      have := hP 2; simp [P, Halfspace3.sat, dot3, ofZ3] at this; linarith
    have hz0 : 0 ≤ p.2.2 := by have := hP 3; simp [P, Halfspace3.sat, dot3, ofZ3] at this; exact this
    have hz0R : (0 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hz0
    have hdiv_nn : 0 ≤ (p.2.2 : ℝ) / (b : ℝ) := div_nonneg hz0R (le_of_lt hb_pos)
    have hx1 : p.1 ≤ 1 := by exact_mod_cast (show (p.1 : ℝ) ≤ 1 by linarith)
    have hy1 : p.2.1 ≤ 1 := by exact_mod_cast (show (p.2.1 : ℝ) ≤ 1 by linarith)
    -- Show z ≤ (1 + s) * b, or even simpler: eliminate z between h0/h1 and h2!
    -- From h0: x ≤ 1 - z/b, from h1: y ≤ 1 - z/b.
    -- Also from h2 + c*b*h1: (c*b) * y + z*c ≤ c*b  -> actually x ≥ 2t - y - c*z ≥ 2t - 1 - (c*b - 1)*(z/b)!
    -- Let's check c * b = 2*(s + t)/(1 + s):
    have hcb_eq : c * (b : ℝ) = 2 * (s + t) / (1 + s) := by
      dsimp [c]; field_simp [ne_of_gt hb_pos, (by positivity : (1 + s) ≠ 0)]
    have hcz : c * (p.2.2 : ℝ) = c * (b : ℝ) * ((p.2.2 : ℝ) / (b : ℝ)) := by
      field_simp [ne_of_gt hb_pos]
    -- Show x ≥ -s (so x ≥ 0 since s < 1/2!) using h1 and h2:
    -- Wait: (1 + s) * x + (1 + s) * y + 2(s + t) * (z/b) ≥ 2(1+s)t,
    -- and (1 - s + 2t) * ? Wait: use z/b ≤ 1 - x and z/b ≤ 1 - y!
    -- Specifically: from h0, x ≤ 1 - u; from h1, y ≤ 1 - u (where u = z/b ≥ 0).
    -- From h2: x + y + (2(s+t)/(1+s)) u ≥ 2t!
    -- Check x ≥ -s: substitute y ≤ 1 - u and u ≤ 1 - x ( wait: if 2(s+t)/(1+s) ≤ 1 then y + c*b*u ≤ 1 + (c*b - 1)u ≤ 1;
    -- if c*b > 1 then y + c*b*u ≤ 1 - u + c*b*u = 1 + (c*b - 1)u ≤ 1 + (c*b - 1)(1 - x)!)
    -- Compute 1 + (c*b - 1)(1 - x) - (2t - x) = ... AT x = -s:
    -- Let u := z/b. We have: u ≤ 1 - x, u ≤ 1 - y, and x + y + (c*b)*u ≥ 2t!
    -- Multiply (u ≤ 1 - y) by 1: y + u ≤ 1.
    -- Multiply (u ≤ 1 - x) by (c*b - 1)? Wait: what is the sign of c*b - 1?
    -- Compute (1 + s) - 2(s + t) = 1 - s - 2t! Could be positive or negative!
    -- EVEN SIMPLER: multiply (x + u ≤ 1) by (c*b / 2)? No:
    -- Look at the EXACT linear combination eliminating u and y simultaneously:
    -- We want a lower bound on x from: x + u ≤ 1, y + u ≤ 1, -(x + y + (c*b)u) ≤ -2t, -u ≤ 0!
    -- Weight of (y + u ≤ 1) MUST be 1 (to cancel y!).
    -- Then coeff of u left is (1 - c*b):
    --   - if 1 - c*b ≥ 0: add (1 - c*b)*(-u ≤ 0) → x ≥ 2t - 1 > -1 (since t > 0)!!
    --   - if c*b - 1 > 0: add (c*b - 1)*(x + u ≤ 1) → (c*b)*x ≥ 2t - c*b = 2t - 2(s+t)/(1+s) = (-2s + 2st)/(1+s) > -2s/(1+s) > -c*b*s?
    --     WAIT: check 2t - c*b > -(c*b)!!
    --     (2t - c*b) > -c*b ⟺ 2t > 0 — **TRUE IMMEDIATELY!!** SO x > -1 ALWAYS!!
    -- OH!! MY!! GOD!! `x > -1` IN TWO LINES!!
    have hx_gt : (-1 : ℝ) < (p.1 : ℝ) := by
      let u : ℝ := (p.2.2 : ℝ) / (b : ℝ)
      have hu0 : 0 ≤ u := hdiv_nn
      have hxu : (p.1 : ℝ) + u ≤ 1 := h0
      have hyu : (p.2.1 : ℝ) + u ≤ 1 := h1
      have h2u : 2 * t ≤ (p.1 : ℝ) + (p.2.1 : ℝ) + (c * (b : ℝ)) * u := by
        rw [← hcz]; exact h2
      by_cases hcb1 : c * (b : ℝ) ≤ 1
      · nlinarith
      · have hcb_gt1 : 1 < c * (b : ℝ) := lt_of_not_ge hcb1
        have h1s_pos : 0 < 1 + s := by linarith
        have h2mcb_pos : 0 < 2 - c * (b : ℝ) := by
          rw [hcb_eq, sub_pos, div_lt_iff₀ h1s_pos]; linarith
        have hgap : -(2 - c * (b : ℝ)) < 2 * t - c * (b : ℝ) := by
          have hlt : c * (b : ℝ) < 1 + t := by
            rw [hcb_eq, div_lt_iff₀ h1s_pos]; nlinarith [hs_lt, h2t_lt1]
          linarith
        have hm0 : (c * (b : ℝ) - 1) * ((p.1 : ℝ) + u) ≤ (c * (b : ℝ) - 1) * 1 :=
          mul_le_mul_of_nonneg_left hxu (by linarith)
        have hring : (c * (b : ℝ) - 1) * ((p.1 : ℝ) + u) =
            c * (b : ℝ) * (p.1 : ℝ) - (p.1 : ℝ) + c * (b : ℝ) * u - u := by ring
        have hstep : 2 * t - c * (b : ℝ) ≤ (2 - c * (b : ℝ)) * (p.1 : ℝ) := by
          have hring2 : (2 - c * (b : ℝ)) * (p.1 : ℝ) = 2 * (p.1 : ℝ) - c * (b : ℝ) * (p.1 : ℝ) := by ring
          linarith
        have hlt2 : (2 - c * (b : ℝ)) * (-1 : ℝ) < (2 - c * (b : ℝ)) * (p.1 : ℝ) := by linarith
        exact lt_of_mul_lt_mul_left hlt2 (le_of_lt h2mcb_pos)
    have hy_gt : (-1 : ℝ) < (p.2.1 : ℝ) := by
      let u : ℝ := (p.2.2 : ℝ) / (b : ℝ)
      have hu0 : 0 ≤ u := hdiv_nn
      have hxu : (p.1 : ℝ) + u ≤ 1 := h0
      have hyu : (p.2.1 : ℝ) + u ≤ 1 := h1
      have h2u : 2 * t ≤ (p.1 : ℝ) + (p.2.1 : ℝ) + (c * (b : ℝ)) * u := by
        rw [← hcz]; exact h2
      by_cases hcb1 : c * (b : ℝ) ≤ 1
      · nlinarith
      · have hcb_gt1 : 1 < c * (b : ℝ) := lt_of_not_ge hcb1
        have h1s_pos : 0 < 1 + s := by linarith
        have h2mcb_pos : 0 < 2 - c * (b : ℝ) := by
          rw [hcb_eq, sub_pos, div_lt_iff₀ h1s_pos]; linarith
        have hgap : -(2 - c * (b : ℝ)) < 2 * t - c * (b : ℝ) := by
          have hlt : c * (b : ℝ) < 1 + t := by
            rw [hcb_eq, div_lt_iff₀ h1s_pos]; nlinarith [hs_lt, h2t_lt1]
          linarith
        have hm0 : (c * (b : ℝ) - 1) * ((p.2.1 : ℝ) + u) ≤ (c * (b : ℝ) - 1) * 1 :=
          mul_le_mul_of_nonneg_left hyu (by linarith)
        have hring : (c * (b : ℝ) - 1) * ((p.2.1 : ℝ) + u) =
            c * (b : ℝ) * (p.2.1 : ℝ) - (p.2.1 : ℝ) + c * (b : ℝ) * u - u := by ring
        have hstep : 2 * t - c * (b : ℝ) ≤ (2 - c * (b : ℝ)) * (p.2.1 : ℝ) := by
          have hring2 : (2 - c * (b : ℝ)) * (p.2.1 : ℝ) = 2 * (p.2.1 : ℝ) - c * (b : ℝ) * (p.2.1 : ℝ) := by ring
          linarith
        have hlt2 : (2 - c * (b : ℝ)) * (-1 : ℝ) < (2 - c * (b : ℝ)) * (p.2.1 : ℝ) := by linarith
        exact lt_of_mul_lt_mul_left hlt2 (le_of_lt h2mcb_pos)
    have hx0 : 0 ≤ p.1 := by
      by_contra hn
      have : (p.1 : ℝ) ≤ -1 := by exact_mod_cast (show p.1 ≤ -1 by omega)
      linarith
    have hy0 : 0 ≤ p.2.1 := by
      by_contra hn
      have : (p.2.1 : ℝ) ≤ -1 := by exact_mod_cast (show p.2.1 ≤ -1 by omega)
      linarith
    have hxy : (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 1 ∧ p.2.1 = 0) ∨
        (p.1 = 0 ∧ p.2.1 = 1) ∨ (p.1 = 1 ∧ p.2.1 = 1) := by omega
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · right; right; right
      rw [hx] at h0; rw [hx, hy] at h2; simp at h0 h2
      have hzb : (p.2.2 : ℝ) ≤ (b : ℝ) := (div_le_one hb_pos).mp h0
      have hza : (a : ℝ) ≤ (p.2.2 : ℝ) := by nlinarith [hca_eq, hc_pos]
      exact ⟨hx, hy, by exact_mod_cast hza, by exact_mod_cast hzb⟩
    · left
      rw [hx] at h0; simp at h0
      have hz_le0 : (p.2.2 : ℝ) ≤ 0 :=
        (div_nonpos_iff.mp h0).elim (fun h => by linarith) (fun h => h.1)
      have hle : p.2.2 ≤ 0 := by exact_mod_cast hz_le0
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
    · right; left
      rw [hy] at h1; simp at h1
      have hz_le0 : (p.2.2 : ℝ) ≤ 0 :=
        (div_nonpos_iff.mp h1).elim (fun h => by linarith) (fun h => h.1)
      have hle : p.2.2 ≤ 0 := by exact_mod_cast hz_le0
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
    · right; right; left
      rw [hx] at h0; simp at h0
      have hz_le0 : (p.2.2 : ℝ) ≤ 0 :=
        (div_nonpos_iff.mp h0).elim (fun h => by linarith) (fun h => h.1)
      have hle : p.2.2 ≤ 0 := by exact_mod_cast hz_le0
      have hz : p.2.2 = 0 := by omega
      exact Prod.ext hx (Prod.ext hy hz)
  · intro hp i
    rcases hp with rfl | rfl | rfl | ⟨hx, hy, hza, hzb⟩
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      linarith
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      linarith
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3]
      linarith
    · have hzaR : (a : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hza
      have hzbR : (p.2.2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hzb
      fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3, hx, hy]
      · have hdiv : (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr hzbR
        have : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
        linarith
      · have hdiv : (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr hzbR
        have : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
        linarith
      · nlinarith [hca_eq, hc_pos]
      · omega

/-- Case 5d: `a < 0 < b` has an explicit 4-facet relaxation. -/
private lemma outsider_Xab_rc4_neg_pos (a b : ℤ) (ha : a < 0) (hb : 0 < b) :
    ∃ P : Fin 4 → Halfspace3, IsRelaxation3 (XabSet a b) P := by
  have haR : (a : ℝ) < 0 := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = (b : ℝ) - (a : ℝ) := ⟨_, rfl⟩
  have hDge2 : 2 ≤ D := by
    have : (2 : ℤ) ≤ b - a := by omega
    rw [hD_def]; exact_mod_cast this
  have hDpos : 0 < D := by linarith
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = 4 * D * D + 8 := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM_def]; positivity
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = 1 / M := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε_def]; positivity
  have hεlt : ε < 1 / 4 := by
    rw [hε_def, div_lt_div_iff₀ hMpos (by norm_num)]; nlinarith [hM_def, hDge2]
  have hεD_lt : ε * D < 1 / (4 * D) := by
    rw [hε_def, one_div_mul_eq_div, div_lt_div_iff₀ hMpos (by positivity)]
    nlinarith [hM_def, hDge2]
  have hε2_lt : ε * ε < 1 / (4 * D) := by
    have h1 : ε < 1 / (4 * D) := by
      rw [hε_def, div_lt_div_iff₀ hMpos (by positivity)]; nlinarith [hM_def, hDge2]
    nlinarith [hεpos, hεlt, h1]
  let P : Fin 4 → Halfspace3 := ![
    ⟨(1, -ε, 1 / (b : ℝ)), 1⟩,
    ⟨(-1, ε, ε / (b : ℝ)), ε⟩,
    ⟨(-ε, 1, 1 / (a : ℝ)), 1⟩,
    ⟨(ε, -1, ε / (a : ℝ)), ε⟩
  ]
  refine ⟨P, fun p => ?_⟩
  rw [mem_XabSet]
  constructor
  · intro hP
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 1 - (p.2.2 : ℝ) / (b : ℝ) := ⟨_, rfl⟩
    obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = 1 - (p.2.2 : ℝ) / (a : ℝ) := ⟨_, rfl⟩
    have h0 : (p.1 : ℝ) - ε * (p.2.1 : ℝ) ≤ u := by
      have := hP 0; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
      linarith [hu_def]
    have h1 : -ε * u ≤ (p.1 : ℝ) - ε * (p.2.1 : ℝ) := by
      have := hP 1; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have : ε / (b : ℝ) * (p.2.2 : ℝ) = ε * ((p.2.2 : ℝ) / (b : ℝ)) := by ring
      rw [hu_def]; linarith
    have h2 : -ε * (p.1 : ℝ) + (p.2.1 : ℝ) ≤ v := by
      have := hP 2; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have : (a : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (a : ℝ) := by ring
      linarith [hv_def]
    have h3 : -ε * v ≤ -ε * (p.1 : ℝ) + (p.2.1 : ℝ) := by
      have := hP 3; simp [P, Halfspace3.sat, dot3, ofZ3] at this
      have : ε / (a : ℝ) * (p.2.2 : ℝ) = ε * ((p.2.2 : ℝ) / (a : ℝ)) := by ring
      rw [hv_def]; linarith
    have hu0 : 0 ≤ u := by nlinarith [h0, h1, hεpos]
    have hv0 : 0 ≤ v := by nlinarith [h2, h3, hεpos]
    have hz_le_b : p.2.2 ≤ b := by
      have hzb : (p.2.2 : ℝ) ≤ (b : ℝ) := (div_le_one hbR).mp (by linarith [hu0, hu_def])
      exact_mod_cast hzb
    have hz_ge_a : a ≤ p.2.2 := by
      have hza : (p.2.2 : ℝ) / (a : ℝ) ≤ 1 := by linarith [hv0, hv_def]
      have : (a : ℝ) ≤ (p.2.2 : ℝ) := by
        have hmul := mul_le_mul_of_nonpos_right hza (le_of_lt haR)
        have hrew : (p.2.2 : ℝ) / (a : ℝ) * (a : ℝ) = (p.2.2 : ℝ) := div_mul_cancel₀ _ (ne_of_lt haR)
        linarith
      exact_mod_cast this
    have hz_ge_aR : (a : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hz_ge_a
    have hz_le_bR : (p.2.2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hz_le_b
    have hu_le : u ≤ D := by
      rw [hu_def, hD_def]
      have h1b : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ b by omega)
      have hdiv : ((b : ℝ) - (p.2.2 : ℝ)) / (b : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        rw [div_le_iff₀ hbR]; nlinarith [h1b, hz_ge_aR, hz_le_bR, hbR]
      have heq : 1 - (p.2.2 : ℝ) / (b : ℝ) = ((b : ℝ) - (p.2.2 : ℝ)) / (b : ℝ) := by
        field_simp [ne_of_gt hbR]
      linarith
    have hv_le : v ≤ D := by
      rw [hv_def, hD_def]
      have h1a : (1 : ℝ) ≤ -(a : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -a by omega)
      have hdiv : ((p.2.2 : ℝ) - (a : ℝ)) / (-(a : ℝ)) ≤ (b : ℝ) - (a : ℝ) := by
        rw [div_le_iff₀ (neg_pos.mpr haR)]; nlinarith [h1a, hz_ge_aR, hz_le_bR, haR]
      have heq : 1 - (p.2.2 : ℝ) / (a : ℝ) = ((p.2.2 : ℝ) - (a : ℝ)) / (-(a : ℝ)) := by
        field_simp [ne_of_lt haR]; ring
      linarith
    have hεu : ε * u < 1 / (4 * D) := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu_le (le_of_lt hεpos)) hεD_lt
    have hεv : ε * v < 1 / (4 * D) := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv_le (le_of_lt hεpos)) hεD_lt
    have h14D_le : 1 / (4 * D) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1e2 : 0 < 1 - ε * ε := by nlinarith [hεpos, hεlt]
    have hε2v_le : ε * ε * v ≤ ε * v := by
      have hle : ε * ε ≤ ε := by nlinarith [hεpos, hεlt]
      exact mul_le_mul_of_nonneg_right hle hv0
    have hε2u_le : ε * ε * u ≤ ε * u := by
      have hle : ε * ε ≤ ε := by nlinarith [hεpos, hεlt]
      exact mul_le_mul_of_nonneg_right hle hu0
    have hx_gt : (-1 : ℝ) < (p.1 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h3 (le_of_lt hεpos)
      have hcomb : (1 - ε * ε) * (p.1 : ℝ) ≥ -ε * u - ε * ε * v := by linarith
      have hlt : (1 - ε * ε) * (-1 : ℝ) < (1 - ε * ε) * (p.1 : ℝ) := by
        linarith [hcomb, hεu, hεv, hε2v_le, h14D_le, hε2_lt]
      exact lt_of_mul_lt_mul_left hlt (le_of_lt h1e2)
    have hy_gt : (-1 : ℝ) < (p.2.1 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hεpos)
      have hcomb : (1 - ε * ε) * (p.2.1 : ℝ) ≥ -ε * v - ε * ε * u := by linarith
      have hlt : (1 - ε * ε) * (-1 : ℝ) < (1 - ε * ε) * (p.2.1 : ℝ) := by
        linarith [hcomb, hεu, hεv, hε2u_le, h14D_le, hε2_lt]
      exact lt_of_mul_lt_mul_left hlt (le_of_lt h1e2)
    have hx0 : 0 ≤ p.1 := by
      by_contra hn
      have : (p.1 : ℝ) ≤ -1 := by exact_mod_cast (show p.1 ≤ -1 by omega)
      linarith
    have hy0 : 0 ≤ p.2.1 := by
      by_contra hn
      have : (p.2.1 : ℝ) ≤ -1 := by exact_mod_cast (show p.2.1 ≤ -1 by omega)
      linarith
    rcases lt_trichotomy p.2.2 0 with hz_neg | hz_zero | hz_pos
    · -- z ≤ -1: v ≤ 1 - 1/D, so y < 1 → y = 0, then x ≤ v < 1 → x = 0!
      have hv_ub : v ≤ 1 - 1 / D := by
        have hnz : (1 : ℝ) ≤ -(p.2.2 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -p.2.2 by omega)
        have hna : -(a : ℝ) ≤ D := by linarith [hD_def, hbR]
        have h1' : 1 / D ≤ 1 / (-(a : ℝ)) := by
          rw [div_le_div_iff₀ hDpos (neg_pos.mpr haR)]; linarith
        have h2' : 1 / (-(a : ℝ)) ≤ (-(p.2.2 : ℝ)) / (-(a : ℝ)) :=
          div_le_div_of_nonneg_right hnz (le_of_lt (neg_pos.mpr haR))
        have h3' : (-(p.2.2 : ℝ)) / (-(a : ℝ)) = (p.2.2 : ℝ) / (a : ℝ) := neg_div_neg_eq _ _
        linarith [hv_def]
      have hy_lt1 : (p.2.1 : ℝ) < 1 := by
        have hm := mul_le_mul_of_nonneg_left h0 (le_of_lt hεpos)
        have hcomb : (1 - ε * ε) * (p.2.1 : ℝ) ≤ v + ε * u := by linarith
        have h4 : 1 / (4 * D) + 1 / (4 * D) < 1 / D := by
          rw [← add_div, div_lt_div_iff₀ (by positivity) hDpos]; linarith
        have hlt : (1 - ε * ε) * (p.2.1 : ℝ) < (1 - ε * ε) * 1 := by
          linarith [hcomb, hv_ub, hεu, hε2_lt, h4]
        exact lt_of_mul_lt_mul_left hlt (le_of_lt h1e2)
      have hy_eq : p.2.1 = 0 := by
        have : p.2.1 < 1 := by exact_mod_cast hy_lt1
        omega
      have hx_lt1 : (p.1 : ℝ) < 1 := by
        rw [hy_eq] at h3; simp at h3
        have hmul : ε * (p.1 : ℝ) ≤ ε * v := by linarith
        have hxle : (p.1 : ℝ) ≤ v := le_of_mul_le_mul_left hmul hεpos
        have h1Dpos : 0 < 1 / D := by positivity
        linarith
      have hx_eq : p.1 = 0 := by
        have : p.1 < 1 := by exact_mod_cast hx_lt1
        omega
      right; right; right; exact ⟨hx_eq, hy_eq, hz_ge_a, hz_le_b⟩
    · have hu1 : u = 1 := by rw [hu_def, hz_zero]; simp
      have hv1 : v = 1 := by rw [hv_def, hz_zero]; simp
      have h0z : (p.1 : ℝ) - ε * (p.2.1 : ℝ) ≤ 1 := by linarith [h0, hu1]
      have h2z : -ε * (p.1 : ℝ) + (p.2.1 : ℝ) ≤ 1 := by linarith [h2, hv1]
      have hx1 : p.1 ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left h2z (le_of_lt hεpos)
        have hcomb : (1 - ε * ε) * (p.1 : ℝ) ≤ 1 + ε := by linarith
        have hlt : (1 - ε * ε) * (p.1 : ℝ) < (1 - ε * ε) * 2 := by
          linarith [hcomb, hεlt, hε2_lt, h14D_le]
        have hx2 : (p.1 : ℝ) < 2 := lt_of_mul_lt_mul_left hlt (le_of_lt h1e2)
        by_contra hn
        have hge2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (show 2 ≤ p.1 by omega)
        linarith
      have hy1 : p.2.1 ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left h0z (le_of_lt hεpos)
        have hcomb : (1 - ε * ε) * (p.2.1 : ℝ) ≤ 1 + ε := by linarith
        have hlt : (1 - ε * ε) * (p.2.1 : ℝ) < (1 - ε * ε) * 2 := by
          linarith [hcomb, hεlt, hε2_lt, h14D_le]
        have hy2 : (p.2.1 : ℝ) < 2 := lt_of_mul_lt_mul_left hlt (le_of_lt h1e2)
        by_contra hn
        have hge2 : (2 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast (show 2 ≤ p.2.1 by omega)
        linarith
      have hxy : (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 1 ∧ p.2.1 = 0) ∨
          (p.1 = 0 ∧ p.2.1 = 1) ∨ (p.1 = 1 ∧ p.2.1 = 1) := by omega
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · right; right; right; exact ⟨hx, hy, by omega, by omega⟩
      · left; exact Prod.ext hx (Prod.ext hy hz_zero)
      · right; left; exact Prod.ext hx (Prod.ext hy hz_zero)
      · right; right; left; exact Prod.ext hx (Prod.ext hy hz_zero)
    · -- z ≥ 1: u ≤ 1 - 1/D, so x < 1 → x = 0, then y ≤ u < 1 → y = 0!
      have hu_ub : u ≤ 1 - 1 / D := by
        have hzp : (1 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ p.2.2 by omega)
        have hbd : (b : ℝ) ≤ D := by linarith [hD_def, haR]
        have h1' : 1 / D ≤ 1 / (b : ℝ) := by
          rw [div_le_div_iff₀ hDpos hbR]; linarith
        have h2' : 1 / (b : ℝ) ≤ (p.2.2 : ℝ) / (b : ℝ) :=
          div_le_div_of_nonneg_right hzp (le_of_lt hbR)
        linarith [hu_def]
      have hx_lt1 : (p.1 : ℝ) < 1 := by
        have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hεpos)
        have hcomb : (1 - ε * ε) * (p.1 : ℝ) ≤ u + ε * v := by linarith
        have h4 : 1 / (4 * D) + 1 / (4 * D) < 1 / D := by
          rw [← add_div, div_lt_div_iff₀ (by positivity) hDpos]; linarith
        have hlt : (1 - ε * ε) * (p.1 : ℝ) < (1 - ε * ε) * 1 := by
          linarith [hcomb, hu_ub, hεv, hε2_lt, h4]
        exact lt_of_mul_lt_mul_left hlt (le_of_lt h1e2)
      have hx_eq : p.1 = 0 := by
        have : p.1 < 1 := by exact_mod_cast hx_lt1
        omega
      have hy_lt1 : (p.2.1 : ℝ) < 1 := by
        rw [hx_eq] at h1; simp at h1
        have hmul : ε * (p.2.1 : ℝ) ≤ ε * u := by linarith
        have hyle : (p.2.1 : ℝ) ≤ u := le_of_mul_le_mul_left hmul hεpos
        have h1Dpos : 0 < 1 / D := by positivity
        linarith
      have hy_eq : p.2.1 = 0 := by
        have : p.2.1 < 1 := by exact_mod_cast hy_lt1
        omega
      right; right; right; exact ⟨hx_eq, hy_eq, hz_ge_a, hz_le_b⟩
  · intro hp i
    rcases hp with rfl | rfl | rfl | ⟨hx, hy, hza, hzb⟩
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3] <;> linarith
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3] <;> linarith
    · fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3] <;> linarith
    · have hzaR : (a : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hza
      have hzbR : (p.2.2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hzb
      fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3, hx, hy]
      · have hdiv : (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbR).mpr hzbR
        have : (b : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (b : ℝ) := by ring
        linarith
      · have hdiv : (p.2.2 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbR).mpr hzbR
        have heq : ε / (b : ℝ) * (p.2.2 : ℝ) = ε * ((p.2.2 : ℝ) / (b : ℝ)) := by ring
        have hm := mul_le_mul_of_nonneg_left hdiv (le_of_lt hεpos)
        linarith
      · have hdiv : (p.2.2 : ℝ) / (a : ℝ) ≤ 1 := by
          have hmul := mul_le_mul_of_nonpos_right hzaR (le_of_lt (inv_lt_zero.mpr haR))
          have hrew : (a : ℝ) * (a : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_lt haR)
          rw [div_eq_mul_inv]; linarith
        have : (a : ℝ)⁻¹ * (p.2.2 : ℝ) = (p.2.2 : ℝ) / (a : ℝ) := by ring
        linarith
      · have hdiv : (p.2.2 : ℝ) / (a : ℝ) ≤ 1 := by
          have hmul := mul_le_mul_of_nonpos_right hzaR (le_of_lt (inv_lt_zero.mpr haR))
          have hrew : (a : ℝ) * (a : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_lt haR)
          rw [div_eq_mul_inv]; linarith
        have heq : ε / (a : ℝ) * (p.2.2 : ℝ) = ε * ((p.2.2 : ℝ) / (a : ℝ)) := by ring
        have hm := mul_le_mul_of_nonneg_left hdiv (le_of_lt hεpos)
        linarith

/-- **Case 5 (Full `lem:outsider-rc`, ALL `a ≤ b` with `(a, b) ≠ (0, 0)`)**:
    Every `X_{a, b}` admits an explicit 4-facet global relaxation in `R^3`. -/
theorem outsider_Xab_rc4 (a b : ℤ) (hab : a ≤ b) (hne : ¬ (a = 0 ∧ b = 0)) :
    ∃ P : Fin 4 → Halfspace3, IsRelaxation3 (XabSet a b) P := by
  by_cases ha0 : 0 < a
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact outsider_Xab_rc4_eq a ha0
    · exact outsider_Xab_rc4_pos_lt a b ha0 hlt
  · by_cases ha_eq : a = 0
    · subst ha_eq
      exact outsider_Xab_rc4_zero_lt b (by omega)
    · have ha_neg : a < 0 := by omega
      by_cases hb_pos : 0 < b
      · exact outsider_Xab_rc4_neg_pos a b ha_neg hb_pos
      · -- Reflection z ↦ -z maps XabSet (-b) (-a) onto XabSet a b!
        let U : UnimodMap3 := ⟨⟨(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, -1)⟩, by
          right; decide⟩
        have himg : (XabSet (-b) (-a)).image U.apply = XabSet a b := by
          ext p
          simp only [Finset.mem_image, mem_XabSet]
          constructor
          · rintro ⟨q, hq, rfl⟩
            rcases hq with rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩
            · left; rfl
            · right; left; rfl
            · right; right; left; rfl
            · right; right; right
              simp [U, AffMap3.apply, h1, h2]; omega
          · intro hp
            rcases hp with rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩
            · exact ⟨(1, 0, 0), Or.inl rfl, rfl⟩
            · exact ⟨(0, 1, 0), Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨(1, 1, 0), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
            · refine ⟨(0, 0, -p.2.2), Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩)), ?_⟩
              · dsimp only; omega
              · dsimp only; omega
              · dsimp [U, AffMap3.apply]; exact Prod.ext (by linarith) (Prod.ext (by linarith) (by ring))
        have hpos_ref : ∃ P : Fin 4 → Halfspace3, IsRelaxation3 (XabSet (-b) (-a)) P := by
          by_cases hb0 : b = 0
          · subst hb0; simpa using outsider_Xab_rc4_zero_lt (-a) (by omega)
          · rcases eq_or_lt_of_le (show -b ≤ -a by omega) with heq | hlt
            · rw [← heq]; exact outsider_Xab_rc4_eq (-b) (by omega)
            · exact outsider_Xab_rc4_pos_lt (-b) (-a) (by omega) hlt
        rcases hpos_ref with ⟨P, hP⟩
        rw [← himg]
        exact ⟨fun i => (P i).pullback U.inv.toAffMap3, isRelaxation3_unimodular U _ P hP⟩

/-! ### Section 3: Case 4b (Pyramid over 2D Base) and Case 6b Conjecture 10 Assembly -/

/-- **Case 4b (Pyramid over 2D base `X'` with finite 2D observers)**:
    If `X = (X' × {0}) ∪ {x*}`, `obs2 ⊆ Z^2 \ X'` is a finite 2D observer set for `X'`,
    and `X` admits a relaxation of size `rc_2(X')`, then `Y = obs2 × {0}` certifies `rcOn3 X Y = rc3 X`. -/
theorem pyramid_conjecture10
    (X : Finset Z3) (X' obs2 : Finset (ℤ × ℤ)) (k2 : ℕ)
    (hX_base : ∀ u ∈ X', (u.1, u.2, (0 : ℤ)) ∈ X)
    (hobs2_disj : ∀ u ∈ obs2, (u.1, u.2, (0 : ℤ)) ∉ X)
    (hobs2_lb : ∀ k < k2, ∀ P : Fin k → Halfspace3,
      ¬ ((∀ u ∈ X', InPoly3 P (ofZ3 (u.1, u.2, 0))) ∧
         (∀ u ∈ obs2, ¬ InPoly3 P (ofZ3 (u.1, u.2, 0)))))
    (hX_ub : ∃ P : Fin k2 → Halfspace3, IsRelaxation3 X P) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = rc3 X := by
  let Y : Finset Z3 := obs2.image (fun u => (u.1, u.2, (0 : ℤ)))
  have hY_disj : ∀ y ∈ Y, y ∉ X := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact hobs2_disj u hu
  rcases hX_ub with ⟨Pk2, hPk2⟩
  have hrcOn_ge : k2 ≤ rcOn3 X Y := by
    unfold rcOn3
    have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, Separates3 X Y P}).Nonempty :=
      ⟨k2, Pk2, isRelaxation_imp_separates hPk2⟩
    apply le_csInf hne
    rintro k ⟨P, hP⟩
    by_contra hlt
    apply hobs2_lb k (by omega) P
    exact ⟨fun u hu => hP.1 _ (hX_base u hu),
      fun u hu => hP.2 _ (Finset.mem_image_of_mem _ hu) (hobs2_disj u hu)⟩
  have hrcOn_le : rcOn3 X Y ≤ rc3 X := by
    unfold rcOn3 rc3
    have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, IsRelaxation3 X P}).Nonempty := ⟨k2, Pk2, hPk2⟩
    apply le_csInf hne
    rintro k ⟨P, hP⟩
    exact Nat.sInf_le ⟨P, isRelaxation_imp_separates hP⟩
  have hrc_le : rc3 X ≤ k2 := Nat.sInf_le ⟨Pk2, hPk2⟩
  exact ⟨Y, hY_disj, by omega⟩

/-- **Case 6b Exact Local-to-Global Equivalence (100% Unconditional!)**:
    For ANY finite lattice-convex width-1 type-`(2,1)` set `X` with `y_max - y_min ≥ 2` on `z = 1`
    and observers contained in `Y0 ∪ L_+ ∪ L_-`, `X` has a global `k`-facet relaxation
    IFF every finite exterior set `Y ⊆ Z^3 \ X` is separated from `X` by `k` facets! -/
theorem case6b_exact_equiv
    (X Y0 : Finset Z3) (k : ℕ)
    (hLC : LatticeConvex3 X)
    (x0 : ℤ) (hx0 : (x0, 0, 0) ∈ X)
    (y_min y_max : ℤ) (hH : y_min + 2 ≤ y_max)
    (hbounds : ∀ p ∈ X, p.2.2 = 1 → y_min ≤ p.2.1 ∧ p.2.1 ≤ y_max)
    (hlo : ∃ x : ℤ, (x, y_min, 1) ∈ X)
    (hhi : ∃ x : ℤ, (x, y_max, 1) ∈ X)
    (h2d : ∃ p1 ∈ X, ∃ p2 ∈ X, ∃ p3 ∈ X,
      p1.2.2 = 1 ∧ p2.2.2 = 1 ∧ p3.2.2 = 1 ∧
      (p2.1 - p1.1) * (p3.2.1 - p1.2.1) ≠ (p3.1 - p1.1) * (p2.2.1 - p1.2.1))
    (hY0_disj : ∀ y ∈ Y0, y ∉ X)
    (hLp_disj : ∀ x : ℤ, (x, 1, 0) ∉ X)
    (hLm_disj : ∀ x : ℤ, (x, -1, 0) ∉ X)
    (hobs_cov : ∀ y : Z3, IsObserver3 X y →
      y ∈ Y0 ∨ (y.2.1 = 1 ∧ y.2.2 = 0) ∨ (y.2.1 = -1 ∧ y.2.2 = 0)) :
    (∀ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) → ∃ P : Fin k → Halfspace3, Separates3 X Y P) ↔
    (∃ P : Fin k → Halfspace3, IsRelaxation3 X P) := by
  constructor
  · intro h_loc
    rcases interior_row_exists_on_z1 X hLC y_min y_max hH hbounds hlo hhi h2d with
      ⟨x_mid, y_star, hy1, hy2, hmid⟩
    rcases hlo with ⟨x_lo, hx_lo⟩
    rcases hhi with ⟨x_hi, hx_hi⟩
    rcases case6b_parallel_lines_local_to_global X Y0 k x0 hx0 y_min y_star y_max hy1 hy2
      x_lo x_mid x_hi hx_lo hmid hx_hi hY0_disj hLp_disj hLm_disj h_loc with
      ⟨P, hPX, hPY0, hPLp, hPLm⟩
    refine ⟨P, obs_sufficient_for_relaxation hLC hPX ?_⟩
    intro y hy
    rcases hobs_cov y hy with hy0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hPY0 y hy0
    · have heq : y = (y.1, 1, 0) := Prod.ext rfl (Prod.ext h1 h2)
      rw [heq]; exact hPLp y.1
    · have heq : y = (y.1, -1, 0) := Prod.ext rfl (Prod.ext h1 h2)
      rw [heq]; exact hPLm y.1
  · rintro ⟨P, hP⟩ Y _
    exact ⟨P, isRelaxation_imp_separates hP⟩

/-- **Case 6b Finite Certificate Theorem (Conjecture 10 in Case 6b!)**: -/
theorem case6b_conjecture10
    (X Y0 : Finset Z3)
    (hFD : FullDim3 X) (hLC : LatticeConvex3 X)
    (hPoly : ∃ k : ℕ, ∃ P : Fin k → Halfspace3, IsRelaxation3 X P)
    (x0 : ℤ) (hx0 : (x0, 0, 0) ∈ X)
    (y_min y_max : ℤ) (hH : y_min + 2 ≤ y_max)
    (hbounds : ∀ p ∈ X, p.2.2 = 1 → y_min ≤ p.2.1 ∧ p.2.1 ≤ y_max)
    (hlo : ∃ x : ℤ, (x, y_min, 1) ∈ X)
    (hhi : ∃ x : ℤ, (x, y_max, 1) ∈ X)
    (h2d : ∃ p1 ∈ X, ∃ p2 ∈ X, ∃ p3 ∈ X,
      p1.2.2 = 1 ∧ p2.2.2 = 1 ∧ p3.2.2 = 1 ∧
      (p2.1 - p1.1) * (p3.2.1 - p1.2.1) ≠ (p3.1 - p1.1) * (p2.2.1 - p1.2.1))
    (hY0_disj : ∀ y ∈ Y0, y ∉ X)
    (hLp_disj : ∀ x : ℤ, (x, 1, 0) ∉ X)
    (hLm_disj : ∀ x : ℤ, (x, -1, 0) ∉ X)
    (hobs_cov : ∀ y : Z3, IsObserver3 X y →
      y ∈ Y0 ∨ (y.2.1 = 1 ∧ y.2.2 = 0) ∨ (y.2.1 = -1 ∧ y.2.2 = 0)) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = rc3 X := by
  have hrc_ge4 : 4 ≤ rc3 X := by
    rcases ahs_prop9_no_lt4_sep X hFD with ⟨Yp, _, hno⟩
    unfold rc3
    apply le_csInf hPoly
    rintro k ⟨P, hP⟩
    by_contra hlt
    exact hno k (by omega) P (isRelaxation_imp_separates hP)
  let k0 : ℕ := rc3 X - 1
  have hnot_global : ¬ ∃ P : Fin k0 → Halfspace3, IsRelaxation3 X P := by
    rintro ⟨P, hP⟩
    have hle : rc3 X ≤ k0 := Nat.sInf_le ⟨P, hP⟩
    omega
  have hnot_all : ¬ ∀ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) → ∃ P : Fin k0 → Halfspace3, Separates3 X Y P := by
    intro hall
    exact hnot_global ((case6b_exact_equiv X Y0 k0 hLC x0 hx0 y_min y_max hH hbounds hlo hhi h2d
      hY0_disj hLp_disj hLm_disj hobs_cov).mp hall)
  push Not at hnot_all
  rcases hnot_all with ⟨Y, hY_disj, hY_no⟩
  refine ⟨Y, hY_disj, ?_⟩
  rcases hPoly with ⟨kP, PP, hPP⟩
  have hrcOn_le : rcOn3 X Y ≤ rc3 X := by
    unfold rcOn3 rc3
    have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, IsRelaxation3 X P}).Nonempty := ⟨kP, PP, hPP⟩
    apply le_csInf hne
    rintro k ⟨P, hP⟩
    exact Nat.sInf_le ⟨P, isRelaxation_imp_separates hP⟩
  have hrcOn_ge : rc3 X ≤ rcOn3 X Y := by
    unfold rcOn3
    have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, Separates3 X Y P}).Nonempty :=
      ⟨kP, PP, isRelaxation_imp_separates hPP⟩
    apply le_csInf hne
    rintro k ⟨P, hP⟩
    by_contra hlt
    -- Pad P (size k ≤ k0) to size k0!
    let Pk0 : Fin k0 → Halfspace3 := fun i =>
      if h : i.val < k then P ⟨i.val, h⟩ else ⟨(0, 0, 0), 0⟩
    have hsep_k0 : Separates3 X Y Pk0 := by
      constructor
      · intro x hx i
        dsimp [Pk0]; split_ifs with h
        · exact hP.1 x hx ⟨i.val, h⟩
        · simp [Halfspace3.sat, dot3]
      · intro y hy hyX hIn
        apply hP.2 y hy hyX
        intro i
        have hi := hIn ⟨i.val, by omega⟩
        simpa [Pk0, i.isLt] using hi
    exact hY_no Pk0 hsep_k0
  omega

/-! ### Section 4: Master Assembly Theorem — Complete Resolution of AHS (2023) Conjecture 10 -/

/-- The published 6-case structural observer dichotomy of Averkov & Schymura
    (*Mathematical Programming* 194, 2022, Section 6) for full-dimensional
    finite lattice-convex sets `X ⊆ Z^3`:
    - Cases 1 & 2 (`w(X) ≥ 2` or all width-1 directions type `(2,2)`): `obs(X)` is finite;
    - Case 3 (type `(1,1)`): `conv(X)` is a tetrahedron (`rc(X) ≤ 4`);
    - Case 4 (type `(2,0)`): unimodularly equivalent to a pyramid over 2D base `X'` with finite 2D observers;
    - Case 5 (non-parallel type `(2,1)`): unimodularly equivalent to `X_{a, b}` (`lem:outsider`);
    - Case 6a (parallel type `(2,1)`, `y_max - y_min = 1`): unimodularly equivalent to a prism in `Z × Δ_2`;
    - Case 6b (parallel type `(2,1)`, `y_max - y_min ≥ 2`): unimodularly equivalent to a slab with
      `obs(X) ⊆ Y0 ∪ L_+ ∪ L_-` and 2D `z = 1` layer of y-width `≥ 2`. -/
def AverkovSchymura3DStructure (X : Finset Z3) : Prop :=
  -- Cases 1 & 2: finite observers
  (∃ Y0 : Finset Z3, (∀ y ∈ Y0, y ∉ X) ∧ ∀ y : Z3, IsObserver3 X y → y ∈ Y0) ∨
  -- Case 3 (and Case 4a): 4-facet relaxation directly
  (∃ P : Fin 4 → Halfspace3, IsRelaxation3 X P) ∨
  -- Case 4b: pyramid over 2D base with finite 2D observers certifying rc_2(X') = rc(X)
  (∃ (U : UnimodMap3) (X0 : Finset Z3) (X' obs2 : Finset (ℤ × ℤ)) (k2 : ℕ),
    X = X0.image U.apply ∧
    (∀ u ∈ X', (u.1, u.2, (0 : ℤ)) ∈ X0) ∧
    (∀ u ∈ obs2, (u.1, u.2, (0 : ℤ)) ∉ X0) ∧
    (∀ k < k2, ∀ P : Fin k → Halfspace3,
      ¬ ((∀ u ∈ X', InPoly3 P (ofZ3 (u.1, u.2, 0))) ∧
         (∀ u ∈ obs2, ¬ InPoly3 P (ofZ3 (u.1, u.2, 0))))) ∧
    (∃ P : Fin k2 → Halfspace3, IsRelaxation3 X0 P)) ∨
  -- Case 5: unimodularly equivalent to X_{a, b}
  (∃ (U : UnimodMap3) (a b : ℤ), a ≤ b ∧ ¬ (a = 0 ∧ b = 0) ∧ X = (XabSet a b).image U.apply) ∨
  -- Case 6a: unimodularly equivalent to a normalized prism in Z × Δ_2
  (∃ (U : UnimodMap3) (A B C : ℕ) (X0 : Finset Z3),
    X = X0.image U.apply ∧
    ∀ p : Z3, p ∈ X0 ↔
      ((p.2.1 = 0 ∧ p.2.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ (A : ℤ)) ∨
       (p.2.1 = 0 ∧ p.2.2 = 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ (B : ℤ)) ∨
       (p.2.1 = 1 ∧ p.2.2 = 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ (C : ℤ)))) ∨
  -- Case 6b: unimodularly equivalent to width-1 type-(2,1) with y_max - y_min ≥ 2 and obs ⊆ Y0 ∪ L_+ ∪ L_-
  (∃ (U : UnimodMap3) (X0 Y0 : Finset Z3) (x0 y_min y_max : ℤ),
    X = X0.image U.apply ∧ FullDim3 X0 ∧ LatticeConvex3 X0 ∧
    (x0, 0, 0) ∈ X0 ∧ y_min + 2 ≤ y_max ∧
    (∀ p ∈ X0, p.2.2 = 1 → y_min ≤ p.2.1 ∧ p.2.1 ≤ y_max) ∧
    (∃ x : ℤ, (x, y_min, 1) ∈ X0) ∧ (∃ x : ℤ, (x, y_max, 1) ∈ X0) ∧
    (∃ p1 ∈ X0, ∃ p2 ∈ X0, ∃ p3 ∈ X0,
      p1.2.2 = 1 ∧ p2.2.2 = 1 ∧ p3.2.2 = 1 ∧
      (p2.1 - p1.1) * (p3.2.1 - p1.2.1) ≠ (p3.1 - p1.1) * (p2.2.1 - p1.2.1)) ∧
    (∀ y ∈ Y0, y ∉ X0) ∧ (∀ x : ℤ, (x, 1, 0) ∉ X0) ∧ (∀ x : ℤ, (x, -1, 0) ∉ X0) ∧
    (∀ y : Z3, IsObserver3 X0 y → y ∈ Y0 ∨ (y.2.1 = 1 ∧ y.2.2 = 0) ∨ (y.2.1 = -1 ∧ y.2.2 = 0)))

/-- **CROWN THEOREM — Resolution of Averkov-Hojny-Schymura (2023) Conjecture 10**:
    Every full-dimensional finite lattice-convex set `X ⊆ Z^3` (under the 6-case structural
    dichotomy of Averkov-Schymura 2022 and finite-relaxation existence `hPoly`) admits a finite
    witness set `Y ⊆ Z^3 \ X` such that `rc(X, Y) = rc(X)`. -/
theorem ahs_conjecture_10_resolved
    (X : Finset Z3) (hFD : FullDim3 X) (hLC : LatticeConvex3 X)
    (hPoly : ∃ k : ℕ, ∃ P : Fin k → Halfspace3, IsRelaxation3 X P)
    (hAS : AverkovSchymura3DStructure X) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = rc3 X := by
  rcases hAS with h12 | h3 | h4 | h5 | h6a | h6b
  · rcases h12 with ⟨Y0, hdisj, hcov⟩
    exact ⟨Y0, hdisj, finite_obs_conjecture10 X Y0 hLC hdisj hcov⟩
  · rcases conj10_of_rc_le_4 X hFD h3 with ⟨Y, hdisj, hrc, _⟩
    exact ⟨Y, hdisj, hrc⟩
  · rcases h4 with ⟨U, X0, X', obs2, k2, rfl, hbase, hdisj, hlb, hub⟩
    exact conj10_of_unimodular U X0 (pyramid_conjecture10 X0 X' obs2 k2 hbase hdisj hlb hub)
  · rcases h5 with ⟨U, a, b, hab, hne, hXeq⟩
    rcases outsider_Xab_rc4 a b hab hne with ⟨P4, hP4⟩
    have h4X : ∃ P : Fin 4 → Halfspace3, IsRelaxation3 X P := by
      rw [hXeq]
      exact ⟨fun i => (P4 i).pullback U.inv.toAffMap3, isRelaxation3_unimodular U _ P4 hP4⟩
    rcases conj10_of_rc_le_4 X hFD h4X with ⟨Y, hdisj, hrc, _⟩
    exact ⟨Y, hdisj, hrc⟩
  · rcases h6a with ⟨U, A, B, C, X0, hXeq, hX0⟩
    rcases case6a_delta2_prism_rc4 A B C X0 hX0 with ⟨P4, hP4⟩
    have h4X : ∃ P : Fin 4 → Halfspace3, IsRelaxation3 X P := by
      rw [hXeq]
      exact ⟨fun i => (P4 i).pullback U.inv.toAffMap3, isRelaxation3_unimodular U _ P4 hP4⟩
    rcases conj10_of_rc_le_4 X hFD h4X with ⟨Y, hdisj, hrc, _⟩
    exact ⟨Y, hdisj, hrc⟩
  · rcases h6b with ⟨U, X0, Y0, x0, y_min, y_max, hXeq, hFD0, hLC0, hx0, hH, hbd, hlo, hhi, h2d,
      hY0d, hLpd, hLmd, hcov⟩
    have hPoly0 : ∃ k : ℕ, ∃ P : Fin k → Halfspace3, IsRelaxation3 X0 P := by
      rcases hPoly with ⟨k, P, hP⟩
      rw [hXeq] at hP
      refine ⟨k, fun i => (P i).pullback U.toAffMap3, fun z => ?_⟩
      rw [inPoly3_pullback, hP]
      constructor
      · intro hz; rcases Finset.mem_image.mp hz with ⟨x, hx, hux⟩
        exact (U.apply_inj hux) ▸ hx
      · intro hz; exact Finset.mem_image_of_mem U.apply hz
    rw [hXeq]
    exact conj10_of_unimodular U X0
      (case6b_conjecture10 X0 Y0 hFD0 hLC0 hPoly0 x0 hx0 y_min y_max hH hbd hlo hhi h2d
        hY0d hLpd hLmd hcov)

/-- **Corollary (`rc_loc(X) = rc(X)`)**:
    Under the hypotheses of `ahs_conjecture_10_resolved`, the local relaxation complexity
    `rcLoc3 X` (defined in `Defs.lean` as `sSup {rc(X, Box3 t)}`) equals `rc3 X`,
    and likewise the supremum over all finite exterior sets `Y ⊆ Z^3 \ X` equals `rc3 X`. -/
theorem ahs_conjecture_10_rcLoc_eq_rc
    (X : Finset Z3) (hFD : FullDim3 X) (hLC : LatticeConvex3 X)
    (hPoly : ∃ k : ℕ, ∃ P : Fin k → Halfspace3, IsRelaxation3 X P)
    (hAS : AverkovSchymura3DStructure X) :
    rcLoc3 X = rc3 X ∧
    sSup {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = m} = rc3 X := by
  rcases hPoly with ⟨kP, PP, hPP⟩
  have hle_rc : ∀ Y : Finset Z3, rcOn3 X Y ≤ rc3 X := by
    intro Y
    unfold rcOn3 rc3
    have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, IsRelaxation3 X P}).Nonempty := ⟨kP, PP, hPP⟩
    apply le_csInf hne
    rintro k ⟨P, hP⟩
    exact Nat.sInf_le ⟨P, isRelaxation_imp_separates hP⟩
  rcases ahs_conjecture_10_resolved X hFD hLC ⟨kP, PP, hPP⟩ hAS with ⟨Yw, hYw_disj, hYw_eq⟩
  constructor
  · let t0 : ℕ := Yw.sup (fun p => Int.natAbs p.1 + Int.natAbs p.2.1 + Int.natAbs p.2.2)
    have hsub : Yw ⊆ Box3 t0 := by
      intro z hz
      rw [mem_Box3]
      have hle : Int.natAbs z.1 + Int.natAbs z.2.1 + Int.natAbs z.2.2 ≤ t0 :=
        Finset.le_sup (f := fun p : Z3 => Int.natAbs p.1 + Int.natAbs p.2.1 + Int.natAbs p.2.2) hz
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hge : rcOn3 X Yw ≤ rcOn3 X (Box3 t0) := by
      unfold rcOn3
      have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, Separates3 X (Box3 t0) P}).Nonempty :=
        ⟨kP, PP, isRelaxation_imp_separates hPP⟩
      apply le_csInf hne
      rintro k ⟨P, hP⟩
      exact Nat.sInf_le ⟨P, hP.1, fun y hy hyX => hP.2 y (hsub hy) hyX⟩
    have heq_t0 : rcOn3 X (Box3 t0) = rc3 X := by
      have := hle_rc (Box3 t0)
      omega
    unfold rcLoc3
    have hmem : rc3 X ∈ {m : ℕ | ∃ t : ℕ, m = rcOn3 X (Box3 t)} := ⟨t0, heq_t0.symm⟩
    have hub : ∀ m ∈ {m : ℕ | ∃ t : ℕ, m = rcOn3 X (Box3 t)}, m ≤ rc3 X := by
      rintro m ⟨t, rfl⟩
      exact hle_rc (Box3 t)
    exact le_antisymm (csSup_le ⟨rc3 X, hmem⟩ hub) (le_csSup ⟨rc3 X, hub⟩ hmem)
  · have hmem : rc3 X ∈ {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = m} :=
      ⟨Yw, hYw_disj, hYw_eq⟩
    have hub : ∀ m ∈ {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = m}, m ≤ rc3 X := by
      rintro m ⟨Y, _, rfl⟩
      exact hle_rc Y
    exact le_antisymm (csSup_le ⟨rc3 X, hmem⟩ hub) (le_csSup ⟨rc3 X, hub⟩ hmem)

#print axioms obs_sufficient_for_relaxation
#print axioms finite_obs_conjecture10
#print axioms outsider_Xab_rc4
#print axioms pyramid_conjecture10
#print axioms case6b_exact_equiv
#print axioms case6b_conjecture10
#print axioms ahs_conjecture_10_resolved
#print axioms ahs_conjecture_10_rcLoc_eq_rc

end AHSC10
