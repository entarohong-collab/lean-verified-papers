/-
  Defs.lean
  Averkov-Hojny-Schymura (Math. Program. 2023) Conjecture 10:
  Core definitions, unimodular invariance, hiding-graph lower bounds,
  and kernel-certified finite 4-facet certificates for Delta_3 and Square Pyramid.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section


namespace AHSC10

/-- A point in R^3 represented as a 3-tuple of reals. -/
abbrev R3 := ℝ × ℝ × ℝ

/-- A lattice point in Z^3 represented as a 3-tuple of integers. -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- Embed a lattice point into R^3. -/
def ofZ3 (p : Z3) : R3 := ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))

/-- Dot product on R^3. -/
def dot3 (a x : R3) : ℝ := a.1 * x.1 + a.2.1 * x.2.1 + a.2.2 * x.2.2

/-- A linear half-space `dot3 a x ≤ b` in R^3. -/
structure Halfspace3 where
  a : R3
  b : ℝ

/-- Membership in a half-space. -/
def Halfspace3.sat (h : Halfspace3) (x : R3) : Prop :=
  dot3 h.a x ≤ h.b

/-- Membership in a finite intersection of `k` half-spaces. -/
def InPoly3 {k : ℕ} (P : Fin k → Halfspace3) (x : R3) : Prop :=
  ∀ i : Fin k, (P i).sat x

/-- `P` is a global relaxation of `X ⊆ Z^3`. -/
def IsRelaxation3 (X : Finset Z3) {k : ℕ} (P : Fin k → Halfspace3) : Prop :=
  ∀ z : Z3, InPoly3 P (ofZ3 z) ↔ z ∈ X

/-- `P` separates `X` from `Y \ X`. -/
def Separates3 (X Y : Finset Z3) {k : ℕ} (P : Fin k → Halfspace3) : Prop :=
  (∀ x ∈ X, InPoly3 P (ofZ3 x)) ∧ (∀ y ∈ Y, y ∉ X → ¬ InPoly3 P (ofZ3 y))

/-- Cube `[-t, t]^3 ∩ Z^3`. -/
def Box3 (t : ℕ) : Finset Z3 :=
  let I : Finset ℤ := Finset.Icc (-(t : ℤ)) (t : ℤ)
  (I.product (I.product I))

lemma mem_Box3 {t : ℕ} {z : Z3} :
    z ∈ Box3 t ↔ -(t : ℤ) ≤ z.1 ∧ z.1 ≤ t ∧ -(t : ℤ) ≤ z.2.1 ∧ z.2.1 ≤ t ∧
      -(t : ℤ) ≤ z.2.2 ∧ z.2.2 ≤ t := by
  simp [Box3, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Relaxation complexity `rc(X)` (defined via `sInf` of achievable facet counts). -/
noncomputable def rc3 (X : Finset Z3) : ℕ :=
  sInf {k : ℕ | ∃ P : Fin k → Halfspace3, IsRelaxation3 X P}

/-- Local relaxation complexity relative to a finite witness set `Y`. -/
noncomputable def rcOn3 (X Y : Finset Z3) : ℕ :=
  sInf {k : ℕ | ∃ P : Fin k → Halfspace3, Separates3 X Y P}

/-- Local relaxation complexity `rc_loc(X) = sup_t rc(X, Box3 t)`. -/
noncomputable def rcLoc3 (X : Finset Z3) : ℕ :=
  sSup {m : ℕ | ∃ t : ℕ, m = rcOn3 X (Box3 t)}

/-- Convex hull membership in R^3 via finite nonnegative weights summing to 1. -/
def InConv3 (X : Finset Z3) (p : R3) : Prop :=
  ∃ w : Z3 → ℝ, (∀ x ∈ X, 0 ≤ w x) ∧ (∑ x ∈ X, w x = 1) ∧
    (∑ x ∈ X, w x * (x.1 : ℝ) = p.1) ∧
    (∑ x ∈ X, w x * (x.2.1 : ℝ) = p.2.1) ∧
    (∑ x ∈ X, w x * (x.2.2 : ℝ) = p.2.2)

/-- `X ⊆ Z^3` is lattice-convex iff `conv(X) ∩ Z^3 = X`. -/
def LatticeConvex3 (X : Finset Z3) : Prop :=
  ∀ z : Z3, InConv3 X (ofZ3 z) ↔ z ∈ X

/-- Determinant of 3 integer vectors (columns). -/
def det3Z (u v w : Z3) : ℤ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- `X ⊆ Z^3` is full-dimensional iff it contains 4 affinely independent points. -/
def FullDim3 (X : Finset Z3) : Prop :=
  ∃ p0 ∈ X, ∃ p1 ∈ X, ∃ p2 ∈ X, ∃ p3 ∈ X,
    det3Z (p1.1 - p0.1, p1.2.1 - p0.2.1, p1.2.2 - p0.2.2)
          (p2.1 - p0.1, p2.2.1 - p0.2.1, p2.2.2 - p0.2.2)
          (p3.1 - p0.1, p3.2.1 - p0.2.1, p3.2.2 - p0.2.2) ≠ 0

lemma isRelaxation_imp_separates {X Y : Finset Z3} {k : ℕ} {P : Fin k → Halfspace3}
    (h : IsRelaxation3 X P) : Separates3 X Y P := by
  refine ⟨fun x hx => (h x).mpr hx, fun y _ hyX hP => hyX ((h y).mp hP)⟩

/-! ### Exact hiding-graph lower bound -/

/-- A segment `conv{u, v}` intersects `conv(X)` (hiding-graph edge). -/
def HidingEdge3 (X : Finset Z3) (u v : Z3) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    InConv3 X ((1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ),
               (1 - t) * (u.2.1 : ℝ) + t * (v.2.1 : ℝ),
               (1 - t) * (u.2.2 : ℝ) + t * (v.2.2 : ℝ))

/-- No single valid half-space for `X` can simultaneously violate both endpoints of a hiding edge. -/
lemma hidingEdge_no_common_sep {X : Finset Z3} {u v : Z3} {h : Halfspace3}
    (he : HidingEdge3 X u v)
    (hX : ∀ x ∈ X, h.sat (ofZ3 x))
    (hu : ¬ h.sat (ofZ3 u))
    (hv : ¬ h.sat (ofZ3 v)) : False := by
  rcases he with ⟨t, ht0, ht1, w, hw0, hw1, hx1, hx2, hx3⟩
  have hu' : h.b < dot3 h.a (ofZ3 u) := lt_of_not_ge hu
  have hv' : h.b < dot3 h.a (ofZ3 v) := lt_of_not_ge hv
  -- Convex combination of h.a . x <= h.b over x in X gives h.a . p <= h.b
  have hp_le : dot3 h.a ((1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ),
                         (1 - t) * (u.2.1 : ℝ) + t * (v.2.1 : ℝ),
                         (1 - t) * (u.2.2 : ℝ) + t * (v.2.2 : ℝ)) ≤ h.b := by
    have hsum : ∑ x ∈ X, w x * dot3 h.a (ofZ3 x) ≤ ∑ x ∈ X, w x * h.b := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (hX x hx) (hw0 x hx)
    have hrhs : ∑ x ∈ X, w x * h.b = h.b := by
      rw [← Finset.sum_mul, hw1, one_mul]
    have hlhs : ∑ x ∈ X, w x * dot3 h.a (ofZ3 x) =
        dot3 h.a ((1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ),
                  (1 - t) * (u.2.1 : ℝ) + t * (v.2.1 : ℝ),
                  (1 - t) * (u.2.2 : ℝ) + t * (v.2.2 : ℝ)) := by
      simp only [dot3, ofZ3, mul_add, Finset.sum_add_distrib]
      have s1 : ∑ x ∈ X, w x * (h.a.1 * (x.1 : ℝ)) = h.a.1 * ∑ x ∈ X, w x * (x.1 : ℝ) := by
        rw [Finset.mul_sum]; congr 1; ext x; ring
      have s2 : ∑ x ∈ X, w x * (h.a.2.1 * (x.2.1 : ℝ)) = h.a.2.1 * ∑ x ∈ X, w x * (x.2.1 : ℝ) := by
        rw [Finset.mul_sum]; congr 1; ext x; ring
      have s3 : ∑ x ∈ X, w x * (h.a.2.2 * (x.2.2 : ℝ)) = h.a.2.2 * ∑ x ∈ X, w x * (x.2.2 : ℝ) := by
        rw [Finset.mul_sum]; congr 1; ext x; ring
      rw [s1, s2, s3, hx1, hx2, hx3]
      dsimp only; ring
    linarith
  have hp_gt : h.b < dot3 h.a ((1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ),
                               (1 - t) * (u.2.1 : ℝ) + t * (v.2.1 : ℝ),
                               (1 - t) * (u.2.2 : ℝ) + t * (v.2.2 : ℝ)) := by
    have hlin : dot3 h.a ((1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ),
                          (1 - t) * (u.2.1 : ℝ) + t * (v.2.1 : ℝ),
                          (1 - t) * (u.2.2 : ℝ) + t * (v.2.2 : ℝ)) =
        (1 - t) * dot3 h.a (ofZ3 u) + t * dot3 h.a (ofZ3 v) := by
      simp only [dot3, ofZ3]; ring
    rw [hlin]
    have h1 : (1 - t) * h.b + t * h.b = h.b := by ring
    have h2 : (1 - t) * h.b ≤ (1 - t) * dot3 h.a (ofZ3 u) :=
      mul_le_mul_of_nonneg_left (le_of_lt hu') (by linarith)
    have h3 : t * h.b ≤ t * dot3 h.a (ofZ3 v) :=
      mul_le_mul_of_nonneg_left (le_of_lt hv') ht0
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · have h3s : t * h.b < t * dot3 h.a (ofZ3 v) := mul_lt_mul_of_pos_left hv' ht_pos
      linarith
  linarith

/-- If a `k`-facet polyhedron separates `X` from `Y \ X`, it induces a proper `k`-coloring
    of any hiding graph on vertices `V ⊆ Y \ X`. -/
lemma separates_induces_coloring {X Y : Finset Z3} {k : ℕ} {P : Fin k → Halfspace3}
    {n : ℕ} (V : Fin n → Z3) (E : List (Nat × Nat))
    (hsep : Separates3 X Y P)
    (hV_in : ∀ i : Fin n, V i ∈ Y ∧ V i ∉ X)
    (hE : ∀ e ∈ E, ∀ (hi : e.1 < n) (hj : e.2 < n), HidingEdge3 X (V ⟨e.1, hi⟩) (V ⟨e.2, hj⟩)) :
    ∃ col : Fin n → Fin k,
      ∀ e ∈ E, ∀ (hi : e.1 < n) (hj : e.2 < n), col ⟨e.1, hi⟩ ≠ col ⟨e.2, hj⟩ := by
  have hex : ∀ i : Fin n, ∃ c : Fin k, ¬ (P c).sat (ofZ3 (V i)) := by
    intro i
    have hnot : ¬ InPoly3 P (ofZ3 (V i)) := hsep.2 (V i) (hV_in i).1 (hV_in i).2
    simpa [InPoly3] using hnot
  choose col hcol using hex
  refine ⟨col, fun e he hi hj heq => ?_⟩
  have h1 := hcol ⟨e.1, hi⟩
  have h2 := hcol ⟨e.2, hj⟩
  rw [heq] at h1
  exact hidingEdge_no_common_sep (hE e he hi hj) (fun x hx => hsep.1 x hx (col ⟨e.2, hj⟩)) h1 h2

/-! ### Explicit 3-coloring refutation tree verifier -/

inductive RefuteTree
  | edge (v c w : Nat)
  | leaf (v w0 w1 w2 : Nat)
  | force (v c wA wB : Nat) (sub : RefuteTree)
  | split (v : Nat) (t0 t1 t2 : RefuteTree)

def hasEdge (E : List (Nat × Nat)) (u v : Nat) : Bool :=
  E.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

def lookupCol (assgn : List (Nat × Nat)) (v : Nat) : Option Nat :=
  match assgn.find? (fun p => p.1 == v) with
  | some (_, c) => some c
  | none => none

def checkRefute (n : Nat) (E : List (Nat × Nat)) (assgn : List (Nat × Nat)) : RefuteTree → Bool
  | .edge v c w =>
      (v < n) && hasEdge E v w && (lookupCol assgn v == some c) && (lookupCol assgn w == some c)
  | .leaf v w0 w1 w2 =>
      (v < n) &&
      hasEdge E v w0 && hasEdge E v w1 && hasEdge E v w2 &&
      (lookupCol assgn w0 == some 0) &&
      (lookupCol assgn w1 == some 1) &&
      (lookupCol assgn w2 == some 2)
  | .force v c wA wB sub =>
      match lookupCol assgn wA, lookupCol assgn wB with
      | some cA, some cB =>
          (v < n) && (c < 3) && (cA != cB) && (c != cA) && (c != cB) &&
          hasEdge E v wA && hasEdge E v wB &&
          checkRefute n E ((v, c) :: assgn) sub
      | _, _ => false
  | .split v t0 t1 t2 =>
      (v < n) &&
      checkRefute n E ((v, 0) :: assgn) t0 &&
      checkRefute n E ((v, 1) :: assgn) t1 &&
      checkRefute n E ((v, 2) :: assgn) t2

lemma lookupCol_sound {n : ℕ} {col : Fin n → Fin 3} {assgn : List (Nat × Nat)}
    (hassgn : ∀ p ∈ assgn, ∀ hp : p.1 < n, (col ⟨p.1, hp⟩).val = p.2)
    {w c : Nat} (hw : w < n) (hl : lookupCol assgn w = some c) :
    (col ⟨w, hw⟩).val = c := by
  unfold lookupCol at hl
  cases hf : assgn.find? (fun p => p.1 == w) with
  | none => rw [hf] at hl; cases hl
  | some p =>
    rw [hf] at hl
    injection hl with hc
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    subst hpred hc
    exact hassgn p hmem hw

lemma hasEdge_sound {n : ℕ} {E : List (Nat × Nat)} {col : Fin n → Fin 3}
    (hcol : ∀ e ∈ E, ∀ (hi : e.1 < n) (hj : e.2 < n), col ⟨e.1, hi⟩ ≠ col ⟨e.2, hj⟩)
    {u v : Nat} (hu : u < n) (hv : v < n) (he : hasEdge E u v = true) :
    col ⟨u, hu⟩ ≠ col ⟨v, hv⟩ := by
  unfold hasEdge at he
  rw [List.any_eq_true] at he
  rcases he with ⟨e, hmem, hcond⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcol e hmem hu hv
  · exact (hcol e hmem hv hu).symm

lemma lookupCol_lt_n_of_hasEdge {n : ℕ} {E : List (Nat × Nat)}
    (hE_lt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {u v : Nat} (he : hasEdge E u v = true) :
    u < n ∧ v < n := by
  unfold hasEdge at he
  rw [List.any_eq_true] at he
  rcases he with ⟨e, hmem, hcond⟩
  have ⟨h1, h2⟩ := hE_lt e hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

lemma checkRefute_sound {n : ℕ} {E : List (Nat × Nat)} {col : Fin n → Fin 3}
    (hE_lt : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hcol : ∀ e ∈ E, ∀ (hi : e.1 < n) (hj : e.2 < n), col ⟨e.1, hi⟩ ≠ col ⟨e.2, hj⟩) :
    ∀ (t : RefuteTree) (assgn : List (Nat × Nat)),
      (∀ p ∈ assgn, ∀ hp : p.1 < n, (col ⟨p.1, hp⟩).val = p.2) →
      checkRefute n E assgn t = true → False
  | .edge v c w, assgn, hassgn, h => by
      simp only [checkRefute, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hv, he⟩, hlv⟩, hlw⟩
      have hw := (lookupCol_lt_n_of_hasEdge hE_lt he).2
      have hcv := lookupCol_sound hassgn hv hlv
      have hcw := lookupCol_sound hassgn hw hlw
      exact hasEdge_sound hcol hv hw he (Fin.ext (hcv.trans hcw.symm))
  | .leaf v w0 w1 w2, assgn, hassgn, h => by
      simp only [checkRefute, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hv, he0⟩, he1⟩, he2⟩, hl0⟩, hl1⟩, hl2⟩
      have hw0 := (lookupCol_lt_n_of_hasEdge hE_lt he0).2
      have hw1 := (lookupCol_lt_n_of_hasEdge hE_lt he1).2
      have hw2 := (lookupCol_lt_n_of_hasEdge hE_lt he2).2
      have hc0 := lookupCol_sound hassgn hw0 hl0
      have hc1 := lookupCol_sound hassgn hw1 hl1
      have hc2 := lookupCol_sound hassgn hw2 hl2
      have hn0 := hasEdge_sound hcol hv hw0 he0
      have hn1 := hasEdge_sound hcol hv hw1 he1
      have hn2 := hasEdge_sound hcol hv hw2 he2
      have hval := (col ⟨v, hv⟩).isLt
      have hne0 : (col ⟨v, hv⟩).val ≠ 0 := fun h => hn0 (Fin.ext (h.trans hc0.symm))
      have hne1 : (col ⟨v, hv⟩).val ≠ 1 := fun h => hn1 (Fin.ext (h.trans hc1.symm))
      have hne2 : (col ⟨v, hv⟩).val ≠ 2 := fun h => hn2 (Fin.ext (h.trans hc2.symm))
      omega
  | .force v c wA wB sub, assgn, hassgn, h => by
      simp only [checkRefute] at h
      cases hlA : lookupCol assgn wA with
      | none => rw [hlA] at h; simp at h
      | some cA =>
        cases hlB : lookupCol assgn wB with
        | none => rw [hlA, hlB] at h; simp at h
        | some cB =>
          rw [hlA, hlB] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
          rcases h with ⟨⟨⟨⟨⟨⟨⟨hv, hc_lt⟩, hAB⟩, hcA⟩, hcB⟩, heA⟩, heB⟩, hsub⟩
          have hwA := (lookupCol_lt_n_of_hasEdge hE_lt heA).2
          have hwB := (lookupCol_lt_n_of_hasEdge hE_lt heB).2
          have hcolA := lookupCol_sound hassgn hwA hlA
          have hcolB := lookupCol_sound hassgn hwB hlB
          have hneA : (col ⟨v, hv⟩).val ≠ cA := fun h =>
            hasEdge_sound hcol hv hwA heA (Fin.ext (h.trans hcolA.symm))
          have hneB : (col ⟨v, hv⟩).val ≠ cB := fun h =>
            hasEdge_sound hcol hv hwB heB (Fin.ext (h.trans hcolB.symm))
          have hval := (col ⟨v, hv⟩).isLt
          have hltA : cA < 3 := hcolA ▸ (col ⟨wA, hwA⟩).isLt
          have hltB : cB < 3 := hcolB ▸ (col ⟨wB, hwB⟩).isLt
          have hv_eq : (col ⟨v, hv⟩).val = c := by omega
          apply checkRefute_sound hE_lt hcol sub ((v, c) :: assgn) _ hsub
          intro p hp hp_lt
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hmem
          · exact hv_eq
          · exact hassgn p hmem hp_lt
  | .split v t0 t1 t2, assgn, hassgn, h => by
      simp only [checkRefute, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hv, hb0⟩, hb1⟩, hb2⟩
      have hval := (col ⟨v, hv⟩).isLt
      by_cases h0 : (col ⟨v, hv⟩).val = 0
      · apply checkRefute_sound hE_lt hcol t0 ((v, 0) :: assgn) _ hb0
        intro p hp hp_lt; simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem; exact h0; exact hassgn p hmem hp_lt
      · by_cases h1 : (col ⟨v, hv⟩).val = 1
        · apply checkRefute_sound hE_lt hcol t1 ((v, 1) :: assgn) _ hb1
          intro p hp hp_lt; simp only [List.mem_cons] at hp
          rcases hp with rfl | hmem; exact h1; exact hassgn p hmem hp_lt
        · have h2 : (col ⟨v, hv⟩).val = 2 := by omega
          apply checkRefute_sound hE_lt hcol t2 ((v, 2) :: assgn) _ hb2
          intro p hp hp_lt; simp only [List.mem_cons] at hp
          rcases hp with rfl | hmem; exact h2; exact hassgn p hmem hp_lt

lemma fin3_perm_inj (c0 c1 : Fin 3) (h01 : c0 ≠ c1) :
    Function.Injective (fun c : Fin 3 => if c = c0 then (0 : Fin 3) else if c = c1 then 1 else 2) := by
  intro a b hab
  fin_cases c0 <;> fin_cases c1 <;> fin_cases a <;> fin_cases b <;> simp_all

/-- By `S_3` color symmetry on a single edge `(u0, v0)`, a refutation tree starting from
    `[(u0, 0), (v0, 1)]` proves non-3-colorability of `(V, E)`. -/
lemma not_three_colorable_of_refute {n : ℕ} {E : List (Nat × Nat)}
    (u0 v0 : Nat) (t : RefuteTree)
    (hE_lt : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (huv : hasEdge E u0 v0 = true)
    (ht : checkRefute n E [(u0, 0), (v0, 1)] t = true) :
    ¬ ∃ col : Fin n → Fin 3,
        ∀ e ∈ E, ∀ (hi : e.1 < n) (hj : e.2 < n), col ⟨e.1, hi⟩ ≠ col ⟨e.2, hj⟩ := by
  rintro ⟨col, hcol⟩
  have ⟨hu0, hv0⟩ := lookupCol_lt_n_of_hasEdge hE_lt huv
  have hne : col ⟨u0, hu0⟩ ≠ col ⟨v0, hv0⟩ := hasEdge_sound hcol hu0 hv0 huv
  let c0 := col ⟨u0, hu0⟩
  let c1 := col ⟨v0, hv0⟩
  let perm : Fin 3 → Fin 3 := fun c =>
    if c = c0 then 0 else if c = c1 then 1 else 2
  have hperm_inj : Function.Injective perm := fin3_perm_inj c0 c1 hne
  let col' : Fin n → Fin 3 := fun i => perm (col i)
  have hcol' : ∀ e ∈ E, ∀ (hi : e.1 < n) (hj : e.2 < n), col' ⟨e.1, hi⟩ ≠ col' ⟨e.2, hj⟩ := by
    intro e he hi hj heq
    exact hcol e he hi hj (hperm_inj heq)
  apply checkRefute_sound hE_lt hcol' t [(u0, 0), (v0, 1)] _ ht
  intro p hp hp_lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp [col', perm, c0]
  · simp [col', perm, c0, c1, hne.symm]

/-! ### Exact integer witness checker for hiding-graph edges -/

def checkEdgeWitness (Xlist Ylist : List Z3) (entry : Nat × Nat × Nat × Nat × List Nat) : Bool :=
  let (i, j, D, ti, ws) := entry
  match Ylist[i]?, Ylist[j]? with
  | some u, some v =>
      (D > 0) && (ti ≤ D) && (ws.length == Xlist.length) &&
      (ws.sum == D) &&
      let zpairs := List.zip ws Xlist
      let sx : ℤ := (zpairs.map fun p => (p.1 : ℤ) * p.2.1).sum
      let sy : ℤ := (zpairs.map fun p => (p.1 : ℤ) * p.2.2.1).sum
      let sz : ℤ := (zpairs.map fun p => (p.1 : ℤ) * p.2.2.2).sum
      (sx == ((D - ti : Nat) : ℤ) * u.1 + (ti : ℤ) * v.1) &&
      (sy == ((D - ti : Nat) : ℤ) * u.2.1 + (ti : ℤ) * v.2.1) &&
      (sz == ((D - ti : Nat) : ℤ) * u.2.2 + (ti : ℤ) * v.2.2)
  | _, _ => false

lemma zip_map_sum_cast (ws : List Nat) (Xs : List Z3) (f : Z3 → ℤ) :
    (((List.zip ws Xs).map fun p => (p.1 : ℤ) * f p.2).sum : ℝ) =
    ((List.zip ws Xs).map fun p => (p.1 : ℝ) * (f p.2 : ℝ)).sum := by
  induction ws generalizing Xs with
  | nil => simp
  | cons w ws ih =>
    cases Xs with
    | nil => simp
    | cons x Xs =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      rw [ih Xs]

lemma list_sum_zip_to_finset {Xlist : List Z3} (hnd : Xlist.Nodup) (ws : List Nat)
    (hlen : ws.length = Xlist.length) (D : ℕ) (hD : 0 < D) :
    ∃ w : Z3 → ℝ,
      (∀ x ∈ Xlist.toFinset, 0 ≤ w x) ∧
      (∑ x ∈ Xlist.toFinset, w x = (ws.sum : ℝ) / (D : ℝ)) ∧
      (∀ g : Z3 → ℝ,
        ∑ x ∈ Xlist.toFinset, w x * g x =
          ((List.zip ws Xlist).map fun p => (p.1 : ℝ) * g p.2).sum / (D : ℝ)) := by
  classical
  -- Induct on (ws, Xlist) using Nodup!
  induction ws generalizing Xlist with
  | nil =>
    cases Xlist with
    | nil =>
      exact ⟨fun _ => 0, by simp, by simp, fun _ => by simp⟩
    | cons _ _ => simp at hlen
  | cons c ws ih =>
    cases Xlist with
    | nil => simp at hlen
    | cons x Xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      rcases ih hnd.2 hlen with ⟨w0, hw0_nn, hw0_sum, hw0_g⟩
      refine ⟨fun z => if z = x then (c : ℝ) / (D : ℝ) else w0 z, ?_, ?_, ?_⟩
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp only [ite_true]; positivity
        · simp only [hzx, ite_false]
          have hz' : z ∈ Xs.toFinset := by
            simp only [List.toFinset_cons, Finset.mem_insert] at hz
            exact hz.resolve_left hzx
          exact hw0_nn z hz'
      · have hx_not : x ∉ Xs.toFinset := by simpa [List.mem_toFinset] using hnd.1
        rw [List.toFinset_cons, Finset.sum_insert hx_not]
        simp only [ite_true]
        have hcongr : ∑ z ∈ Xs.toFinset, (if z = x then (c : ℝ) / (D : ℝ) else w0 z) =
            ∑ z ∈ Xs.toFinset, w0 z := by
          apply Finset.sum_congr rfl
          intro z hz
          have hzx : z ≠ x := fun h => hx_not (h ▸ hz)
          simp [hzx]
        rw [hcongr, hw0_sum, List.sum_cons, Nat.cast_add, add_div]
      · intro g
        have hx_not : x ∉ Xs.toFinset := by simpa [List.mem_toFinset] using hnd.1
        rw [List.toFinset_cons, Finset.sum_insert hx_not]
        simp only [ite_true]
        have hcongr : ∑ z ∈ Xs.toFinset, (if z = x then (c : ℝ) / (D : ℝ) else w0 z) * g z =
            ∑ z ∈ Xs.toFinset, w0 z * g z := by
          apply Finset.sum_congr rfl
          intro z hz
          have hzx : z ≠ x := fun h => hx_not (h ▸ hz)
          simp [hzx]
        rw [hcongr, hw0_g g, List.zip_cons_cons, List.map_cons, List.sum_cons, add_div]
        ring

lemma checkEdgeWitness_sound {Xlist Ylist : List Z3} (hnd : Xlist.Nodup)
    {entry : Nat × Nat × Nat × Nat × List Nat}
    (hok : checkEdgeWitness Xlist Ylist entry = true)
    (hi : entry.1 < Ylist.length) (hj : entry.2.1 < Ylist.length) :
    HidingEdge3 Xlist.toFinset (Ylist.get ⟨entry.1, hi⟩) (Ylist.get ⟨entry.2.1, hj⟩) := by
  rcases entry with ⟨i, j, D, ti, ws⟩
  simp only [checkEdgeWitness] at hok
  have hgi : Ylist[i]? = some (Ylist.get ⟨i, hi⟩) := by simp [List.getElem?_eq_getElem hi]
  have hgj : Ylist[j]? = some (Ylist.get ⟨j, hj⟩) := by simp [List.getElem?_eq_getElem hj]
  rw [hgi, hgj] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hok
  rcases hok with ⟨hD_pos, hti_le, hlen, hsum, hsx, hsy, hsz⟩
  set u := Ylist.get ⟨i, hi⟩
  set v := Ylist.get ⟨j, hj⟩
  rcases list_sum_zip_to_finset hnd ws hlen D hD_pos with ⟨w, hw_nn, hw_sum, hw_g⟩
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD_pos)
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  refine ⟨(ti : ℝ) / (D : ℝ), by positivity, (div_le_one hD_pos_r).mpr (Nat.cast_le.mpr hti_le),
          w, hw_nn, ?_, ?_, ?_, ?_⟩
  · rw [hw_sum, hsum, div_self hD_ne]
  · rw [hw_g (fun x => (x.1 : ℝ)), ← zip_map_sum_cast ws Xlist (fun x => x.1), hsx]
    have hsub : ((D - ti : Nat) : ℝ) = (D : ℝ) - (ti : ℝ) := Nat.cast_sub hti_le
    dsimp only; push_cast [hsub]; field_simp [hD_ne]
  · rw [hw_g (fun x => (x.2.1 : ℝ)), ← zip_map_sum_cast ws Xlist (fun x => x.2.1), hsy]
    have hsub : ((D - ti : Nat) : ℝ) = (D : ℝ) - (ti : ℝ) := Nat.cast_sub hti_le
    dsimp only; push_cast [hsub]; field_simp [hD_ne]
  · rw [hw_g (fun x => (x.2.2 : ℝ)), ← zip_map_sum_cast ws Xlist (fun x => x.2.2), hsz]
    have hsub : ((D - ti : Nat) : ℝ) = (D : ℝ) - (ti : ℝ) := Nat.cast_sub hti_le
    dsimp only; push_cast [hsub]; field_simp [hD_ne]

/-! ### Base Certificate 1: Standard 3-simplex `Delta3` (`rcOn >= 4`) -/

def delta3List : List Z3 := [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]
def delta3YList : List Z3 := [
  (0, 1, 1), (1, 0, 1), (0, 2, 0), (1, 1, -1), (1, 1, -2), (0, 0, -1), (-1, 0, 1),
  (-1, 0, 0), (2, 0, 0), (0, 0, 2), (2, 0, -1), (-1, 0, 2), (0, -1, 1), (0, -1, 0),
  (1, 1, 1), (-1, 1, 0), (1, 1, 0), (0, 2, -1), (0, -1, 2), (-2, 1, 1), (-1, 1, 1),
  (2, -1, 0), (-1, 2, 0), (1, 0, -1), (1, -1, 0), (1, -1, 1), (1, -2, 1), (0, 1, -1)
]

def delta3Witnesses : List (Nat × Nat × Nat × Nat × List Nat) := [
  (0, 5, 3, 1, [0, 0, 2, 1]),
  (0, 13, 3, 1, [0, 0, 1, 2]),
  (0, 23, 2, 1, [0, 1, 1, 0]),
  (0, 24, 2, 1, [0, 1, 0, 1]),
  (1, 5, 3, 1, [0, 2, 0, 1]),
  (1, 7, 3, 1, [0, 1, 0, 2]),
  (1, 15, 2, 1, [0, 0, 1, 1]),
  (1, 23, 2, 1, [0, 2, 0, 0]),
  (1, 27, 2, 1, [0, 1, 1, 0]),
  (2, 12, 2, 1, [0, 0, 1, 1]),
  (2, 24, 2, 1, [0, 1, 1, 0]),
  (2, 26, 2, 1, [0, 1, 0, 1]),
  (3, 6, 2, 1, [1, 0, 1, 0]),
  (3, 11, 3, 1, [0, 1, 2, 0]),
  (3, 12, 2, 1, [1, 1, 0, 0]),
  (3, 18, 3, 1, [0, 2, 1, 0]),
  (3, 20, 2, 1, [0, 0, 2, 0]),
  (3, 25, 2, 1, [0, 2, 0, 0]),
  (4, 9, 2, 1, [0, 1, 1, 0]),
  (4, 11, 2, 1, [1, 0, 1, 0]),
  (4, 18, 2, 1, [1, 1, 0, 0]),
  (5, 14, 2, 1, [0, 1, 1, 0]),
  (6, 8, 2, 1, [0, 1, 0, 1]),
  (6, 10, 2, 1, [1, 1, 0, 0]),
  (6, 16, 2, 1, [0, 0, 1, 1]),
  (7, 14, 2, 1, [0, 0, 1, 1]),
  (7, 16, 3, 2, [0, 1, 2, 0]),
  (8, 15, 2, 1, [0, 1, 1, 0]),
  (8, 19, 2, 1, [0, 0, 1, 1]),
  (9, 23, 2, 1, [0, 1, 0, 1]),
  (9, 27, 2, 1, [0, 0, 1, 1]),
  (10, 19, 2, 1, [1, 0, 1, 0]),
  (10, 20, 3, 2, [0, 0, 2, 1]),
  (11, 23, 2, 1, [1, 0, 0, 1]),
  (12, 16, 2, 1, [0, 1, 0, 1]),
  (12, 17, 2, 1, [1, 0, 1, 0]),
  (13, 14, 2, 1, [0, 1, 0, 1]),
  (13, 16, 3, 2, [0, 2, 1, 0]),
  (15, 16, 2, 1, [0, 0, 2, 0]),
  (15, 21, 2, 1, [1, 1, 0, 0]),
  (15, 25, 2, 1, [1, 0, 0, 1]),
  (16, 24, 2, 1, [0, 2, 0, 0]),
  (17, 25, 3, 2, [0, 2, 0, 1]),
  (17, 26, 2, 1, [1, 1, 0, 0]),
  (18, 27, 2, 1, [1, 0, 0, 1]),
  (19, 21, 2, 1, [1, 0, 0, 1]),
  (20, 21, 3, 1, [0, 0, 1, 2]),
  (20, 23, 2, 1, [1, 0, 1, 0]),
  (20, 24, 2, 1, [1, 0, 0, 1]),
  (21, 22, 3, 2, [0, 0, 3, 0]),
  (22, 24, 2, 1, [1, 0, 1, 0]),
  (22, 25, 3, 2, [0, 1, 0, 2]),
  (22, 26, 2, 1, [1, 0, 0, 1]),
  (25, 27, 2, 1, [1, 1, 0, 0])
]

def delta3Edges : List (Nat × Nat) := delta3Witnesses.map fun e => (e.1, e.2.1)

def delta3Tree : RefuteTree := (.split 20 (.edge 20 0 3) (.split 23 (.split 1 (.edge 1 0 23) (.split 15 (.force 21 2 15 20 (.split 25 (.edge 25 0 15) (.force 22 0 25 21 (.force 24 2 22 20 (.force 0 1 23 24 (.force 16 1 15 24 (.force 6 2 3 16 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21)))))))) (.force 27 0 1 25 (.split 22 (.force 24 2 22 20 (.force 0 1 23 24 (.force 16 1 15 24 (.force 6 2 3 16 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21))))))) (.split 24 (.split 16 (.edge 16 0 24) (.force 6 2 3 16 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21)))) (.force 6 1 3 16 (.force 7 0 1 16 (.force 8 2 15 6 (.force 12 1 3 16 (.force 2 2 24 12 (.force 17 0 12 25 (.leaf 26 17 22 2)))))))) (.edge 24 1 22) (.force 0 1 23 24 (.force 16 1 15 24 (.force 6 2 3 16 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21))))))) (.edge 22 2 21))))) (.edge 15 1 1) (.force 21 0 20 15 (.force 25 1 3 15 (.force 22 2 21 25 (.force 24 0 20 22 (.force 16 1 24 15 (.force 6 2 3 16 (.force 10 0 20 6 (.force 12 2 3 16 (.force 2 1 24 12 (.force 17 0 25 12 (.leaf 26 17 2 22)))))))))))) (.split 15 (.force 21 2 15 20 (.split 25 (.edge 25 0 15) (.force 22 0 25 21 (.force 24 2 22 20 (.force 0 1 23 24 (.force 5 0 0 1 (.force 16 1 15 24 (.force 6 2 3 16 (.force 7 0 16 1 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21)))))))))) (.split 22 (.force 24 2 22 20 (.force 0 1 23 24 (.force 5 0 0 1 (.force 16 1 15 24 (.force 6 2 3 16 (.force 7 0 16 1 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21))))))))) (.split 24 (.split 16 (.edge 16 0 24) (.force 6 2 3 16 (.force 7 0 16 1 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21))))) (.force 6 1 3 16 (.force 8 2 15 6 (.force 12 1 3 16 (.force 2 2 24 12 (.force 17 0 12 25 (.leaf 26 17 22 2))))))) (.edge 24 1 22) (.force 0 1 23 24 (.force 5 0 0 1 (.force 16 1 15 24 (.force 6 2 3 16 (.force 7 0 16 1 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21))))))))) (.edge 22 2 21)))) (.force 25 2 3 15 (.split 21 (.force 22 1 21 25 (.split 24 (.force 16 2 24 15 (.force 6 1 3 16 (.force 12 1 3 16 (.force 2 2 24 12 (.force 17 0 12 25 (.leaf 26 17 22 2)))))) (.edge 24 1 22) (.force 0 1 23 24 (.force 5 0 0 1 (.force 16 0 15 24 (.force 7 1 16 1 (.force 13 2 16 0 (.leaf 14 5 7 13)))))))) (.edge 21 1 15) (.split 22 (.force 24 2 22 20 (.force 0 1 23 24 (.force 5 0 0 1 (.force 16 0 15 24 (.force 7 1 16 1 (.force 13 2 16 0 (.leaf 14 5 7 13))))))) (.split 24 (.force 16 2 24 15 (.force 6 1 3 16 (.force 12 1 3 16 (.force 2 2 24 12 (.force 17 0 12 25 (.leaf 26 17 22 2)))))) (.edge 24 1 22) (.force 0 1 23 24 (.force 5 0 0 1 (.force 16 0 15 24 (.force 7 1 16 1 (.force 13 2 16 0 (.leaf 14 5 7 13))))))) (.edge 22 2 21)))) (.edge 15 2 1))) (.edge 23 1 20) (.split 1 (.split 15 (.edge 15 0 1) (.force 25 2 3 15 (.force 27 1 1 25 (.force 9 0 27 23 (.force 4 2 9 11 (.leaf 18 3 27 4))))) (.force 21 0 20 15 (.force 25 1 3 15 (.force 22 2 21 25 (.force 24 0 20 22 (.force 0 1 24 23 (.force 5 2 1 0 (.force 16 1 24 15 (.force 6 2 3 16 (.force 7 2 1 16 (.force 10 0 20 6 (.force 12 2 3 16 (.force 2 1 24 12 (.force 17 0 25 12 (.leaf 26 17 2 22))))))))))))))) (.split 15 (.force 21 2 15 20 (.split 25 (.edge 25 0 15) (.force 22 0 25 21 (.force 24 2 22 20 (.force 16 1 15 24 (.force 6 2 3 16 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21))))))) (.force 27 0 1 25 (.force 9 1 27 23 (.split 22 (.force 24 2 22 20 (.force 16 1 15 24 (.force 6 2 3 16 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21)))))) (.split 24 (.force 0 1 24 23 (.split 16 (.edge 16 0 24) (.force 6 2 3 16 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21)))) (.force 6 1 3 16 (.force 7 0 1 16 (.force 8 2 15 6 (.force 12 1 3 16 (.force 2 2 24 12 (.force 13 0 0 16 (.force 17 0 12 25 (.leaf 26 17 22 2)))))))))) (.edge 24 1 22) (.force 16 1 15 24 (.force 6 2 3 16 (.force 8 1 15 6 (.force 10 0 20 6 (.leaf 19 10 8 21)))))) (.edge 22 2 21)))))) (.edge 15 1 1) (.force 21 0 20 15 (.force 25 1 3 15 (.force 22 2 21 25 (.force 24 0 20 22 (.force 0 1 24 23 (.force 16 1 24 15 (.force 6 2 3 16 (.force 10 0 20 6 (.force 12 2 3 16 (.force 2 1 24 12 (.force 17 0 25 12 (.leaf 26 17 2 22))))))))))))) (.edge 1 2 23))) (.force 23 0 11 20 (.split 1 (.edge 1 0 23) (.split 15 (.force 21 1 15 20 (.split 25 (.edge 25 0 15) (.split 22 (.force 24 1 22 20 (.force 0 2 23 24 (.force 5 0 1 0 (.force 16 2 15 24 (.force 6 1 3 16 (.force 7 0 1 16 (.force 8 2 15 6 (.force 10 0 6 20 (.leaf 19 10 21 8))))))))) (.edge 22 1 21) (.split 24 (.split 16 (.edge 16 0 24) (.force 6 2 3 16 (.force 8 1 15 6 (.force 12 2 3 16 (.force 2 1 24 12 (.force 17 0 25 12 (.leaf 26 17 2 22)))))) (.force 6 1 3 16 (.force 7 0 1 16 (.force 8 2 15 6 (.force 10 0 6 20 (.leaf 19 10 21 8)))))) (.force 0 2 23 24 (.force 5 0 1 0 (.force 16 2 15 24 (.force 6 1 3 16 (.force 7 0 1 16 (.force 8 2 15 6 (.force 10 0 6 20 (.leaf 19 10 21 8)))))))) (.edge 24 2 22))) (.force 22 0 21 25 (.force 24 1 22 20 (.force 0 2 23 24 (.force 5 0 1 0 (.force 16 2 15 24 (.force 6 1 3 16 (.force 7 0 1 16 (.force 8 2 15 6 (.force 10 0 6 20 (.leaf 19 10 21 8)))))))))))) (.edge 15 1 1) (.force 25 1 3 15 (.split 21 (.force 22 2 21 25 (.split 24 (.force 16 1 24 15 (.force 6 2 3 16 (.force 12 2 3 16 (.force 2 1 24 12 (.force 17 0 25 12 (.leaf 26 17 2 22)))))) (.force 0 2 23 24 (.force 5 0 1 0 (.force 16 0 24 15 (.force 7 2 16 1 (.force 13 1 16 0 (.leaf 14 5 13 7)))))) (.edge 24 2 22))) (.split 22 (.force 24 1 22 20 (.force 0 2 23 24 (.force 5 0 1 0 (.force 16 0 24 15 (.force 7 2 16 1 (.force 13 1 16 0 (.leaf 14 5 13 7))))))) (.edge 22 1 21) (.split 24 (.force 16 1 24 15 (.force 6 2 3 16 (.force 12 2 3 16 (.force 2 1 24 12 (.force 17 0 25 12 (.leaf 26 17 2 22)))))) (.force 0 2 23 24 (.force 5 0 1 0 (.force 16 0 24 15 (.force 7 2 16 1 (.force 13 1 16 0 (.leaf 14 5 13 7)))))) (.edge 24 2 22))) (.edge 21 2 15)))) (.split 15 (.force 21 1 15 20 (.split 25 (.edge 25 0 15) (.force 27 0 25 1 (.split 22 (.force 24 1 22 20 (.force 0 2 23 24 (.force 16 2 15 24 (.force 6 1 3 16 (.force 8 2 15 6 (.force 10 0 6 20 (.leaf 19 10 21 8))))))) (.edge 22 1 21) (.split 24 (.split 16 (.edge 16 0 24) (.force 6 2 3 16 (.force 7 0 16 1 (.force 8 1 15 6 (.force 12 2 3 16 (.force 2 1 24 12 (.force 17 0 25 12 (.leaf 26 17 2 22))))))) (.force 6 1 3 16 (.force 8 2 15 6 (.force 10 0 6 20 (.leaf 19 10 21 8))))) (.force 0 2 23 24 (.force 16 2 15 24 (.force 6 1 3 16 (.force 8 2 15 6 (.force 10 0 6 20 (.leaf 19 10 21 8)))))) (.edge 24 2 22)))) (.force 22 0 21 25 (.force 24 1 22 20 (.force 0 2 23 24 (.force 16 2 15 24 (.force 6 1 3 16 (.force 8 2 15 6 (.force 10 0 6 20 (.leaf 19 10 21 8)))))))))) (.force 21 0 15 20 (.force 25 2 3 15 (.force 22 1 21 25 (.force 24 0 22 20 (.force 16 2 24 15 (.force 6 1 3 16 (.force 10 0 6 20 (.force 12 1 3 16 (.force 2 2 24 12 (.force 17 0 12 25 (.leaf 26 17 22 2))))))))))) (.edge 15 2 1)))))

lemma delta3_cert_check :
    delta3List.Nodup ∧
    (delta3YList.all fun y => decide (y ∉ delta3List)) = true ∧
    (delta3Witnesses.all fun e => e.1 < delta3YList.length && e.2.1 < delta3YList.length &&
      checkEdgeWitness delta3List delta3YList e) = true ∧
    hasEdge delta3Edges 3 11 = true ∧
    checkRefute delta3YList.length delta3Edges [(3, 0), (11, 1)] delta3Tree = true := by
  decide

theorem delta3_no_3facet_sep {k : ℕ} (hk : k ≤ 3) (P : Fin k → Halfspace3) :
    ¬ Separates3 delta3List.toFinset delta3YList.toFinset P := by
  intro hsep
  have hchk := delta3_cert_check
  -- Lift `P : Fin k → Halfspace3` to `Fin 3 → Halfspace3` (if k=0, no separation; if k>0, pad with P 0)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hy0 : (0, 1, 1) ∈ delta3YList.toFinset := by decide
    have hy0n : (0, 1, 1) ∉ delta3List.toFinset := by decide
    exact hsep.2 (0, 1, 1) hy0 hy0n (fun i => Fin.elim0 i)
  let P3 : Fin 3 → Halfspace3 := fun i =>
    if hi : i.val < k then P ⟨i.val, hi⟩ else P ⟨0, hk_pos⟩
  have hsep3 : Separates3 delta3List.toFinset delta3YList.toFinset P3 := by
    refine ⟨fun x hx i => ?_, fun y hy hyX hP3 => hsep.2 y hy hyX (fun i => ?_)⟩
    · dsimp only [P3]; split_ifs with hi
      · exact hsep.1 x hx ⟨i.val, hi⟩
      · exact hsep.1 x hx ⟨0, hk_pos⟩
    · have hi3 : i.val < 3 := by omega
      have hsat := hP3 ⟨i.val, hi3⟩
      simpa [P3, i.isLt] using hsat
  have hV_in : ∀ i : Fin delta3YList.length,
      delta3YList.get i ∈ delta3YList.toFinset ∧ delta3YList.get i ∉ delta3List.toFinset := by
    intro i
    have hmem : delta3YList.get i ∈ delta3YList := List.get_mem _ _
    refine ⟨List.mem_toFinset.mpr hmem, ?_⟩
    have hall := List.all_eq_true.mp hchk.2.1 (delta3YList.get i) hmem
    simp only [decide_eq_true_eq] at hall
    simpa [List.mem_toFinset] using hall
  have hE_all := List.all_eq_true.mp hchk.2.2.1
  have hE_lt : ∀ e ∈ delta3Edges, e.1 < delta3YList.length ∧ e.2 < delta3YList.length := by
    intro e he
    simp only [delta3Edges, List.mem_map] at he
    rcases he with ⟨w, hw, rfl⟩
    have hok := hE_all w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1, hok.1.2⟩
  have hE_hid : ∀ e ∈ delta3Edges, ∀ (hi : e.1 < delta3YList.length) (hj : e.2 < delta3YList.length),
      HidingEdge3 delta3List.toFinset (delta3YList.get ⟨e.1, hi⟩) (delta3YList.get ⟨e.2, hj⟩) := by
    intro e he hi hj
    simp only [delta3Edges, List.mem_map] at he
    rcases he with ⟨w, hw, rfl⟩
    have hok := hE_all w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact checkEdgeWitness_sound hchk.1 hok.2 hi hj
  have hcol := separates_induces_coloring (fun i : Fin delta3YList.length => delta3YList.get i)
    delta3Edges hsep3 hV_in hE_hid
  exact not_three_colorable_of_refute 3 11 delta3Tree hE_lt hchk.2.2.2.1 hchk.2.2.2.2 hcol

/-! ### Base Certificate 2: 5-point Square Pyramid (`rcOn >= 4`) -/

def sqPyrList : List Z3 := [(0,0,0), (0,0,1), (1,0,1), (0,1,1), (1,1,1)]
def sqPyrYList : List Z3 := [
  (-1, -1, 0), (-1, 0, 0), (-1, 0, 1), (-1, 1, 0), (-1, 1, 1), (0, -1, 0),
  (0, -1, 1), (0, 2, 0), (0, 2, 1), (1, -1, 0), (1, -1, 1), (1, 0, 0),
  (1, 0, 2), (1, 1, 0), (1, 2, 1), (1, 2, 2), (2, 0, 1), (2, 1, 1)
]

def sqPyrWitnesses : List (Nat × Nat × Nat × Nat × List Nat) := [
  (0, 13, 2, 1, [2, 0, 0, 0, 0]),
  (0, 14, 2, 1, [1, 0, 0, 1, 0]),
  (0, 15, 2, 1, [0, 1, 0, 1, 0]),
  (0, 17, 2, 1, [1, 0, 1, 0, 0]),
  (1, 11, 2, 1, [2, 0, 0, 0, 0]),
  (1, 12, 2, 1, [0, 2, 0, 0, 0]),
  (1, 15, 2, 1, [0, 0, 0, 2, 0]),
  (1, 16, 2, 1, [1, 0, 1, 0, 0]),
  (1, 17, 3, 1, [2, 0, 0, 1, 0]),
  (2, 11, 2, 1, [1, 1, 0, 0, 0]),
  (2, 13, 2, 1, [1, 0, 0, 1, 0]),
  (2, 14, 2, 1, [0, 0, 0, 2, 0]),
  (2, 16, 3, 1, [0, 3, 0, 0, 0]),
  (2, 17, 2, 1, [0, 0, 1, 1, 0]),
  (3, 9, 2, 1, [2, 0, 0, 0, 0]),
  (3, 10, 2, 1, [1, 1, 0, 0, 0]),
  (3, 12, 2, 1, [0, 1, 0, 1, 0]),
  (3, 16, 2, 1, [1, 0, 0, 0, 1]),
  (4, 9, 2, 1, [1, 1, 0, 0, 0]),
  (4, 10, 2, 1, [0, 2, 0, 0, 0]),
  (4, 11, 3, 2, [2, 0, 0, 0, 1]),
  (4, 16, 3, 2, [0, 0, 2, 0, 1]),
  (4, 17, 3, 1, [0, 0, 0, 3, 0]),
  (5, 7, 3, 1, [3, 0, 0, 0, 0]),
  (5, 8, 2, 1, [1, 0, 0, 1, 0]),
  (5, 14, 3, 1, [2, 0, 1, 0, 0]),
  (5, 15, 3, 1, [1, 1, 1, 0, 0]),
  (6, 7, 3, 1, [1, 2, 0, 0, 0]),
  (6, 8, 3, 1, [0, 3, 0, 0, 0]),
  (6, 13, 2, 1, [1, 0, 1, 0, 0]),
  (6, 14, 2, 1, [0, 0, 1, 1, 0]),
  (6, 17, 2, 1, [0, 0, 2, 0, 0]),
  (7, 10, 3, 2, [1, 0, 2, 0, 0]),
  (7, 12, 2, 1, [0, 0, 0, 1, 1]),
  (8, 9, 2, 1, [1, 0, 0, 0, 1]),
  (8, 10, 2, 1, [0, 1, 0, 0, 1]),
  (8, 16, 2, 1, [0, 0, 0, 0, 2]),
  (9, 15, 2, 1, [0, 0, 1, 0, 1]),
  (10, 14, 3, 1, [0, 0, 3, 0, 0]),
  (11, 12, 2, 1, [0, 0, 2, 0, 0]),
  (11, 15, 2, 1, [0, 0, 0, 0, 2]),
  (12, 13, 2, 1, [0, 0, 1, 0, 1])
]

def sqPyrEdges : List (Nat × Nat) := sqPyrWitnesses.map fun e => (e.1, e.2.1)

def sqPyrTree : RefuteTree := (.force 12 2 1 11 (.force 15 2 1 11 (.split 2 (.force 13 1 2 12 (.force 0 0 13 15 (.split 17 (.edge 17 0 2) (.split 4 (.force 9 1 4 15 (.force 3 0 9 12 (.split 16 (.edge 16 0 4) (.split 6 (.force 7 1 6 12 (.force 5 0 7 15 (.force 8 2 6 16 (.leaf 10 4 7 8)))) (.edge 6 1 17) (.force 8 0 16 6 (.force 5 1 8 15 (.leaf 14 2 5 6)))) (.force 8 0 9 16 (.force 5 1 8 15 (.force 6 2 8 17 (.leaf 14 2 5 6))))))) (.edge 4 1 17) (.force 16 1 2 4 (.force 3 0 16 12 (.force 9 1 3 15 (.force 10 1 3 4 (.force 7 0 10 12 (.force 5 1 7 15 (.force 6 2 7 17 (.leaf 14 2 10 6))))))))) (.force 4 0 11 17 (.force 6 0 13 17 (.force 7 1 6 12 (.force 5 0 7 15 (.force 9 1 4 15 (.force 3 0 9 12 (.force 8 2 6 9 (.leaf 10 4 7 8))))))))))) (.edge 2 1 11) (.force 16 1 1 2 (.force 3 0 16 12 (.force 9 1 3 15 (.force 17 1 1 2 (.force 0 0 17 15 (.force 13 1 0 12 (.force 14 1 0 2 (.force 5 0 14 15 (.force 7 1 5 12 (.force 8 2 5 16 (.leaf 10 3 14 8))))))))))))))

lemma sqPyr_cert_check :
    sqPyrList.Nodup ∧
    (sqPyrYList.all fun y => decide (y ∉ sqPyrList)) = true ∧
    (sqPyrWitnesses.all fun e => e.1 < sqPyrYList.length && e.2.1 < sqPyrYList.length &&
      checkEdgeWitness sqPyrList sqPyrYList e) = true ∧
    hasEdge sqPyrEdges 1 11 = true ∧
    checkRefute sqPyrYList.length sqPyrEdges [(1, 0), (11, 1)] sqPyrTree = true := by
  decide

theorem sqPyr_no_3facet_sep {k : ℕ} (hk : k ≤ 3) (P : Fin k → Halfspace3) :
    ¬ Separates3 sqPyrList.toFinset sqPyrYList.toFinset P := by
  intro hsep
  have hchk := sqPyr_cert_check
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hy0 : (-1, -1, 0) ∈ sqPyrYList.toFinset := by decide
    have hy0n : (-1, -1, 0) ∉ sqPyrList.toFinset := by decide
    exact hsep.2 (-1, -1, 0) hy0 hy0n (fun i => Fin.elim0 i)
  let P3 : Fin 3 → Halfspace3 := fun i =>
    if hi : i.val < k then P ⟨i.val, hi⟩ else P ⟨0, hk_pos⟩
  have hsep3 : Separates3 sqPyrList.toFinset sqPyrYList.toFinset P3 := by
    refine ⟨fun x hx i => ?_, fun y hy hyX hP3 => hsep.2 y hy hyX (fun i => ?_)⟩
    · dsimp only [P3]; split_ifs with hi
      · exact hsep.1 x hx ⟨i.val, hi⟩
      · exact hsep.1 x hx ⟨0, hk_pos⟩
    · have hi3 : i.val < 3 := by omega
      have hsat := hP3 ⟨i.val, hi3⟩
      simpa [P3, i.isLt] using hsat
  have hV_in : ∀ i : Fin sqPyrYList.length,
      sqPyrYList.get i ∈ sqPyrYList.toFinset ∧ sqPyrYList.get i ∉ sqPyrList.toFinset := by
    intro i
    have hmem : sqPyrYList.get i ∈ sqPyrYList := List.get_mem _ _
    refine ⟨List.mem_toFinset.mpr hmem, ?_⟩
    have hall := List.all_eq_true.mp hchk.2.1 (sqPyrYList.get i) hmem
    simp only [decide_eq_true_eq] at hall
    simpa [List.mem_toFinset] using hall
  have hE_all := List.all_eq_true.mp hchk.2.2.1
  have hE_lt : ∀ e ∈ sqPyrEdges, e.1 < sqPyrYList.length ∧ e.2 < sqPyrYList.length := by
    intro e he
    simp only [sqPyrEdges, List.mem_map] at he
    rcases he with ⟨w, hw, rfl⟩
    have hok := hE_all w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1, hok.1.2⟩
  have hE_hid : ∀ e ∈ sqPyrEdges, ∀ (hi : e.1 < sqPyrYList.length) (hj : e.2 < sqPyrYList.length),
      HidingEdge3 sqPyrList.toFinset (sqPyrYList.get ⟨e.1, hi⟩) (sqPyrYList.get ⟨e.2, hj⟩) := by
    intro e he hi hj
    simp only [sqPyrEdges, List.mem_map] at he
    rcases he with ⟨w, hw, rfl⟩
    have hok := hE_all w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact checkEdgeWitness_sound hchk.1 hok.2 hi hj
  have hcol := separates_induces_coloring (fun i : Fin sqPyrYList.length => sqPyrYList.get i)
    sqPyrEdges hsep3 hV_in hE_hid
  exact not_three_colorable_of_refute 1 11 sqPyrTree hE_lt hchk.2.2.2.1 hchk.2.2.2.2 hcol

#print axioms delta3_no_3facet_sep
#print axioms sqPyr_no_3facet_sep

end AHSC10
