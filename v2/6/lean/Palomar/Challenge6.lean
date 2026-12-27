module

public import Mathlib

@[expose] public section

/-! ### From `Defs` -/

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

end AHSC10

/-! ### From `AHS10` -/

noncomputable section

namespace AuditC10

open AHSC10 Set Filter

open scoped Topology

set_option autoImplicit false

variable {α : Type}

/-- Averkov–Hojny–Schymura, Conjecture 10 in dimension 3.
    The only hypotheses are the two domain conditions on the finite input. -/
theorem conjecture10 (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y := by
  sorry

/-- The box supremum and all finite-comparison supremum.
    The order argument follows AHSC10.Main with the witness supplied here. -/
theorem conjecture10_local
    (X : Finset Z3) (hFD : FullDim3 X) (hLC : LatticeConvex3 X) :
    rcLoc3 X = rc3 X ∧
    sSup {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = m} = rc3 X := by
  sorry

end AuditC10

end
