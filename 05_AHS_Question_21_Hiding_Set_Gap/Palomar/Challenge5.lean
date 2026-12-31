module

public import Mathlib

@[expose] public section

/-! ### From `Q21Data` -/

namespace Q21

/-- the periodic perturbation `psi(x mod 4, y mod 4)` of the manuscript, section 2 -/
def psi (i j : Int) : Int :=
  if i = 0 ∧ j = 0 then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 15
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 10
  else 20

/-- the lifting `phi(x,y) = 20x^2 - 18xy + 20y^2 + psi(x mod 4, y mod 4)` -/
def phi (x y : Int) : Int := 20 * x * x - 18 * x * y + 20 * y * y + psi (x % 4) (y % 4)

end Q21

/-! ### From `Q21Core` -/

namespace Q21

/-- `D = {0, ..., 4k-1}^2` -/
def Dset (k : ℕ) : Finset (ℤ × ℤ) := Finset.Icc 0 (4 * (k : ℤ) - 1) ×ˢ Finset.Icc 0 (4 * (k : ℤ) - 1)

end Q21

/-! ### From `Q21Main` -/

namespace Q21

/-- the inclusion `Z^d → R^d` -/
def emb {d : ℕ} (p : Fin d → ℤ) : Fin d → ℝ := fun i => (p i : ℝ)

/-- `X` is lattice-convex: `conv(X) ∩ Z^d = X` -/
def LatticeConvex {d : ℕ} (X : Finset (Fin d → ℤ)) : Prop :=
  ∀ p : Fin d → ℤ, emb p ∈ convexHull ℝ (emb '' (X : Set (Fin d → ℤ))) → p ∈ X

/-- `X` is full-dimensional: its affine hull is `R^d` -/
def FullDim {d : ℕ} (X : Finset (Fin d → ℤ)) : Prop :=
  affineSpan ℝ (emb '' (X : Set (Fin d → ℤ))) = ⊤

/-- `a_i . x <= b_i` (`i < n`) is a relaxation of `X`: its integer points are exactly `X` -/
def IsRelaxation {d n : ℕ} (X : Finset (Fin d → ℤ)) (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ) : Prop :=
  ∀ p : Fin d → ℤ, p ∈ X ↔ ∀ i, ∑ j, a i j * (p j : ℝ) ≤ b i

/-- `H` is a hiding set of `X`: its points lie outside `X`, and the segment between any two distinct points of `H` meets the convex hull of `X`. -/
def IsHidingSet {d : ℕ} (X H : Finset (Fin d → ℤ)) : Prop :=
  (∀ h ∈ H, h ∉ X) ∧ ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
    (segment ℝ (emb x) (emb y) ∩ convexHull ℝ (emb '' (X : Set (Fin d → ℤ)))).Nonempty

/-- `N = 1 + max_{w ∈ D} phi(w)` -/
def Ntop (k : ℕ) : ℤ := 1 + (((Dset k).sup fun w => (phi w.1 w.2).toNat : ℕ) : ℤ)

/-- `X_k = {(w, z) : w ∈ D, phi(w) <= z <= N}` with `D = {0, ..., 4k-1}^2` -/
def Xk (k : ℕ) : Finset (Fin 3 → ℤ) :=
  (Dset k).biUnion fun w => (Finset.Icc (phi w.1 w.2) (Ntop k)).image fun z => ![w.1, w.2, z]

end Q21

/-! ### From `Q21Ext` -/

namespace Q21

/-- `z` is an observer of `X`: `z ∉ X` and `conv(X ∪ {z}) ∩ Z^d = X ∪ {z}` -/
def IsObserver {d : ℕ} (X : Finset (Fin d → ℤ)) (z : Fin d → ℤ) : Prop :=
  z ∉ X ∧ ∀ p : Fin d → ℤ,
    emb p ∈ convexHull ℝ (emb '' ((insert z X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) → p ∈ insert z X

/-- `c` is a proper colouring with `m` colours of the hiding graph `G(X)`: the vertices are the
observers of `X`, and distinct `x, y` are adjacent iff `[x, y] ∩ conv(X) ≠ ∅` -/
def IsHidingColoring {d : ℕ} (X : Finset (Fin d → ℤ)) (m : ℕ) (c : (Fin d → ℤ) → Fin m) : Prop :=
  ∀ x y, IsObserver X x → IsObserver X y → x ≠ y →
    (segment ℝ (emb x) (emb y) ∩ convexHull ℝ (emb '' (X : Set (Fin d → ℤ)))).Nonempty → c x ≠ c y

/-- `rc(X)`: the least number of inequalities of a relaxation of `X` -/
noncomputable def rcN {d : ℕ} (X : Finset (Fin d → ℤ)) : ℕ :=
  sInf {n | ∃ (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), IsRelaxation X a b}

/-- `H(X)`: the largest size of a hiding set of `X` -/
noncomputable def HN {d : ℕ} (X : Finset (Fin d → ℤ)) : ℕ :=
  sSup {m | ∃ H : Finset (Fin d → ℤ), IsHidingSet X H ∧ H.card = m}

/-- `chi(G(X))`: the chromatic number of the hiding graph -/
noncomputable def chiN {d : ℕ} (X : Finset (Fin d → ℤ)) : ℕ :=
  sInf {m | ∃ c : (Fin d → ℤ) → Fin m, IsHidingColoring X m c}

/-- The Kaibel-Weltge bound: `|H| ≤ n` for every hiding set `H` and every relaxation with `n` inequalities. -/
theorem hiding_le_relax {d n : ℕ} {X : Finset (Fin d → ℤ)} {a : Fin n → Fin d → ℝ} {b : Fin n → ℝ}
    (hab : IsRelaxation X a b) {H : Finset (Fin d → ℤ)} (hH : IsHidingSet X H) : H.card ≤ n := by
  sorry

/-- `X_k` has a relaxation (with `|D| + 5` inequalities), so `rcN (Xk k)` is attained -/
theorem Xk_has_relaxation (k : ℕ) :
    ∃ (n : ℕ) (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ), IsRelaxation (Xk k) a b := by
  sorry

/-- `X × {0,1} ⊆ Z^(d+1)` (new coordinate last) -/
def prism {d : ℕ} (X : Finset (Fin d → ℤ)) : Finset (Fin (d + 1) → ℤ) :=
  (X ×ˢ ({0, 1} : Finset ℤ)).image fun pt => Fin.snoc (α := fun _ => ℤ) pt.1 pt.2

/-- For every `d ≥ 3` and every `M` there is a finite full-dimensional lattice-convex `X ⊆ Z^d` for which `rc(X)` is attained and exceeds both `H(X)` and `chi(G(X))` by at least `M`. -/
theorem q21_negative_values (d : ℕ) (hd : 3 ≤ d) (M : ℕ) :
    ∃ X : Finset (Fin d → ℤ), LatticeConvex X ∧ FullDim X ∧
      (∃ (a : Fin (rcN X) → Fin d → ℝ) (b : Fin (rcN X) → ℝ), IsRelaxation X a b) ∧
      HN X + M ≤ rcN X ∧ chiN X + M ≤ rcN X := by
  sorry

end Q21

/-! ### From `Q21Thm2` -/

namespace Q21

/-- **Theorem 1 (manuscript v2).** For every `k >= 1`, `X_k ⊆ Z^3` is finite, lattice-convex, and
full-dimensional, with `rc(X_k) >= ⌈16k^2/3⌉` and `H(X_k) <= chi(G(X_k)) <= 5k^2 + 3k + 5`. -/
theorem theorem1_v2 (k : ℕ) (hk : 1 ≤ k) :
    LatticeConvex (Xk k) ∧ FullDim (Xk k) ∧
    (∀ (n : ℕ) (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ), IsRelaxation (Xk k) a b → 16 * k ^ 2 ≤ 3 * n) ∧
    ⌈(16 * (k : ℝ) ^ 2) / 3⌉ ≤ (rcN (Xk k) : ℤ) ∧
    HN (Xk k) ≤ chiN (Xk k) ∧
    chiN (Xk k) ≤ 5 * k ^ 2 + 3 * k + 5 ∧
    (∃ c : (Fin 3 → ℤ) → Fin (5 * k ^ 2 + 3 * k + 5), IsHidingColoring (Xk k) _ c) := by
  sorry

/-- Theorem 1, gap form: `rc(X_k) - chi(G(X_k)) ≥ (k^2 - 9k - 15)/3`. -/
theorem theorem1_gap (k : ℕ) :
    ((k : ℝ) ^ 2 - 9 * (k : ℝ) - 15) / 3 ≤ (rcN (Xk k) : ℝ) - (chiN (Xk k) : ℝ) := by
  sorry

/-- Theorem 1 at `k = 11`: `rc(X_11) ≥ 646` and `chi(G(X_11)) ≤ 643`, a gap of at least 3. -/
theorem theorem1_k11 :
    (((11 : ℝ) ^ 2 - 9 * 11 - 15) / 3 = 7 / 3) ∧
    ⌈(16 * (11 : ℝ) ^ 2) / 3⌉ = 646 ∧
    646 ≤ rcN (Xk 11) ∧
    chiN (Xk 11) ≤ 643 ∧
    (3 : ℤ) ≤ (rcN (Xk 11) : ℤ) - (chiN (Xk 11) : ℤ) := by
  sorry

/-- Theorem 1, ratio form: the lower limit of `rc(X_k) / chi(G(X_k))` is at least `16/15`. -/
theorem theorem1_ratio :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (16 : ℝ) / 15 - ε ≤ (rcN (Xk k) : ℝ) / (chiN (Xk k) : ℝ) := by
  sorry

/-- Iterated `{0, 1}` prism `X × {0, 1}^j ⊆ Z^(d + j)`. -/
def prismPow {d : ℕ} (X : Finset (Fin d → ℤ)) : (j : ℕ) → Finset (Fin (d + j) → ℤ)
  | 0 => X
  | j + 1 => prism (prismPow X j)

/-- Corollary 2, with explicit bounds for the iterated prism `X_k × {0, 1}^j` in dimension `3 + j`. -/
theorem corollary2_bounds (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    let X := prismPow (Xk k) j
    LatticeConvex X ∧ FullDim X ∧
    rcN (Xk k) ≤ rcN X ∧
    16 * k ^ 2 ≤ 3 * rcN X ∧
    HN X ≤ chiN X ∧
    chiN X ≤ 5 * k ^ 2 + 3 * k + 5 + 2 * j ∧
    ((k : ℝ) ^ 2 - 9 * (k : ℝ) - 15) / 3 - 2 * (j : ℝ) ≤ (rcN X : ℝ) - (chiN X : ℝ) := by
  sorry

/-- **Corollary 2 (manuscript v2).** For every `d >= 3`, `rc(X) - chi(G(X))` is not bounded above
over finite full-dimensional lattice-convex subsets `X ⊆ Z^d`. -/
theorem corollary2_unbounded (d : ℕ) (hd : 3 ≤ d) :
    ¬ BddAbove {r : ℤ | ∃ X : Finset (Fin d → ℤ),
      LatticeConvex X ∧ FullDim X ∧ r = (rcN X : ℤ) - (chiN X : ℤ)} := by
  sorry

/-- Negative answer to the question of Averkov, Hojny and Schymura (Question 24 of the journal version, Question 21 of the preprint): for every `d ≥ 3` no additive constant `h` satisfies `rc(X) ≤ H(X) + h` for all finite full-dimensional lattice-convex `X ⊆ Z^d`. -/
theorem question21_negative_v2 (d : ℕ) (hd : 3 ≤ d) :
    ¬ ∃ h : ℕ, ∀ X : Finset (Fin d → ℤ), LatticeConvex X → FullDim X → rcN X ≤ HN X + h := by
  sorry

end Q21
