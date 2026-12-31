module

public import Mathlib

@[expose] public section

/-! ### From `FiniteCriteriaV2` -/

set_option autoImplicit false

namespace Stair

/-- The staircase set `X(h)` of Section 6, as a predicate on `(x, y)`: the point lies in the unit square and either `x^2 ≤ y` or, for some `i`, `x ≤ t_i` and `h * t_i^2 ≤ y`. -/
def Inside (t : ℕ → ℝ) (h x y : ℝ) :=
  (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) ∧ (x ^ 2 ≤ y ∨ ∃ i, x ≤ t i ∧ h * (t i) ^ 2 ≤ y)

/-- With tips `v_i = (t_i, h * t_i^2)`: every combination `a * v_i + (1 - a) * v_j` with `1 - L ≤ a ≤ L` lies in the staircase set. -/
def Band (t : ℕ → ℝ) (h L : ℝ) (i j : ℕ) :=
  ∀ a : ℝ, 1 - L ≤ a → a ≤ L →
    Inside t h (a * t i + (1 - a) * t j) (a * (h * (t i) ^ 2) + (1 - a) * (h * (t j) ^ 2))

/-- The hypotheses on the scale: `t_0 = 1`, `t_i > 0`, and `2 * t_{i+1} ≤ t_i`. -/
structure Scale (t : ℕ → ℝ) : Prop where
  start : t 0 = 1
  pos : ∀ i, 0 < t i
  half : ∀ i, 2 * t (i + 1) ≤ t i

variable {t : ℕ → ℝ} {h L : ℝ}

/-- `TipPaint(t, h, L, k)`: the tips can be coloured with `k` colours so that any two tips `v_i`, `v_j` of the same colour satisfy `Band t h L i j`. -/
def Paint (t : ℕ → ℝ) (h L : ℝ) (k : ℕ) :=
  ∃ f : ℕ → Fin k, ∀ i j, i < j → f i = f j → Band t h L i j

/-- `WholePaint(t, h, L, c)`: the whole staircase set can be coloured with `c` colours so that for two points of the same colour every combination with weight in `[1 - L, L]` stays in the set. -/
def WholePaint (t : ℕ → ℝ) (h L : ℝ) (c : ℕ) : Prop :=
  ∃ f : ℝ × ℝ → Fin c, ∀ p q : ℝ × ℝ,
    Inside t h p.1 p.2 → Inside t h q.1 q.2 → f p = f q →
    ∀ a : ℝ, 1 - L ≤ a → a ≤ L →
      Inside t h (a * p.1 + (1 - a) * q.1) (a * p.2 + (1 - a) * q.2)

end Stair

/-! ### From `Q1.SharpLoss` -/

namespace PellLoss

/-- The negative Pell pairs `(r_n, q_n)`: `(1, 1)` and then `(r, q) ↦ (3 r + 2 q, 4 r + 3 q)`, so that `q_n^2 + 1 = 2 r_n^2`. -/
def seq : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => let t := seq n
           (2*t.2+3*t.1, 3*t.2+4*t.1)

end PellLoss

/-! ### From `Q1.ConvexRanks` -/

namespace Lift

/-- Real vectors with `b` coordinates, the ambient space of the integer variables. -/
abbrev Code (b : ℕ) := Fin b → ℝ

/-- Integer vectors with `b` coordinates, the values of the integer variables. -/
abbrev Witness (b : ℕ) := Fin b → ℤ

variable {b : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {I : Type}

/-- The inclusion of the integer vectors into the real vectors. -/
def embed (z : Witness b) : Code b := fun j => (z j : ℝ)

end Lift

namespace Lift

open PellLoss

/-- The integers `A_i = 5 q_i + 4`. -/
def cost (i : ℕ) : ℤ := 5*(seq i).2+4

end Lift

/-! ### From `Q1.PellMidpoint` -/

namespace PellMid

open Lift PellLoss

noncomputable section

/-- The real plane. -/
abbrev Plane := ℝ × ℝ

/-- Every second exception on the degree frontier, normalized at its first term. -/
def t (i : ℕ) : ℝ := 9 / (cost (2*i) : ℝ)

/-- The step heights `h_i = (5/8) * t_i^2` of Theorem 3.1. -/
def height (i : ℕ) := (5/8:ℝ) * (t i)^2

/-- The parabolic region `P = {(x, y) : x^2 ≤ y}`. -/
def cap : Set Plane := {p | p.1^2 ≤ p.2}

/-- The unit square `B = [0, 1] × [0, 1]`. -/
def unitBox : Set Plane := Set.Icc (0,0) (1,1)

/-- The quadrant `E_i = {(x, y) : x ≤ t_i, h_i ≤ y}`. -/
def tooth (i : ℕ) : Set Plane := {p | p.1 ≤ t i ∧ height i ≤ p.2}

/-- The union of the quadrants `E_i`. -/
def stair : Set Plane := {p | ∃ i, p ∈ tooth i}

/-- The set `S = B ∩ (P ∪ ⋃ E_i)` of Theorem 3.1. -/
def S : Set Plane := unitBox ∩ (cap ∪ stair)

/-- Every forbidden-midpoint family of `T`, that is, every subset whose distinct points have all their midpoints outside `T`, is finite with at most `w` elements. -/
def MidpointBound (T : Set Plane) (w : ℕ) : Prop :=
  ∀ R : Set Plane, R ⊆ T →
    (∀ p ∈ R, ∀ q ∈ R, p ≠ q → midpoint ℝ p q ∉ T) →
      R.Finite ∧ Nat.card R ≤ w

/-- Set of cardinalities of finite forbidden-midpoint families. -/
def _root_.Paper1A.ForbiddenSizes (X : Set Plane) : Set ℕ :=
  {w | ∃ R : Set Plane, R ⊆ X ∧ (∀ p ∈ R, ∀ q ∈ R, p ≠ q → midpoint ℝ p q ∉ X) ∧
    R.Finite ∧ Nat.card R = w}

/-- The projection in the continuous variables may use any real module. -/
def Realizes {d : ℕ} {F : Type*} (K : Set ((Plane × Code d) × F)) (T : Set Plane) : Prop :=
  ∀ x, x ∈ T ↔ ∃ z : Witness d, ∃ y : F, ((x,embed z),y) ∈ K

/-- LVZ Definition 1.1, rearranging the integer and continuous coordinates. -/
def MICP (T : Set Plane) : Prop :=
  ∃ p d : ℕ, ∃ K : Set ((Plane × Code d) × (Fin p → ℝ)),
    IsClosed K ∧ Convex ℝ K ∧ Realizes K T

/-- Theorem 3.1, negative answer to Question 1 of Lubin, Vielma and Zadik: a compact planar set, star-shaped about `(0, 1)`, whose forbidden-midpoint families have at most two points and which has no mixed-integer convex representation. -/
theorem question_one_negative : ∃ T : Set (ℝ × ℝ),
    IsCompact T ∧ StarConvex ℝ (0,1) T ∧ MidpointBound T 2 ∧ ¬ MICP T := by
  sorry

end

end PellMid

/-! ### From `Q1.PellBands` -/

namespace PellWide

open Lift PellMid

noncomputable section

/-- The integers `m_d = 32 (d + 1)` of Theorem 4.1. -/
def denom (d : ℕ) := 32 * (d+1)

/-- The integers `J_d = m_d^(d+1) + 1` of Theorem 4.1. -/
def size (d : ℕ) := (denom d)^(d+1) + 1

/-- Some `J_d` exceeds `i`; this makes `stage` well defined. -/
lemma size_exists (i : ℕ) : ∃ d, i < size d := by
  sorry

/-- The least `d` with `i < J_d`. -/
def stage (i : ℕ) := Nat.find (size_exists i)

/-- The losses `ℓ_i = 4 / m_d`, where `d` is the stage of `i`. -/
def loss (i : ℕ) : ℝ := 4 / (denom (stage i) : ℝ)

/-- The step heights `h_i = (1 - ℓ_i) * t_i^2` of Theorem 4.1. -/
def h (i : ℕ) : ℝ := (1-loss i) * (t i)^2

/-- The quadrant `E_i = {(x, y) : x ≤ t_i, h_i ≤ y}` for the heights of Theorem 4.1. -/
def spike (i : ℕ) : Set Plane := {p | p.1 ≤ t i ∧ h i ≤ p.2}

/-- The set `T = B ∩ (P ∪ ⋃ E_i)` of Theorem 4.1. -/
def T : Set Plane := unitBox ∩ (cap ∪ {p | ∃ i, p ∈ spike i})

/-- For one coloring, all weights in an entire closed subinterval are safe. -/
def SafeBand (X : Set Plane) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ c : X → Fin n, ∀ p q : X, c p = c q →
    ∀ a b : ℝ, δ ≤ a → δ ≤ b → a+b=1 → a • p.val + b • q.val ∈ X

/-- One compact planar star-shaped counterexample passes all fixed interior bands.
    The number of colors is allowed to depend on the band. -/
theorem all_bands_negative : ∃ X : Set (ℝ × ℝ),
    IsCompact X ∧ StarConvex ℝ (0,1) X ∧ MidpointBound X 2 ∧
      (∀ δ : ℝ, 0 < δ → ∃ n, SafeBand X δ n) ∧ ¬ MICP X := by
  sorry

end

end PellWide

/-! ### From `Q1.TwoColor` -/

namespace PellTail

open Lift PellMid PellWide

noncomputable section

/-- Throw away the first N steps but keep the full cap. -/
def cut (N : ℕ) : Set Plane := T ∩ (cap ∪ {p | p.1 ≤ t N})

/-- Theorem 5.1: for each fixed `δ > 0`, a compact star-shaped subset of `T` with a two-colouring safe for all weights in `[δ, 1 - δ]` and with no mixed-integer convex representation. -/
theorem two_color_counterexample {δ : ℝ} (pos : 0 < δ) :
    ∃ X : Set Plane, X ⊆ T ∧ IsCompact X ∧ StarConvex ℝ (0,1) X ∧
      SafeBand X δ 2 ∧ ¬ MICP X := by
  sorry

end

end PellTail

/-! ### From `Q1.Paper1AQ1Bridge` -/

set_option autoImplicit false

namespace P1AQ1

open Lift PellMid

noncomputable section

/-- Theorem 3.1(ii)-(iii): forbidden-midpoint bound 2 holds and 1 fails. -/
theorem S_bound_exactly_two : MidpointBound S 2 ∧ ¬ MidpointBound S 1 := by
  sorry

end

end P1AQ1

/-! ### From `Q1.Paper1AClaims` -/

universe u

namespace Paper1A

open Lift PellMid PellWide

noncomputable section

/-- Sharpness of Theorem 4.1: the maximum forbidden-midpoint family size is exactly 2. -/
theorem max_forbidden_family_eq_two : IsGreatest (ForbiddenSizes T) 2 := by
  sorry

/-- A fixed coloring `c` is safe on `[delta, 1 - delta]`. `SafeBand X delta n <-> exists c, SafeFor X c delta`. -/
def SafeFor (X : Set Plane) {n : ℕ} (c : X → Fin n) (δ : ℝ) : Prop :=
  ∀ p q : X, c p = c q → ∀ a b : ℝ, δ ≤ a → δ ≤ b → a+b=1 → a • p.val + b • q.val ∈ X

/-- Proposition 4.2: no single finite coloring is safe for all `delta in (0, 1/2]`. -/
theorem reversed_quantifier_false :
    ¬ ∃ n : ℕ, ∃ c : T → Fin n, ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → SafeFor T c δ := by
  sorry

/-- Wide Theorem 5.1 with the exact cutoff `N` defining `X_delta = T cap (P cup {x <= t_N})`. -/
theorem theorem_5_1_wide {δ : ℝ} (pos : 0 < δ) (N : ℕ) (s : ∀ i ≥ N, loss i ≤ δ^2/2) :
    PellTail.cut N ⊆ T ∧ IsCompact (PellTail.cut N) ∧ StarConvex ℝ (0,1) (PellTail.cut N) ∧
      SafeBand (PellTail.cut N) δ 2 ∧
      ∀ (d : ℕ) (F : Type u) [AddCommGroup F] [Module ℝ F] (K : Set ((Plane × Code d) × F)),
        Convex ℝ K → ¬ Realizes K (PellTail.cut N) := by
  sorry

end

end Paper1A

/-! ### From `Paper1AStair` -/

set_option autoImplicit false

open Filter Topology

namespace Stair

/-- `F_L(q) = (L + (1-L) q)^2 / (L + (1-L) q^2)` (.tex 378–380). -/
noncomputable def F (L q : ℝ) : ℝ := (L + (1 - L) * q) ^ 2 / (L + (1 - L) * q ^ 2)

section Generic

variable {t : ℕ → ℝ} {h L : ℝ}

/-- Full statement of Theorem 6.2(i) in `F_L` form. -/
theorem theorem_6_2_i (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L) (hu : L < 1) :
    (∀ i j : ℕ, i < j →
      (Band t h L i j ↔ F L (t j / t i) ≤ h) ∧
      (Band t h L i j ↔
        Inside t h (L * t i + (1 - L) * t j) (L * (h * (t i) ^ 2) + (1 - L) * (h * (t j) ^ 2)))) ∧
    (∀ k : ℕ, 0 < k → (Paint t h L k ↔ ∀ n, F L (t (n + k) / t n) ≤ h)) ∧
    ((∀ i j, t (i + j) ≤ t i * t j) → ∀ k : ℕ, 0 < k → (Paint t h L k ↔ F L (t k) ≤ h)) ∧
    ((∃ k, 0 < k ∧ Paint t h L k) ↔ L < h) := by
  sorry

/-- Minimum number of colors for a tip coloring (0 if none exists). -/
noncomputable def chiTip (t : ℕ → ℝ) (h L : ℝ) : ℕ := sInf {k | Paint t h L k}

/-- Minimum number of colors for a whole-set coloring (0 if none exists). -/
noncomputable def chiWhole (t : ℕ → ℝ) (h L : ℝ) : ℕ := sInf {c | WholePaint t h L c}

/-- Theorem 6.2(iii): for `L < h < 1` the least number of colours for the whole staircase set is exactly one more than the least number for its tips. -/
theorem chi_whole_eq (s : Scale t) (hp : 0 < h) (hlt : h < 1) (hl : 1 / 2 ≤ L) (hu : L < 1)
    (hLh : L < h) : chiWhole t h L = chiTip t h L + 1 := by
  sorry

end Generic

end Stair

/-! ### From `SlowColors.SlowColors` -/

set_option autoImplicit false

open Set

namespace SlowColors

noncomputable section

export PellLoss (seq)

export Lift (cost)

export PellMid (Plane t cap unitBox)

/-- The new losses: `2^{-(i+3)}`. -/
def loss (i : ℕ) : ℝ := (1/2:ℝ)^(i+3)

/-- The step heights `h_i = (1 - ℓ_i) * t_i^2` for the losses `ℓ_i = 2^(-(i+3))`. -/
def h (i : ℕ) : ℝ := (1-loss i) * (t i)^2

/-- The quadrant `{(x, y) : x ≤ t_i, h_i ≤ y}` for these heights. -/
def spike (i : ℕ) : Set Plane := {p | p.1 ≤ t i ∧ h i ≤ p.2}

/-- The set `T_slow` of Section 7. -/
def T : Set Plane := unitBox ∩ (cap ∪ {p | ∃ i, p ∈ spike i})

/-- One coloring with `n` colors makes all weights in `[δ, 1-δ]` safe. -/
def SafeBand (X : Set Plane) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ c : X → Fin n, ∀ p q : X, c p = c q →
    ∀ a b : ℝ, δ ≤ a → δ ≤ b → a+b=1 → a • p.val + b • q.val ∈ X

/-- The residue test `R(X, d)`: for every `m ≥ 2` there is a colouring with `m^d` colours such that for two points `p`, `q` of the same colour all `(1 - k/m) p + (k/m) q` with `0 ≤ k ≤ m` lie in `X`. -/
def ResidueTest (X : Set Plane) (d : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ c : X → Fin (m^d), ∀ p q : X, c p = c q →
    ∀ k : ℕ, k ≤ m → (1-(k:ℝ)/m) • p.val + ((k:ℝ)/m) • q.val ∈ X

/-- `X` is the set represented by `K` with `d` integer variables and continuous variables in `F`; `K` is not assumed closed. -/
def Realizes {d : ℕ} {F : Type*} (K : Set ((Plane × (Fin d → ℝ)) × F)) (X : Set Plane) :
    Prop := ∀ x, x ∈ X ↔ ∃ z : Fin d → ℤ, ∃ y : F, ((x, fun k => (z k : ℝ)), y) ∈ K

end

end SlowColors

/-! ### From `SlowColors.MICPLemmaL` -/

set_option autoImplicit false

open Set Filter Topology

namespace LemmaL

/-- **Lemma L**, in the finite-weight form of the manuscript: an index `i`, finitely supported
    probability weights `μ` on `{k > i}` and `s ∈ (0, η i]` with
    `z i + s (∑ μ_k z_k - z i) ∈ ℤ^d`. -/
theorem lemmaL_weights (d : ℕ) (z : ℕ → Fin d → ℤ) (η : ℕ → ℝ) (hη : ∀ i, 0 < η i) :
    ∃ i : ℕ, ∃ S : Finset ℕ, ∃ μ : ℕ → ℝ, (∀ k ∈ S, i < k) ∧ (∀ k ∈ S, 0 ≤ μ k) ∧
      ∑ k ∈ S, μ k = 1 ∧ ∃ s : ℝ, 0 < s ∧ s ≤ η i ∧ ∃ w : Fin d → ℤ, ∀ r : Fin d,
        (w r : ℝ) = (z i r : ℝ) + s * ((∑ k ∈ S, μ k * (z k r : ℝ)) - (z i r : ℝ)) := by
  sorry

end LemmaL

/-! ### From `SlowColors.SlowAllD` -/

set_option autoImplicit false

open Set

namespace SlowColors

/-- `T_slow` is represented by a convex set in the plane and `d` integer variables, without continuous auxiliary variables and without a closedness assumption. The convexity condition is written out in coordinates. -/
def MICPRepresentable (d : ℕ) : Prop :=
  ∃ C : Set ((ℝ × ℝ) × (Fin d → ℝ)),
    (∀ u v, u ∈ C → v ∈ C → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ((a * u.1.1 + (1 - a) * v.1.1, a * u.1.2 + (1 - a) * v.1.2),
        fun r => a * u.2 r + (1 - a) * v.2 r) ∈ C) ∧
    (∀ x y : ℝ, (x, y) ∈ T ↔ ∃ z : Fin d → ℤ, ((x, y), fun r => (z r : ℝ)) ∈ C)

/-- Theorem 7.1 with its all-`d` corollary: one compact star-shaped planar set passes the residue test `R(X, d)` for every `d ≥ 1`, yet no convex set represents it with any number `d` of integer variables. -/
theorem residue_test_insufficient_all_d : ∃ X : Set Plane,
    IsCompact X ∧ StarConvex ℝ (0,1) X ∧ (∀ d, 1 ≤ d → ResidueTest X d) ∧
    (∀ (d : ℕ) (F : Type) [AddCommGroup F] [Module ℝ F] (K : Set ((Plane × (Fin d → ℝ)) × F)),
      Convex ℝ K → ¬ Realizes K X) ∧
    (∀ d : ℕ, ¬ MICPRepresentable d) := by
  sorry

end SlowColors

/-! ### From `SlowColors.Paper1ASlow` -/

set_option autoImplicit false

namespace P1ASlow

open SlowColors

noncomputable section

/-- Theorem 7.1(ii): for `m >= 5`, there is a safe coloring with `floor(log_2 m) + 2 < m` colors. -/
theorem theorem_7_1_ii_log (m : ℕ) (hm : 5 ≤ m) :
    SafeBand T (1 / (m:ℝ)) (Nat.log 2 m + 2) ∧ Nat.log 2 m + 2 < m := by
  sorry

end

end P1ASlow
