module

public import Mathlib

@[expose] public section

/-! ### From `Q3.Standalone` -/

namespace Recession

open Filter Topology

noncomputable section

/-- Real vectors indexed by `ι`. -/
abbrev V (ι : Type) := ι → ℝ

/-- Integer vectors indexed by `ι`. -/
abbrev Z (ι : Type) := ι → ℤ

variable {ι κ τ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inclusion of the integer vectors into the real vectors. -/
def emb (z : Z ι) : V ι := fun i => z i

/-- `f` is an affine map whose linear part is rational: every integer vector has an integer multiple of its image under the linear part. The translation part may be any real vector. -/
structure QA (f : V ι → V κ) : Prop where
  shift : ∀ x y (a : ℝ), f (x+a • y) = f x + a • (f y - f 0)
  rat : ∀ u : Z ι, ∃ n : ℤ, 0 < n ∧ ∃ v : Z κ, (n:ℝ) • (f (emb u)-f 0) = emb v

/-- The integer vector `r` is a recession direction of `I` itself (not of its closure). -/
def Moves (I : Set (V ι)) (r : Z ι) : Prop :=
  ∀ z ∈ I, ∀ t : ℝ, 0 ≤ t → z + t • emb r ∈ I

/-- `I` is bounded, coordinate by coordinate. -/
def BoxBound (I : Set (V ι)) : Prop :=
  ∃ C : ℝ, ∀ z ∈ I, ∀ i, |z i| ≤ C

/-- Rational unboundedness: every image of `I` under an affine map with rational linear part is bounded or has a nonzero integer recession direction. -/
def RationallyUnbounded (I : Set (V ι)) : Prop :=
  ∀ (κ : Type) [Fintype κ] (f : V ι → V κ), QA f →
    BoxBound (f '' I) ∨ ∃ r : Z κ, r ≠ 0 ∧ Moves (f '' I) r

/-- A family of subsets of `E` indexed by real vectors. -/
abbrev Family (ι E : Type) := V ι → Set E

/-- The real index set: the indices whose fibre is nonempty. -/
def base (A : Family ι E) : Set (V ι) := {z | (A z).Nonempty}

/-- The union of the fibres over the integer indices. -/
def represented (A : Family ι E) : Set E := {x | ∃ z : Z ι, x ∈ A (emb z)}

/-- `U` is invariant under adding natural multiples of some fixed nonzero vector. -/
def Periodic (U : Set E) : Prop :=
  ∃ v : E, v ≠ 0 ∧ ∀ x ∈ U, ∀ n : ℕ, x + (n:ℝ) • v ∈ U

end

end Recession

namespace Recession

open Filter Topology

noncomputable section

variable {ι κ τ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fibre of `K` over `z`: the points `x` with `((x, z), y) ∈ K` for some `y`. -/
def fibers {p d : ℕ} (K : Set ((E × V (Fin d)) × V (Fin p))) : Family (Fin d) E :=
  fun z => {x | ∃ y, ((x,z),y) ∈ K}

/-- Definitions 1.1 and 5.2 of Lubin, Vielma and Zadik with the two blocks
    of auxiliary variables interchanged. -/
def RationalMICP (S : Set E) : Prop :=
  ∃ d p : ℕ, ∃ K : Set ((E × V (Fin d)) × V (Fin p)),
    IsClosed K ∧ Convex ℝ K ∧ RationallyUnbounded (base (fibers K)) ∧
      S = represented (fibers K)

/-- `S` is the union of finitely many compact convex sets and finitely many closed periodic sets. -/
def Decomposition (S : Set E) : Prop :=
  ∃ C P : Set (Set E), C.Finite ∧ P.Finite ∧
    (∀ U ∈ C, IsCompact U ∧ Convex ℝ U) ∧
    (∀ U ∈ P, IsClosed U ∧ Periodic U) ∧ S = (⋃₀ C) ∪ (⋃₀ P)

end

end Recession

namespace Examples

open Recession

noncomputable section

variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integers, as a subset of `ℝ`. -/
def lattice : Set ℝ := Set.range (Int.cast : ℤ → ℝ)

end

end Examples

namespace Examples

open Recession

noncomputable section

variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space `ℝ⁴` with the maximum norm, with coordinates `(x, y, w, t)`. -/
abbrev Space := ℝ × ℝ × ℝ × ℝ

/-- The conditions `1 ≤ x`, `x^2 ≤ y`, `y^2 ≤ w`. -/
def ep (x y w : ℝ) : Prop := 1 ≤ x ∧ x^2 ≤ y ∧ y^2 ≤ w

/-- The constraints defining `S_λ`: `ep x y w`, `0 ≤ t ≤ λ w`, and `x t = λ w` whenever `y = x^2`. -/
def rule (l : ℝ) (p : Space) : Prop :=
  ep p.1 p.2.1 p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ l*p.2.2.1 ∧
    (p.2.1=p.1^2 → p.1*p.2.2.2=l*p.2.2.1)

/-- The set `S_λ` of Proposition 3.1: the points `(x, y, w, t)` with integer `x`, `y`, `w` that satisfy `rule λ`. -/
def S (l : ℝ) : Set Space := {p | p.1 ∈ lattice ∧ p.2.1 ∈ lattice ∧
    p.2.2.1 ∈ lattice ∧ rule l p}

end

end Examples

/-! ### From `Q3.PaperCheck` -/

namespace Paper

open Filter Topology

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d p : ℕ}

/-- The space `ℝ^d`. -/
abbrev R (d : ℕ) := Fin d → ℝ

/-- Rational unboundedness of the real index set `I`: every image of `I` under a rational matrix is bounded or has a nonzero integer recession direction. Translations change neither property, so linear maps suffice. -/
def indexTest (I : Set (R d)) : Prop :=
  ∀ (κ : Type) [Fintype κ] (q : κ → Fin d → ℚ),
    let J := (fun z : R d => fun j => ∑ i, (q j i:ℝ)*z i) '' I
    Bornology.IsBounded J ∨ ∃ u : κ → ℤ, u ≠ 0 ∧
      ∀ z ∈ J, ∀ t : ℝ, 0 ≤ t → (fun j => z j + t*(u j:ℝ)) ∈ J

/-- Definition 1.1: `S` is represented by a closed convex set `M` with `p` continuous and `d` integer variables, coordinates `(x, y, z)`, and the real index set of `M` is rationally unbounded. -/
def representable (S : Set E) : Prop :=
  ∃ p d : ℕ, ∃ M : Set (E × R p × R d), IsClosed M ∧ Convex ℝ M ∧
    indexTest {z | ∃ x y, (x,y,z) ∈ M} ∧
    ∀ x, x ∈ S ↔ ∃ y : R p, ∃ z : Fin d → ℤ, (x,y,fun i => (z i:ℝ)) ∈ M

/-- The conclusion `𝒟(S)`: `S` is the union of finitely many compact convex sets and finitely many closed sets, each invariant under adding natural multiples of a nonzero vector. -/
def conclusion (S : Set E) : Prop :=
  ∃ C P : Set (Set E), C.Finite ∧ P.Finite ∧
    (∀ U ∈ C, IsCompact U ∧ Convex ℝ U) ∧
    (∀ U ∈ P, IsClosed U ∧ ∃ v : E, v ≠ 0 ∧
      ∀ x ∈ U, ∀ n : ℕ, x+(n:ℝ) • v ∈ U) ∧ S=(⋃₀ C) ∪ (⋃₀ P)

end

end Paper

/-! ### From `Q3.Paper1BClaims` -/

namespace Paper1B

open Filter Topology Recession

noncomputable section

section DSdef

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local segment-length envelope `D_S(R)` of (1.2): the supremum of the lengths of the segments contained in `S` and in the closed ball of radius `R` about the origin. -/
def DS (S : Set E) (R : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : E, segment ℝ x y ⊆ S ∩ Metric.closedBall 0 R ∧ r = ‖x - y‖}

end DSdef

/-- Theorem 1.3 (1): every finite-dimensional real normed space. -/
def Cond1 (g : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Set F), IsClosed S → Paper.representable S →
      (∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ g R) → Paper.conclusion S

/-- Theorem 1.3 (2) in `ℝ⁴` with the maximum norm, restricted to sets whose
    convex subsets are all bounded. -/
def Cond2max (g : ℝ → ℝ) : Prop :=
  ∀ S : Set (ℝ × ℝ × ℝ × ℝ), IsClosed S → Paper.representable S →
    (∀ U : Set (ℝ × ℝ × ℝ × ℝ), Convex ℝ U → U ⊆ S → Bornology.IsBounded U) →
      (∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ g R) → Paper.conclusion S

/-- Theorem 1.3 (2) in `ℝ⁴` with the Euclidean norm, same restriction. -/
def Cond2euc (g : ℝ → ℝ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 4)), IsClosed S → Paper.representable S →
    (∀ U : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ U → U ⊆ S → Bornology.IsBounded U) →
      (∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → DS S R ≤ g R) → Paper.conclusion S

/-- Theorem 1.3 (3), radii form. -/
def Cond3 (g : ℝ → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n => g (r n) / r n) atTop (𝓝 0)

/-- Theorem 1.3 (3), liminf form (in `EReal`). -/
def Cond3liminf (g : ℝ → ℝ) : Prop :=
  liminf (fun R => ((g R / R : ℝ) : EReal)) atTop = 0

/-- The radii version and the `EReal` liminf version of condition (3). -/
theorem condition_three_iff (g : ℝ → ℝ) (pos : ∀ r : ℝ, 0 < r → 0 ≤ g r) :
    Cond3liminf g ↔ Cond3 g := by
  sorry

/-- Theorem 1.3. The three conditions are equivalent, with condition (2) stated for both the maximum and the Euclidean norm on `ℝ⁴`, and condition (3) stated both with radii and as a limit inferior. -/
theorem theorem_1_3 (g : ℝ → ℝ) (pos : ∀ r : ℝ, 0 < r → 0 ≤ g r) :
    (Cond1 g ↔ Cond3 g) ∧ (Cond2max g ↔ Cond3 g) ∧ (Cond2euc g ↔ Cond3 g) ∧
      (Cond3liminf g ↔ Cond3 g) := by
  sorry

/-- Corollary 1.4, first sentence: a closed rational MICP-representable set with `liminf D_S(R)/R = 0` satisfies `𝒟(S)`. -/
theorem corollary_1_4 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Set F) (hc : IsClosed S) (hr : Paper.representable S)
    (h : liminf (fun R => ((DS S R / R : ℝ) : EReal)) atTop = 0) : Paper.conclusion S := by
  sorry

/-- **Proposition 3.1 (iii)** in the maximum norm, all three clauses. -/
theorem proposition_3_1_iii {l : ℝ} (hl : 0 < l) :
    (∀ U : Set Examples.Space, Convex ℝ U → U ⊆ Examples.S l → Bornology.IsBounded U) ∧
    (∀ p q : Examples.Space, segment ℝ p q ⊆ Examples.S l → ‖p - q‖ ≤ l * ‖p‖) ∧
    (∀ R : ℝ, 0 < R → DS (Examples.S l) R ≤ l * R) := by
  sorry

section Scales

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lemma 2.1: if `D_S(R) ≤ g(R)` for `R ≥ R_*` and `g(R) < R/2`, a segment in `S` with one endpoint in the ball of radius `R/2` has length at most `g(R)`. -/
theorem lemma_2_1 {S : Set E} {g : ℝ → ℝ} {Rs : ℝ}
    (hD : ∀ R : ℝ, Rs ≤ R → DS S R ≤ g R) {R : ℝ} (hR : Rs ≤ R) (hg : g R < R / 2)
    {x y : E} (hseg : segment ℝ x y ⊆ S) (hx : ‖x‖ ≤ R / 2) : ‖x - y‖ ≤ g R := by
  sorry

/-- The scale (2.1) and inequality (2.2) for `k = ⌊R/(2M)⌋`, under `R/2 ≥ M(M+1)` and `g(R) ≤ R/(4M²)`. -/
theorem tex_scale {S : Set E} {g : ℝ → ℝ} {Rs : ℝ}
    (hD : ∀ R : ℝ, Rs ≤ R → DS S R ≤ g R) {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : Rs ≤ R)
    (hbig : (M:ℝ) * (M + 1) ≤ R / 2) (hg : g R ≤ R / (4 * (M:ℝ)^2)) :
    (M:ℝ) + 1 ≤ ⌊R / (2 * M)⌋₊ ∧
    (M:ℝ) * ⌊R / (2 * M)⌋₊ ≤ R / 2 ∧ R / 2 < (M:ℝ) * (⌊R / (2 * M)⌋₊ + 1) ∧
    (M:ℝ) * (⌊R / (2 * M)⌋₊ + 1) < 2 * M * ⌊R / (2 * M)⌋₊ ∧
    g R < R / 2 ∧
    ∀ x y : E, segment ℝ x y ⊆ S → ‖x‖ ≤ (M:ℝ) * ⌊R / (2 * M)⌋₊ →
      M * ‖x - y‖ ≤ M * g R ∧ M * g R ≤ R / (4 * M) ∧
      R / (4 * M) < ((⌊R / (2 * M)⌋₊:ℝ) + 1) / 2 ∧
      ((⌊R / (2 * M)⌋₊:ℝ) + 1) / 2 < ⌊R / (2 * M)⌋₊ := by
  sorry

/-- The direction (3) ⇒ (1) of Theorem 1.3 for one set: a closed rational MICP-representable set with `D_S(R) ≤ g(R)` for large `R` and `g(r_n)/r_n → 0` along some radii `r_n → ∞` has the decomposition. -/
theorem tex_decomposition [ProperSpace E] {S : Set E} {g : ℝ → ℝ} (cs : IsClosed S)
    (rep : RationalMICP S) {Rs : ℝ} (hD : ∀ R : ℝ, Rs ≤ R → DS S R ≤ g R)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hgr : Tendsto (fun n => g (r n) / r n) atTop (𝓝 0)) : Decomposition S := by
  sorry

end Scales

end

end Paper1B
