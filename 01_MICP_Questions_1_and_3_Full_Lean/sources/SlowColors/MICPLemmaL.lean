module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Tactic.Module

@[expose] public section


/-!
# Lemma L of Paper 1A (§7), without the flatness theorem

For every `d`, every sequence `z : ℕ → ℤ^d` and all radii `η i > 0` there are an index `i`,
a point `p` of the convex hull of `{z k : k > i}` and `s ∈ (0, η i]` with
`z i + s • (p - z i) ∈ ℤ^d`.

Proof (strong induction on `d`), avoiding Khinchine's flatness theorem.

* Case A (`Flat`): infinitely many `z k` lie in `a + W` for a proper real subspace `W`
  and an integer point `a`.  The integer points of `W` form a free `ℤ`-module of rank `< d`
  (`rank_lt`); we pass to coordinates in a `ℤ`-basis and apply the induction hypothesis.
* Case B: otherwise.  Let `C` be the convex hull of `{z k : k ≥ 1}`, `U` its interior
  (nonempty, since the affine span is everything), `N ≥ 1/η 0` and assume
  `U ∩ (z 0 + N ℤ^d) = ∅`.  The set `Shift U N = {x | U + x ⊆ U + N ℤ^d}` is a closed
  additive monoid containing `N ℤ^d`, hence a group (`shift_neg`, a pigeonhole argument
  on the torus).  Let `W` be the largest subspace inside it and `P` a projection with kernel
  `W`.  The image `P(ℤ^d)` is uniformly discrete (`separation`).  If `‖P (z k)‖` is bounded
  along a subsequence, then infinitely many `z k` share a translate of `W` (Case A again).
  Otherwise the directions of `P (z k)` accumulate at a unit vector `r ∉ W` with
  `t • r ∈ Shift U N` for `t ≥ 0`, hence for all `t`, so `r ∈ W`: contradiction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Filter Topology

namespace LemmaL

/-- Real image of an integer vector. -/
def cast {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ := fun r => (z r : ℝ)

@[simp] lemma cast_apply {d : ℕ} (z : Fin d → ℤ) (r : Fin d) : cast z r = (z r : ℝ) := rfl

lemma cast_add {d : ℕ} (x y : Fin d → ℤ) : cast (x + y) = cast x + cast y := by
  funext r; simp [cast]

lemma cast_sub {d : ℕ} (x y : Fin d → ℤ) : cast (x - y) = cast x - cast y := by
  funext r; simp [cast]

lemma cast_neg {d : ℕ} (x : Fin d → ℤ) : cast (-x) = -cast x := by
  funext r; simp [cast]

lemma cast_zero {d : ℕ} : cast (0 : Fin d → ℤ) = 0 := by
  funext r; simp [cast]

lemma cast_zsmul {d : ℕ} (m : ℤ) (x : Fin d → ℤ) : cast (m • x) = (m : ℝ) • cast x := by
  funext r; simp [cast]

/-- Conclusion of Lemma L (convex-hull form). -/
def Concl {d : ℕ} (z : ℕ → Fin d → ℤ) (η : ℕ → ℝ) : Prop :=
  ∃ i : ℕ, ∃ p ∈ convexHull ℝ ((fun k => cast (z k)) '' Ioi i), ∃ s : ℝ, 0 < s ∧ s ≤ η i ∧
    ∃ w : Fin d → ℤ, cast w = cast (z i) + s • (p - cast (z i))

/-- Infinitely many terms lie in one translate (by an integer point) of a proper subspace. -/
def Flat {d : ℕ} (z : ℕ → Fin d → ℤ) : Prop :=
  ∃ W : Submodule ℝ (Fin d → ℝ), W ≠ ⊤ ∧ ∃ a : Fin d → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ j, cast (z (φ j)) - cast a ∈ W

/-! ### Case A: reduction to fewer integer variables -/

/-- Integer points of a real subspace, as a `ℤ`-submodule of `ℤ^d`. -/
def intPoints {d : ℕ} (W : Submodule ℝ (Fin d → ℝ)) : Submodule ℤ (Fin d → ℤ) where
  carrier := {x | cast x ∈ W}
  add_mem' := fun {x y} hx hy => by
    show cast (x + y) ∈ W
    rw [cast_add]; exact W.add_mem hx hy
  zero_mem' := by
    show cast (0 : Fin d → ℤ) ∈ W
    rw [cast_zero]; exact W.zero_mem
  smul_mem' := fun m x hx => by
    show cast (m • x) ∈ W
    rw [cast_zsmul]; exact W.smul_mem _ hx

/-- `d` integer vectors that are `ℤ`-independent span `ℝ^d`. -/
lemma span_top_of_int_basis {d : ℕ} (v : Fin d → (Fin d → ℤ)) (hv : LinearIndependent ℤ v) :
    Submodule.span ℝ (Set.range (fun i => cast (v i))) = ⊤ := by
  classical
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => v i j
  have hA : A.det ≠ 0 := by
    intro h0
    obtain ⟨g, hg0, hg⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hg0
    have hsum : ∑ i, g i • v i = 0 := by
      funext j
      have := congrFun hg j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, A] using this
    funext i
    exact (Fintype.linearIndependent_iff.mp hv) g hsum i
  let B : Matrix (Fin d) (Fin d) ℝ := (Int.castRingHom ℝ).mapMatrix A
  have hB : B.det ≠ 0 := by
    show ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    simpa using hA
  have hli : LinearIndependent ℝ (fun i => cast (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    apply hB
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨g, fun h => hi (by simp [h]), ?_⟩
    funext j
    have := congrFun hg j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, B, A, cast] using this
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]

/-- The integer points of a proper subspace have rank `< d`. -/
lemma rank_lt {d : ℕ} (W : Submodule ℝ (Fin d → ℝ)) (hW : W ≠ ⊤) {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (intPoints W)) : n < d := by
  have h1 : n ≤ d := by
    have h := (intPoints W).finrank_le
    rwa [Module.finrank_eq_card_basis b, Fintype.card_fin, Module.finrank_fin_fun] at h
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    subst h
    apply hW
    have hv : LinearIndependent ℤ (fun i => ((b i : intPoints W) : Fin n → ℤ)) :=
      b.linearIndependent.map' (intPoints W).subtype (Submodule.ker_subtype _)
    rw [eq_top_iff, ← span_top_of_int_basis _ hv, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b i).2

theorem caseA {d : ℕ}
    (ih : ∀ n < d, ∀ (z : ℕ → Fin n → ℤ) (η : ℕ → ℝ), (∀ i, 0 < η i) → Concl z η)
    (z : ℕ → Fin d → ℤ) (η : ℕ → ℝ) (hη : ∀ i, 0 < η i) (hf : Flat z) : Concl z η := by
  classical
  obtain ⟨W, hW, a, φ, hφ, hmem⟩ := hf
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) (intPoints W)
  have hn : n < d := rank_lt W hW b
  have hy : ∀ j, z (φ j) - a ∈ intPoints W := fun j => by
    show cast (z (φ j) - a) ∈ W
    rw [cast_sub]; exact hmem j
  let c : ℕ → Fin n → ℤ := fun j l => b.repr ⟨z (φ j) - a, hy j⟩ l
  have hc : ∀ j, ∑ l, c j l • ((b l : intPoints W) : Fin d → ℤ) = z (φ j) - a := by
    intro j
    have h := congrArg Subtype.val (b.sum_repr ⟨z (φ j) - a, hy j⟩)
    rw [Submodule.coe_sum] at h
    exact h
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    ∑ l : Fin n, (LinearMap.proj l : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight
      (cast ((b l : intPoints W) : Fin d → ℤ))
  have hB : ∀ u : Fin n → ℝ, B u = ∑ l, u l • cast ((b l : intPoints W) : Fin d → ℤ) := by
    intro u; simp [B, LinearMap.sum_apply]
  let Ψ : (Fin n → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    B.toAffineMap + AffineMap.const ℝ (Fin n → ℝ) (cast a)
  have hΨ : ∀ u, Ψ u = B u + cast a := fun u => rfl
  -- `Ψ` sends integer coordinates to integer points
  have hΨint : ∀ y : Fin n → ℤ,
      Ψ (cast y) = cast (a + ∑ l, y l • ((b l : intPoints W) : Fin d → ℤ)) := by
    intro y
    rw [hΨ, hB]
    funext r
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cast_apply]
    push_cast
    ring
  have hΨc : ∀ j, Ψ (cast (c j)) = cast (z (φ j)) := by
    intro j
    rw [hΨint, hc, add_sub_cancel]
  obtain ⟨i, p', hp', s, hs0, hs1, w', hw'⟩ := ih n hn c (fun j => η (φ j)) (fun j => hη _)
  refine ⟨φ i, Ψ p', ?_, s, hs0, hs1, a + ∑ l, w' l • ((b l : intPoints W) : Fin d → ℤ), ?_⟩
  · have h1 : Ψ p' ∈ convexHull ℝ (Ψ '' ((fun k => cast (c k)) '' Ioi i)) := by
      rw [← AffineMap.image_convexHull]; exact ⟨p', hp', rfl⟩
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨φ k, hφ hk, (hΨc k).symm⟩
  · rw [← hΨint, hw', ← hΨc i]
    simp only [hΨ, map_add, map_smul, map_sub]
    module

/-! ### Case B: the shift monoid -/

section CaseB
variable {d : ℕ}

/-- Shifts `x` with `U + x ⊆ U + N ℤ^d`. -/
def Shift (U : Set (Fin d → ℝ)) (N : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ u ∈ U, ∃ m : Fin d → ℤ, u + x + N • cast m ∈ U}

lemma shift_zero (U : Set (Fin d → ℝ)) (N : ℝ) : (0 : Fin d → ℝ) ∈ Shift U N := by
  intro u hu
  exact ⟨0, by simpa [cast_zero] using hu⟩

lemma shift_add {U : Set (Fin d → ℝ)} {N : ℝ} {x y : Fin d → ℝ}
    (hx : x ∈ Shift U N) (hy : y ∈ Shift U N) : x + y ∈ Shift U N := by
  intro u hu
  obtain ⟨m, hm⟩ := hx u hu
  obtain ⟨m', hm'⟩ := hy _ hm
  refine ⟨m + m', ?_⟩
  convert hm' using 1
  rw [cast_add, smul_add]; abel

lemma shift_lattice (U : Set (Fin d → ℝ)) (N : ℝ) (m : Fin d → ℤ) :
    N • cast m ∈ Shift U N := by
  intro u hu
  refine ⟨-m, ?_⟩
  convert hu using 1
  rw [cast_neg, smul_neg]; abel

lemma shift_nsmul {U : Set (Fin d → ℝ)} {N : ℝ} {x : Fin d → ℝ} (hx : x ∈ Shift U N) :
    ∀ k : ℕ, k • x ∈ Shift U N
  | 0 => by simpa using shift_zero U N
  | k + 1 => by rw [succ_nsmul]; exact shift_add (shift_nsmul hx k) hx

lemma shift_closed {U : Set (Fin d → ℝ)} (hU : IsOpen U) (N : ℝ) : IsClosed (Shift U N) := by
  apply isClosed_of_closure_subset
  intro x hx u hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  have hu' : u + x - y ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have e : u + x - y - u = x - y := by abel
    rw [e, ← dist_eq_norm]; exact hxy
  obtain ⟨m, hm⟩ := hy _ hu'
  refine ⟨m, ?_⟩
  convert hm using 1; abel

/-- The closed monoid `Shift U N` is closed under negation (pigeonhole on the torus). -/
lemma shift_neg {U : Set (Fin d → ℝ)} {N : ℝ} (hN : 0 < N) (hc : IsClosed (Shift U N))
    {x : Fin d → ℝ} (hx : x ∈ Shift U N) : -x ∈ Shift U N := by
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hN0 : N ≠ 0 := hN.ne'
  obtain ⟨K, hK⟩ := exists_nat_gt (N / ε)
  have hK0 : (0 : ℝ) < K := lt_trans (div_pos hN hε) hK
  have hfl : ∀ y : ℝ, ⌊(K : ℝ) * Int.fract y⌋₊ < K := by
    intro y
    rw [Nat.floor_lt (mul_nonneg hK0.le (Int.fract_nonneg y))]
    have := Int.fract_lt_one y
    nlinarith
  let cell : ℕ → (Fin d → Fin K) :=
    fun n r => ⟨⌊(K : ℝ) * Int.fract ((n : ℝ) * x r / N)⌋₊, hfl _⟩
  have key : ∀ a b : ℕ, a < b → cell a = cell b → ∃ y ∈ Shift U N, dist (-x) y < ε := by
    intro a b hab hcell
    let m : Fin d → ℤ := fun r => ⌊(b : ℝ) * x r / N⌋ - ⌊(a : ℝ) * x r / N⌋
    refine ⟨(b - (a + 1)) • x + N • cast (-m),
      shift_add (shift_nsmul hx _) (shift_lattice U N _), ?_⟩
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro r
    have hcr : ⌊(K : ℝ) * Int.fract ((a : ℝ) * x r / N)⌋₊ =
        ⌊(K : ℝ) * Int.fract ((b : ℝ) * x r / N)⌋₊ := by
      have := congrArg Fin.val (congrFun hcell r)
      simpa [cell] using this
    have hfa := Int.fract_nonneg ((a : ℝ) * x r / N)
    have hfb := Int.fract_nonneg ((b : ℝ) * x r / N)
    have h1 := Nat.floor_le (mul_nonneg hK0.le hfa)
    have h2 := Nat.lt_floor_add_one ((K : ℝ) * Int.fract ((a : ℝ) * x r / N))
    have h3 := Nat.floor_le (mul_nonneg hK0.le hfb)
    have h4 := Nat.lt_floor_add_one ((K : ℝ) * Int.fract ((b : ℝ) * x r / N))
    rw [hcr] at h1 h2
    have hdiff : |Int.fract ((a : ℝ) * x r / N) - Int.fract ((b : ℝ) * x r / N)| < 1 / K := by
      rw [abs_sub_lt_iff, lt_div_iff₀ hK0, lt_div_iff₀ hK0]
      constructor <;> nlinarith
    have hcoord : (-x - ((b - (a + 1)) • x + N • cast (-m))) r =
        N * (Int.fract ((a : ℝ) * x r / N) - Int.fract ((b : ℝ) * x r / N)) := by
      have ea := Int.floor_add_fract ((a : ℝ) * x r / N)
      have eb := Int.floor_add_fract ((b : ℝ) * x r / N)
      have hα : N * ((a : ℝ) * x r / N) = (a : ℝ) * x r := by field_simp
      have hβ : N * ((b : ℝ) * x r / N) = (b : ℝ) * x r := by field_simp
      have hk : (((b - (a + 1) : ℕ)) : ℝ) = (b : ℝ) - a - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cast_apply, m]
      rw [nsmul_eq_mul, hk]
      push_cast
      linear_combination N * eb - N * ea + hβ - hα
    rw [hcoord, Real.norm_eq_abs, abs_mul, abs_of_pos hN]
    calc N * |Int.fract ((a : ℝ) * x r / N) - Int.fract ((b : ℝ) * x r / N)|
        < N * (1 / K) := mul_lt_mul_of_pos_left hdiff hN
      _ = N / K := by ring
      _ < ε := by
        rw [div_lt_iff₀ hK0]
        rw [div_lt_iff₀ hε] at hK
        linarith
  obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite cell
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h heq
  · exact key b a h heq.symm

/-- The largest subspace inside `Shift U N`. -/
def lineSub (U : Set (Fin d → ℝ)) (N : ℝ) : Submodule ℝ (Fin d → ℝ) where
  carrier := {x | ∀ t : ℝ, t • x ∈ Shift U N}
  zero_mem' := fun t => by rw [smul_zero]; exact shift_zero U N
  add_mem' := fun {x y} hx hy t => by rw [smul_add]; exact shift_add (hx t) (hy t)
  smul_mem' := fun c x hx t => by rw [smul_smul]; exact hx _

lemma lineSub_sub_shift {U : Set (Fin d → ℝ)} {N : ℝ} {x : Fin d → ℝ}
    (hx : x ∈ lineSub U N) : x ∈ Shift U N := by
  simpa using hx 1

/-- The projection of `ℤ^d` along `lineSub U N` is uniformly discrete. -/
lemma separation {U : Set (Fin d → ℝ)} {N : ℝ} (hN : 0 < N) (hU : IsOpen U)
    (W' : Submodule ℝ (Fin d → ℝ)) (hc : IsCompl (lineSub U N) W')
    (P : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hP1 : ∀ x, P x ∈ W')
    (hP2 : ∀ x, x - P x ∈ lineSub U N) :
    ∃ δ > 0, ∀ m : Fin d → ℤ, P (cast m) ≠ 0 → δ ≤ ‖P (cast m)‖ := by
  have hS := shift_closed hU N
  have hPS : ∀ m : Fin d → ℤ, P (N • cast m) ∈ Shift U N := by
    intro m
    have h1 : -(N • cast m - P (N • cast m)) ∈ Shift U N :=
      lineSub_sub_shift ((lineSub U N).neg_mem (hP2 _))
    have := shift_add (shift_lattice U N m) h1
    simpa using this
  by_contra hcon
  push Not at hcon
  choose m hm0 hmδ using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hgpos : ∀ n, 0 < ‖P (cast (m n))‖ := fun n => norm_pos_iff.mpr (hm0 n)
  have hvs : ∀ n, ‖P (cast (m n))‖⁻¹ • P (cast (m n)) ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hgpos n).ne']
  obtain ⟨u, hu, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).tendsto_subseq hvs
  have hlim' : Tendsto (fun n => ‖P (cast (m (ψ n)))‖⁻¹ • P (cast (m (ψ n)))) atTop (𝓝 u) :=
    hlim
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have huW' : u ∈ W' := (W'.closed_of_finiteDimensional).mem_of_tendsto hlim'
    (Eventually.of_forall fun n => W'.smul_mem _ (hP1 _))
  have hg0 : Tendsto (fun n => ‖P (cast (m (ψ n)))‖) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => norm_nonneg _) (fun n => (hmδ (ψ n)).le)
  have huW : u ∈ lineSub U N := by
    intro t
    have ha0 : ∀ n, 0 < N * ‖P (cast (m (ψ n)))‖ := fun n => mul_pos hN (hgpos _)
    have hato : Tendsto (fun n => N * ‖P (cast (m (ψ n)))‖) atTop (𝓝 0) := by
      simpa using hg0.const_mul N
    have hfl : Tendsto (fun n => (⌊t / (N * ‖P (cast (m (ψ n)))‖)⌋ : ℝ) *
        (N * ‖P (cast (m (ψ n)))‖)) atTop (𝓝 t) := by
      have hlow : Tendsto (fun n => t - N * ‖P (cast (m (ψ n)))‖) atTop (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).sub hato
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n => ?_) (fun n => ?_)
      · have h := Int.lt_floor_add_one (t / (N * ‖P (cast (m (ψ n)))‖))
        have := (div_lt_iff₀ (ha0 n)).mp h
        nlinarith
      · have h := Int.floor_le (t / (N * ‖P (cast (m (ψ n)))‖))
        exact (le_div_iff₀ (ha0 n)).mp h
    have hseq := hfl.smul hlim'
    apply hS.mem_of_tendsto hseq
    refine Eventually.of_forall fun n => ?_
    have hg' : ‖P (cast (m (ψ n)))‖ ≠ 0 := (hgpos _).ne'
    have e : ((⌊t / (N * ‖P (cast (m (ψ n)))‖)⌋ : ℝ) * (N * ‖P (cast (m (ψ n)))‖)) •
        (‖P (cast (m (ψ n)))‖⁻¹ • P (cast (m (ψ n)))) =
        P (N • cast (⌊t / (N * ‖P (cast (m (ψ n)))‖)⌋ • m (ψ n))) := by
      rw [cast_zsmul, map_smul, map_smul, smul_smul, smul_smul]
      congr 1
      rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hg', mul_one]
      ring
    have hmem := hPS (⌊t / (N * ‖P (cast (m (ψ n)))‖)⌋ • m (ψ n))
    rw [← e] at hmem
    exact hmem
  have := (Submodule.disjoint_def.mp hc.disjoint) u huW huW'
  rw [this, norm_zero] at hu1
  exact zero_ne_one hu1

/-- Algebra used in the recession step. -/
lemma combo_identity {V : Type*} [AddCommGroup V] [Module ℝ V] (u cz Pz r : V) (t ρ : ℝ)
    (hθ : t / ρ ≠ 1) :
    (1 - t / ρ) • ((1 - t / ρ)⁻¹ • (u + t • (r - ρ⁻¹ • Pz))) + (t / ρ) • cz =
      u + t • r + (t / ρ) • (cz - Pz) := by
  have h1 : 1 - t / ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  rw [smul_smul, mul_inv_cancel₀ h1, one_smul, div_eq_mul_inv]
  module

theorem caseB (z : ℕ → Fin d → ℤ) (η : ℕ → ℝ) (hη : ∀ i, 0 < η i)
    (hbad : ¬ Concl z η) (hflat : ¬ Flat z) : False := by
  classical
  set C := convexHull ℝ ((fun k => cast (z k)) '' Ioi 0) with hC
  set U := interior C with hUdef
  have hUo : IsOpen U := isOpen_interior
  have hCc : Convex ℝ C := convex_convexHull ℝ _
  -- the interior is nonempty, otherwise all `z k` (`k ≥ 1`) lie in a proper affine subspace
  have hUne : U.Nonempty := by
    rw [hUdef, hCc.interior_nonempty_iff_affineSpan_eq_top, hC, affineSpan_convexHull]
    by_contra hA
    apply hflat
    have hmemA : ∀ k, 0 < k → cast (z k) ∈ affineSpan ℝ ((fun k => cast (z k)) '' Ioi 0) :=
      fun k hk => mem_affineSpan ℝ ⟨k, hk, rfl⟩
    have hne : ((affineSpan ℝ ((fun k => cast (z k)) '' Ioi 0)) : Set (Fin d → ℝ)).Nonempty :=
      ⟨_, hmemA 1 one_pos⟩
    refine ⟨(affineSpan ℝ ((fun k => cast (z k)) '' Ioi 0)).direction,
      fun h => hA ((AffineSubspace.direction_eq_top_iff_of_nonempty hne).mp h),
      z 1, fun j => j + 1, by intro a b h; dsimp only; omega, fun j => ?_⟩
    have := AffineSubspace.vsub_mem_direction (hmemA (j + 1) (by omega)) (hmemA 1 one_pos)
    simpa [vsub_eq_sub] using this
  -- the scale `N ≥ 1/η 0`
  obtain ⟨N, hN⟩ := exists_nat_gt (η 0)⁻¹
  have hNpos : (0 : ℝ) < N := lt_trans (inv_pos.mpr (hη 0)) hN
  have hsN : 1 / (N : ℝ) ≤ η 0 := by
    have h := mul_lt_mul_of_pos_left hN (hη 0)
    rw [mul_inv_cancel₀ (hη 0).ne'] at h
    rw [div_le_iff₀ hNpos]; linarith
  -- failure of the conclusion at `i = 0`
  have hH0 : ∀ m : Fin d → ℤ, cast (z 0) + (N : ℝ) • cast m ∉ U := by
    intro m hm
    apply hbad
    refine ⟨0, cast (z 0) + (N : ℝ) • cast m, interior_subset hm, 1 / (N : ℝ), by positivity,
      hsN, z 0 + m, ?_⟩
    rw [cast_add, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hNpos.ne', one_smul]
  set W := lineSub U (N : ℝ) with hW
  have hWtop : W ≠ ⊤ := by
    intro h
    obtain ⟨u, hu⟩ := hUne
    have hx : cast (z 0) - u ∈ W := h ▸ Submodule.mem_top
    obtain ⟨m, hm⟩ := lineSub_sub_shift hx u hu
    apply hH0 m
    convert hm using 1; abel
  obtain ⟨W', hc⟩ := W.exists_isCompl
  let e := Submodule.prodEquivOfIsCompl W W' hc
  let P : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    W'.subtype ∘ₗ LinearMap.snd ℝ W W' ∘ₗ e.symm.toLinearMap
  have hP1 : ∀ x, P x ∈ W' := fun x => (e.symm x).2.2
  have hP2 : ∀ x, x - P x ∈ W := by
    intro x
    have h' : ((e.symm x).1 : Fin d → ℝ) + ((e.symm x).2 : Fin d → ℝ) = x := by
      rw [← Submodule.coe_prodEquivOfIsCompl' W W' hc, LinearEquiv.apply_symm_apply]
    have h2 : x - P x = ((e.symm x).1 : Fin d → ℝ) := sub_eq_iff_eq_add.mpr h'.symm
    rw [h2]; exact (e.symm x).1.2
  obtain ⟨δ, hδ, hsep⟩ := separation hNpos hUo W' hc P hP1 hP2
  by_cases hb : ∃ R : ℝ, ∃ᶠ k in atTop, ‖P (cast (z k))‖ ≤ R
  · -- bounded along a subsequence: infinitely many `z k` in one translate of `W`
    obtain ⟨R, hR⟩ := hb
    obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop hR
    obtain ⟨c, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded
      (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := R))
      (x := fun j => P (cast (z (φ j)))) (fun j => by simpa using hφR j)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) (δ / 2) (by positivity))
    apply hflat
    refine ⟨W, hWtop, z (φ (ψ J)), fun j => φ (ψ (j + J)), ?_, fun j => ?_⟩
    · intro a b hab; exact hφ (hψ (by omega))
    · have h1 : dist (P (cast (z (φ (ψ (j + J)))))) c < δ / 2 := hJ (j + J) (by omega)
      have h2 : dist (P (cast (z (φ (ψ J))))) c < δ / 2 := hJ J le_rfl
      have hclose : ‖P (cast (z (φ (ψ (j + J))))) - P (cast (z (φ (ψ J))))‖ < δ := by
        rw [← dist_eq_norm]
        calc dist (P (cast (z (φ (ψ (j + J)))))) (P (cast (z (φ (ψ J)))))
            ≤ dist (P (cast (z (φ (ψ (j + J)))))) c + dist c (P (cast (z (φ (ψ J))))) :=
              dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := by rw [dist_comm c]; exact add_lt_add h1 h2
          _ = δ := by ring
      have hzero : P (cast (z (φ (ψ (j + J))) - z (φ (ψ J)))) = 0 := by
        by_contra hne
        have := hsep _ hne
        rw [cast_sub, map_sub] at this
        linarith
      have := hP2 (cast (z (φ (ψ (j + J))) - z (φ (ψ J))))
      rw [hzero, sub_zero, cast_sub] at this
      exact this
  · -- unbounded: a recession direction outside `W`
    push Not at hb
    have htend : Tendsto (fun k => ‖P (cast (z k))‖) atTop atTop :=
      tendsto_atTop.mpr fun R => (hb R).mono fun k hk => hk.le
    have hvb : ∀ k, ‖P (cast (z k))‖⁻¹ • P (cast (z k)) ∈
        Metric.closedBall (0 : Fin d → ℝ) 1 := by
      intro k
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
      rcases eq_or_ne ‖P (cast (z k))‖ 0 with h | h
      · rw [h]; simp
      · rw [inv_mul_cancel₀ h]
    obtain ⟨r, -, φ, hφ, hvlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hvb
    have hvlim' : Tendsto (fun j => ‖P (cast (z (φ j)))‖⁻¹ • P (cast (z (φ j)))) atTop (𝓝 r) :=
      hvlim
    have hρ : Tendsto (fun j => ‖P (cast (z (φ j)))‖) atTop atTop :=
      htend.comp hφ.tendsto_atTop
    have hr1 : ‖r‖ = 1 := by
      have h1 : Tendsto (fun j => ‖‖P (cast (z (φ j)))‖⁻¹ • P (cast (z (φ j)))‖) atTop
          (𝓝 ‖r‖) := hvlim'.norm
      have h2 : Tendsto (fun j => ‖‖P (cast (z (φ j)))‖⁻¹ • P (cast (z (φ j)))‖) atTop
          (𝓝 1) := by
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hρ.eventually_gt_atTop 0] with j hj
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hj.ne']
      exact tendsto_nhds_unique h1 h2
    have hrW' : r ∈ W' := (W'.closed_of_finiteDimensional).mem_of_tendsto hvlim'
      (Eventually.of_forall fun j => W'.smul_mem _ (hP1 _))
    have K3 : ∀ t : ℝ, 0 ≤ t → t • r ∈ Shift U (N : ℝ) := by
      intro t ht u hu
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo u hu
      have hθ : Tendsto (fun j => t / ‖P (cast (z (φ j)))‖) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hρ
      have hu' : Tendsto (fun j => (1 - t / ‖P (cast (z (φ j)))‖)⁻¹ •
          (u + t • (r - ‖P (cast (z (φ j)))‖⁻¹ • P (cast (z (φ j)))))) atTop (𝓝 u) := by
        have h1 : Tendsto (fun j => (1 - t / ‖P (cast (z (φ j)))‖)⁻¹) atTop (𝓝 1) := by
          have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ).inv₀ (by norm_num)
          simpa using this
        have h2 : Tendsto (fun j => u + t • (r - ‖P (cast (z (φ j)))‖⁻¹ • P (cast (z (φ j)))))
            atTop (𝓝 u) := by
          have := (tendsto_const_nhds (x := u)).add
            ((tendsto_const_nhds (x := t)).smul ((tendsto_const_nhds (x := r)).sub hvlim'))
          simpa using this
        simpa using h1.smul h2
      have hev : ∀ᶠ j in atTop,
          dist ((1 - t / ‖P (cast (z (φ j)))‖)⁻¹ •
            (u + t • (r - ‖P (cast (z (φ j)))‖⁻¹ • P (cast (z (φ j)))))) u < ε ∧
          t / ‖P (cast (z (φ j)))‖ < 1 ∧ 0 < ‖P (cast (z (φ j)))‖ ∧ 0 < φ j :=
        ((Metric.tendsto_nhds.mp hu' ε hε).and ((hθ.eventually (gt_mem_nhds one_pos)).and
          ((hρ.eventually_gt_atTop 0).and (hφ.tendsto_atTop.eventually_gt_atTop 0))))
      obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hev.exists
      have hu'U : (1 - t / ‖P (cast (z (φ j)))‖)⁻¹ •
          (u + t • (r - ‖P (cast (z (φ j)))‖⁻¹ • P (cast (z (φ j))))) ∈ U :=
        hball (Metric.mem_ball.mpr hj1)
      have hzC : cast (z (φ j)) ∈ C := subset_convexHull ℝ _ ⟨φ j, hj4, rfl⟩
      have hq := hCc.combo_interior_self_mem_interior hu'U hzC
        (a := 1 - t / ‖P (cast (z (φ j)))‖) (b := t / ‖P (cast (z (φ j)))‖)
        (by linarith) (div_nonneg ht hj3.le) (by ring)
      rw [combo_identity _ _ _ _ _ _ hj2.ne] at hq
      have hw : -((t / ‖P (cast (z (φ j)))‖) • (cast (z (φ j)) - P (cast (z (φ j))))) ∈
          Shift U (N : ℝ) :=
        lineSub_sub_shift (W.neg_mem (W.smul_mem _ (hP2 _)))
      obtain ⟨m, hm⟩ := hw _ hq
      exact ⟨m, by convert hm using 1; abel⟩
    have hall : ∀ t : ℝ, t • r ∈ Shift U (N : ℝ) := by
      intro t
      rcases le_or_gt 0 t with ht | ht
      · exact K3 t ht
      · have := shift_neg hNpos (shift_closed hUo _) (K3 (-t) (by linarith))
        simpa [neg_smul] using this
    have hrW : r ∈ W := hall
    have := (Submodule.disjoint_def.mp hc.disjoint) r hrW hrW'
    rw [this, norm_zero] at hr1
    exact zero_ne_one hr1

end CaseB

/-! ### Lemma L -/

/-- **Lemma L** (convex-hull form). -/
theorem lemmaL : ∀ (d : ℕ) (z : ℕ → Fin d → ℤ) (η : ℕ → ℝ), (∀ i, 0 < η i) → Concl z η := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro z η hη
    by_contra hbad
    by_cases hf : Flat z
    · exact hbad (caseA ih z η hη hf)
    · exact caseB z η hη hbad hf

/-! ### The finite-weight form of the manuscript -/

/-- Finite convex combinations of the `f k` with `k > i`. -/
def Combos {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) (i : ℕ) : Set V :=
  {p | ∃ S : Finset ℕ, ∃ μ : ℕ → ℝ, (∀ k ∈ S, i < k) ∧ (∀ k ∈ S, 0 ≤ μ k) ∧
    ∑ k ∈ S, μ k = 1 ∧ p = ∑ k ∈ S, μ k • f k}

lemma combos_convex {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) (i : ℕ) :
    Convex ℝ (Combos f i) := by
  classical
  rintro p ⟨S, μ, hS, hμ, h1, rfl⟩ q ⟨S', μ', hS', hμ', h1', rfl⟩ a b ha hb hab
  refine ⟨S ∪ S', fun k => a * (if k ∈ S then μ k else 0) + b * (if k ∈ S' then μ' k else 0),
    ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · exact hS k h
    · exact hS' k h
  · intro k _
    have e1 : 0 ≤ (if k ∈ S then μ k else 0) := by
      split_ifs with h
      · exact hμ k h
      · exact le_rfl
    have e2 : 0 ≤ (if k ∈ S' then μ' k else 0) := by
      split_ifs with h
      · exact hμ' k h
      · exact le_rfl
    exact add_nonneg (mul_nonneg ha e1) (mul_nonneg hb e2)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, h1, h1']
    linarith
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
      zero_smul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right]

lemma convexHull_subset_combos {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) (i : ℕ) :
    convexHull ℝ (f '' Ioi i) ⊆ Combos f i := by
  refine convexHull_min ?_ (combos_convex f i)
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨{k}, fun _ => 1, by simpa using hk, by simp, by simp, by simp⟩

/-- **Lemma L**, in the finite-weight form of the manuscript: an index `i`, finitely supported
    probability weights `μ` on `{k > i}` and `s ∈ (0, η i]` with
    `z i + s (∑ μ_k z_k - z i) ∈ ℤ^d`. -/
theorem lemmaL_weights (d : ℕ) (z : ℕ → Fin d → ℤ) (η : ℕ → ℝ) (hη : ∀ i, 0 < η i) :
    ∃ i : ℕ, ∃ S : Finset ℕ, ∃ μ : ℕ → ℝ, (∀ k ∈ S, i < k) ∧ (∀ k ∈ S, 0 ≤ μ k) ∧
      ∑ k ∈ S, μ k = 1 ∧ ∃ s : ℝ, 0 < s ∧ s ≤ η i ∧ ∃ w : Fin d → ℤ, ∀ r : Fin d,
        (w r : ℝ) = (z i r : ℝ) + s * ((∑ k ∈ S, μ k * (z k r : ℝ)) - (z i r : ℝ)) := by
  obtain ⟨i, p, hp, s, hs0, hs1, w, hw⟩ := lemmaL d z η hη
  obtain ⟨S, μ, hS, hμ, h1, rfl⟩ := convexHull_subset_combos (fun k => cast (z k)) i hp
  refine ⟨i, S, μ, hS, hμ, h1, s, hs0, hs1, w, fun r => ?_⟩
  have := congrFun hw r
  simpa [Finset.sum_apply] using this

end LemmaL

#print axioms LemmaL.lemmaL
#print axioms LemmaL.lemmaL_weights
