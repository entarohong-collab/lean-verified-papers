module

public import Q3.PaperCheck
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section


/-!
# Paper 1B, Proposition 1.2 (indispensability of the unclosed recession cone)

The set `M` below is the closed convex set of the manuscript, with the
manuscript's coordinates `x = (x₁,x₂)`, `y = (y₁,y₂,y₃)`, `z = (z₁,z₂,z₃)`
written with indices `0,1,2`.  The ordering `(x, y, z)` is the ordering of
`Paper.representable`.

`closedIndexTest` is the rational unboundedness test of
Definition 1.1(b) with the unclosed recession cone `I'_∞` replaced by the
closed recession cone `(cl I')_∞`.  It quantifies over all affine maps
`z ↦ c + Q z` with a rational matrix `Q` and an arbitrary real translation `c`
(this contains every rational affine map).
-/

namespace Paper1B
open Filter Topology Paper
noncomputable section

/-- Image of `I` under the affine map `z ↦ c + Q z`. -/
def img {d : ℕ} {κ : Type} [Fintype κ] (q : κ → Fin d → ℚ) (c : κ → ℝ)
    (I : Set (R d)) : Set (κ → ℝ) :=
  (fun z : R d => fun j => c j + ∑ i, (q j i:ℝ) * z i) '' I

/-- Rational unboundedness with the CLOSED recession cone `(cl I')_∞`. -/
def closedIndexTest {d : ℕ} (I : Set (R d)) : Prop :=
  ∀ (κ : Type) [Fintype κ] (q : κ → Fin d → ℚ) (c : κ → ℝ),
    Bornology.IsBounded (img q c I) ∨ ∃ u : κ → ℤ, u ≠ 0 ∧
      ∀ z ∈ closure (img q c I), ∀ t : ℝ, 0 ≤ t →
        (fun j => z j + t * (u j:ℝ)) ∈ closure (img q c I)

/-- The closed convex set `M` of the proof of Proposition 1.2. -/
def M : Set ((ℝ × ℝ) × R 3 × R 3) := {p |
  p.1 = (p.2.2 0, p.2.2 1) ∧ 0 ≤ p.2.2 0 ∧ 0 ≤ p.2.2 2 ∧ p.2.2 2 ≤ 1/2 ∧
  0 ≤ p.2.1 0 ∧ 0 ≤ p.2.1 1 ∧ p.2.1 2 = Real.sqrt 2 * p.2.2 0 ∧
  (p.2.2 1 - p.2.1 2)^2 ≤ 1 + p.2.1 0 ∧ (p.2.1 0)^2 ≤ p.2.1 1 * p.2.2 2}

/-- The real index set `I = proj_z M`. -/
def I : Set (R 3) := {z | ∃ x y, (x, y, z) ∈ M}

/-- `S = {(z₁,z₂) ∈ ℤ² : z₁ ≥ 0, |z₂ - √2 z₁| ≤ 1}`. -/
def S : Set (ℝ × ℝ) := {x | x.1 ∈ Examples.lattice ∧ x.2 ∈ Examples.lattice ∧
  0 ≤ x.1 ∧ |x.2 - Real.sqrt 2 * x.1| ≤ 1}

lemma v0 {α : Type} (a b c : α) : ![a, b, c] 0 = a := rfl
lemma v1 {α : Type} (a b c : α) : ![a, b, c] 1 = b := rfl
lemma v2 {α : Type} (a b c : α) : ![a, b, c] 2 = c := rfl

lemma mem_M_iff (x : ℝ × ℝ) (y z : R 3) : (x, y, z) ∈ M ↔
    x = (z 0, z 1) ∧ 0 ≤ z 0 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1/2 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧
    y 2 = Real.sqrt 2 * z 0 ∧ (z 1 - y 2)^2 ≤ 1 + y 0 ∧ (y 0)^2 ≤ y 1 * z 2 := Iff.rfl

lemma rot_cone {a b x y u v s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (h1 : x^2 ≤ u*s) (h2 : y^2 ≤ v*t) :
    (a*x+b*y)^2 ≤ (a*u+b*v)*(a*s+b*t) := by
  have key : 2*x*y ≤ u*t + v*s := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ u*t + v*s := by positivity
    have h3 : (u*t+v*s)^2 < (2*x*y)^2 := by
      nlinarith [mul_pos (sub_pos.2 hcon) (show 0 < 2*x*y + (u*t+v*s) by linarith)]
    have h4 : 4*(u*t)*(v*s) ≤ (u*t+v*s)^2 := by nlinarith [sq_nonneg (u*t - v*s)]
    have h5 : x^2*y^2 ≤ (u*s)*(v*t) := mul_le_mul h1 h2 (sq_nonneg y) (mul_nonneg hu hs)
    have e1 : (2*x*y)^2 = 4*(x^2*y^2) := by ring
    have e2 : 4*((u*s)*(v*t)) = 4*(u*t)*(v*s) := by ring
    linarith
  have e1 : (a*x+b*y)^2 = a^2*x^2 + a*b*(2*x*y) + b^2*y^2 := by ring
  have e2 : (a*u+b*v)*(a*s+b*t) = a^2*(u*s) + a*b*(u*t+v*s) + b^2*(v*t) := by ring
  have k1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  have k2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
  have k3 := mul_le_mul_of_nonneg_left key (mul_nonneg ha hb)
  nlinarith

theorem M_closed : IsClosed M := by
  have x : Continuous (fun p : (ℝ × ℝ) × R 3 × R 3 => p.1) := by fun_prop
  have z0 : Continuous (fun p : (ℝ × ℝ) × R 3 × R 3 => p.2.2 0) := by fun_prop
  have z1 : Continuous (fun p : (ℝ × ℝ) × R 3 × R 3 => p.2.2 1) := by fun_prop
  have z2 : Continuous (fun p : (ℝ × ℝ) × R 3 × R 3 => p.2.2 2) := by fun_prop
  have y0 : Continuous (fun p : (ℝ × ℝ) × R 3 × R 3 => p.2.1 0) := by fun_prop
  have y1 : Continuous (fun p : (ℝ × ℝ) × R 3 × R 3 => p.2.1 1) := by fun_prop
  have y2 : Continuous (fun p : (ℝ × ℝ) × R 3 × R 3 => p.2.1 2) := by fun_prop
  exact (isClosed_eq x (z0.prodMk z1)).inter ((isClosed_le continuous_const z0).inter
    ((isClosed_le continuous_const z2).inter ((isClosed_le z2 continuous_const).inter
    ((isClosed_le continuous_const y0).inter ((isClosed_le continuous_const y1).inter
    ((isClosed_eq y2 (continuous_const.mul z0)).inter
    ((isClosed_le ((z1.sub y2).pow 2) (continuous_const.add y0)).inter
    (isClosed_le (y0.pow 2) (y1.mul z2)))))))))

theorem M_convex : Convex ℝ M := by
  rintro p ⟨hx, hz0, hz2, hz2', hy0, hy1, hy2, hq, hr⟩ q
    ⟨kx, kz0, kz2, kz2', ky0, ky1, ky2, kq, kr⟩ a b ha hb hab
  simp only [M, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, by positivity, by positivity, ?_, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [hx, kx]; simp
  · nlinarith
  · rw [hy2, ky2]; ring
  · have j := Examples.jensen ha hb hab hq kq
    have e : a * p.2.2 1 + b * q.2.2 1 - (a * p.2.1 2 + b * q.2.1 2) =
        a * (p.2.2 1 - p.2.1 2) + b * (q.2.2 1 - q.2.1 2) := by ring
    rw [e]
    nlinarith
  · exact rot_cone ha hb hy1 hz2 ky1 kz2 hr kr

lemma I_sub {z : R 3} (h : z ∈ I) : 0 ≤ z 0 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1/2 := by
  obtain ⟨_, _, _, a, b, c, _⟩ := h
  exact ⟨a, b, c⟩

/-- The displayed formula for `I` in the proof of Proposition 1.2. -/
theorem I_eq : I = {z | 0 ≤ z 0 ∧ 0 < z 2 ∧ z 2 ≤ 1/2} ∪
    {z | 0 ≤ z 0 ∧ z 2 = 0 ∧ |z 1 - Real.sqrt 2 * z 0| ≤ 1} := by
  ext z
  constructor
  · rintro ⟨x, y, h⟩
    rw [mem_M_iff] at h
    obtain ⟨hx, hz0, hz2, hz2', hy0, hy1, hy2, hq, hr⟩ := h
    rcases hz2.eq_or_lt with e | lt
    · right
      refine ⟨hz0, e.symm, ?_⟩
      rw [← e, mul_zero] at hr
      have y00 : y 0 = 0 := by nlinarith
      rw [y00, add_zero, hy2] at hq
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · exact Or.inl ⟨hz0, lt, hz2'⟩
  · rintro (⟨hz0, lt, hz2'⟩ | ⟨hz0, e, hab⟩)
    · refine ⟨(z 0, z 1), ![(z 1 - Real.sqrt 2 * z 0)^2,
        ((z 1 - Real.sqrt 2 * z 0)^2)^2 / z 2, Real.sqrt 2 * z 0], ?_⟩
      rw [mem_M_iff]
      simp only [v0, v1, v2]
      refine ⟨trivial, hz0, lt.le, hz2', by positivity, div_nonneg (by positivity) lt.le, trivial,
        by linarith, ?_⟩
      rw [div_mul_cancel₀ _ lt.ne']
    · refine ⟨(z 0, z 1), ![0, 0, Real.sqrt 2 * z 0], ?_⟩
      rw [mem_M_iff]
      simp only [v0, v1, v2]
      obtain ⟨l, r⟩ := abs_le.mp hab
      refine ⟨trivial, hz0, e.ge, by rw [e]; norm_num, le_rfl, le_rfl, trivial, by nlinarith, by
        rw [e]; norm_num⟩

/-- `[0,∞) × ℝ × [0,1/2] ⊆ cl I`. -/
lemma box_sub_closure {z : R 3} (h0 : 0 ≤ z 0) (h2 : 0 ≤ z 2) (h2' : z 2 ≤ 1/2) :
    z ∈ closure I := by
  rcases h2.eq_or_lt with e | lt
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε/2) (1/2)
    have dpos : 0 < δ := by positivity
    refine ⟨![z 0, z 1, δ], ?_, ?_⟩
    · rw [I_eq]
      left
      exact ⟨by simpa using h0, by simpa using dpos, by simp [δ]⟩
    · rw [dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · simpa using hε
      · simpa using hε
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Real.dist_eq, ← e, zero_sub, abs_neg, abs_of_pos dpos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · apply subset_closure
    rw [I_eq]
    exact Or.inl ⟨h0, lt, h2'⟩

/-- `cl I = [0,∞) × ℝ × [0,1/2]`. -/
theorem closure_I : closure I = {z : R 3 | 0 ≤ z 0 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1/2} := by
  apply Set.Subset.antisymm
  · apply closure_minimal (fun z h => I_sub h)
    have c0 : Continuous (fun z : R 3 => z 0) := continuous_apply 0
    have c2 : Continuous (fun z : R 3 => z 2) := continuous_apply 2
    exact (isClosed_le continuous_const c0).inter ((isClosed_le continuous_const c2).inter
      (isClosed_le c2 continuous_const))
  · rintro z ⟨a, b, c⟩
    exact box_sub_closure a b c

/-- Shifting along a nonzero rational column whose direction recedes in `cl I`. -/
lemma column_recession {κ : Type} [Fintype κ] (q : κ → Fin 3 → ℚ) (c : κ → ℝ) (i : Fin 3)
    (sh : ℝ → R 3 → R 3) (hsh : ∀ ζ ∈ I, ∀ s : ℝ, 0 ≤ s → sh s ζ ∈ closure I)
    (hA : ∀ ζ s j, c j + ∑ i', (q j i':ℝ) * sh s ζ i' = (c j + ∑ i', (q j i':ℝ) * ζ i') +
      s * (q j i:ℝ))
    (hne : ∃ j, q j i ≠ 0) :
    ∃ u : κ → ℤ, u ≠ 0 ∧ ∀ z ∈ closure (img q c I), ∀ t : ℝ, 0 ≤ t →
      (fun j => z j + t * (u j:ℝ)) ∈ closure (img q c I) := by
  obtain ⟨n, hn, w, hw⟩ := Recession.clear_vector (fun j => q j i)
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨w, ?_, ?_⟩
  · intro wz
    obtain ⟨j, hj⟩ := hne
    have k := hw j
    rw [wz] at k
    simp only [Pi.zero_apply, Int.cast_zero, mul_eq_zero] at k
    rcases k with k | k
    · exact npos.ne' k
    · exact hj (by exact_mod_cast k)
  · let A : R 3 → (κ → ℝ) := fun z => fun j => c j + ∑ i, (q j i:ℝ) * z i
    have Acont : Continuous A := by
      unfold A
      exact continuous_pi fun j => continuous_const.add
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
    intro z hz t ht
    let f : (κ → ℝ) → (κ → ℝ) := fun z => fun j => z j + t * (w j:ℝ)
    have fcont : Continuous f := by
      unfold f
      exact continuous_pi fun j => (continuous_apply j).add continuous_const
    have step : f '' img q c I ⊆ closure (img q c I) := by
      rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      have m : A (sh (t*n) ζ) ∈ A '' closure I := ⟨_, hsh ζ hζ (t*n) (by positivity), rfl⟩
      have m' := image_closure_subset_closure_image Acont m
      have e : A (sh (t*n) ζ) = f (A ζ) := by
        funext j
        simp only [A, f, hA ζ (t*n) j, ← hw j]
        ring
      rw [e] at m'
      exact m'
    have := image_closure_subset_closure_image fcont ⟨z, hz, rfl⟩
    have h2 : closure (f '' img q c I) ⊆ closure (img q c I) := by
      simpa using closure_mono step
    exact h2 this

/-- Proposition 1.2 (i): the closed-cone test is passed. -/
theorem closed_test : closedIndexTest I := by
  intro κ _ q c
  by_cases h1 : ∃ j, q j 1 ≠ 0
  · right
    apply column_recession q c 1 (fun s ζ => ![ζ 0, ζ 1 + s, ζ 2])
    · intro ζ hζ s _
      obtain ⟨a, b, d⟩ := I_sub hζ
      exact box_sub_closure (by simpa using a) (by simpa using b) (by simpa using d)
    · intro ζ s j
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · exact h1
  by_cases h0 : ∃ j, q j 0 ≠ 0
  · right
    apply column_recession q c 0 (fun s ζ => ![ζ 0 + s, ζ 1, ζ 2])
    · intro ζ hζ s hs
      obtain ⟨a, b, d⟩ := I_sub hζ
      exact box_sub_closure (by simp; linarith) (by simpa using b) (by simpa using d)
    · intro ζ s j
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · exact h0
  · left
    push Not at h0 h1
    rw [Paper.bounded_iff]
    refine ⟨∑ j, (|c j| + |(q j 2:ℝ)|), ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩ j
    obtain ⟨_, b, d⟩ := I_sub hζ
    simp only [Fin.sum_univ_three, h0 j, h1 j, Rat.cast_zero, zero_mul, zero_add]
    have k1 : |c j + (q j 2:ℝ) * ζ 2| ≤ |c j| + |(q j 2:ℝ)| := by
      have h3 : |(q j 2:ℝ) * ζ 2| ≤ |(q j 2:ℝ)| := by
        rw [abs_mul]
        have : |ζ 2| ≤ 1 := by rw [abs_of_nonneg b]; linarith
        nlinarith [abs_nonneg (q j 2:ℝ), abs_nonneg (ζ 2)]
      linarith [abs_add_le (c j) ((q j 2:ℝ) * ζ 2)]
    exact k1.trans (Finset.single_le_sum (f := fun j => |c j| + |(q j 2:ℝ)|)
      (fun j _ => by positivity) (Finset.mem_univ j))

theorem S_closed : IsClosed S := by
  have a : Continuous (fun x : ℝ × ℝ => |x.2 - Real.sqrt 2 * x.1|) :=
    (continuous_snd.sub (continuous_const.mul continuous_fst)).abs
  exact (Real.isClosed_range_intCast.preimage continuous_fst).inter
    ((Real.isClosed_range_intCast.preimage continuous_snd).inter
    ((isClosed_le continuous_const continuous_fst).inter (isClosed_le a continuous_const)))

/-- The representation `x ∈ S ↔ ∃ y z, (x,y,z) ∈ M` with `d = 3`, `p = 3`. -/
theorem S_rep (x : ℝ × ℝ) :
    x ∈ S ↔ ∃ y : R 3, ∃ z : Fin 3 → ℤ, (x, y, fun i => (z i:ℝ)) ∈ M := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h0, h1⟩
    refine ⟨![0, 0, Real.sqrt 2 * x.1], ![a, b, 0], ?_⟩
    rw [mem_M_iff]
    simp only [v0, v1, v2, Int.cast_zero]
    obtain ⟨l, r⟩ := abs_le.mp h1
    refine ⟨?_, by rw [ha]; exact h0, le_rfl, by norm_num, le_rfl, le_rfl, by rw [ha], ?_,
      by norm_num⟩
    · ext
      · exact ha.symm
      · exact hb.symm
    · rw [hb]; nlinarith
  · rintro ⟨y, z, h⟩
    rw [mem_M_iff] at h
    obtain ⟨hx, hz0, hz2, hz2', hy0, hy1, hy2, hq, hr⟩ := h
    have z2 : z 2 = 0 := by
      have u : (z 2:ℝ) < 1 := by linarith
      have v : z 2 < 1 := by exact_mod_cast u
      have w : 0 ≤ z 2 := by exact_mod_cast hz2
      omega
    rw [z2, Int.cast_zero, mul_zero] at hr
    have y00 : y 0 = 0 := by nlinarith
    rw [y00, add_zero, hy2] at hq
    rw [hx]
    refine ⟨⟨z 0, rfl⟩, ⟨z 1, rfl⟩, hz0, ?_⟩
    show |(z 1:ℝ) - Real.sqrt 2 * (z 0:ℝ)| ≤ 1
    rw [abs_le]
    constructor <;> nlinarith

/-- Proposition 1.2 (ii): every convex subset of `S` is a singleton (or empty). -/
theorem convex_subsingleton (U : Set (ℝ × ℝ)) (cv : Convex ℝ U) (sub : U ⊆ S) :
    U.Subsingleton := by
  intro x hx y hy
  have a := Examples.coord_const cv Prod.fst (fun _ _ _ _ => rfl) (fun _ h => (sub h).1) hx hy
  have b := Examples.coord_const cv Prod.snd (fun _ _ _ _ => rfl)
    (fun _ h => (sub h).2.1) hx hy
  exact Prod.ext a b

lemma int_mul_sqrt_two {j k : ℤ} (h : (k:ℝ) = Real.sqrt 2 * j) : j = 0 := by
  by_contra hj
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  apply irrational_sqrt_two
  refine ⟨(k:ℚ) / j, ?_⟩
  push_cast
  rw [div_eq_iff hj', h]

/-- No nonempty subset of `S` is periodic. -/
lemma no_period {x v : ℝ × ℝ} (hx : x ∈ S) (hv : v ≠ 0)
    (h : ∀ n : ℕ, x + (n:ℝ) • v ∈ S) : False := by
  have h1 := h 1
  simp only [Nat.cast_one, one_smul] at h1
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, _, hc⟩ := hx
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, _, _⟩ := h1
  simp only [Prod.fst_add, Prod.snd_add] at ha' hb'
  have v1 : v.1 = ((a' - a : ℤ):ℝ) := by push_cast; rw [ha', ha]; ring
  have v2 : v.2 = ((b' - b : ℤ):ℝ) := by push_cast; rw [hb', hb]; ring
  set κ := v.2 - Real.sqrt 2 * v.1 with hκ
  have line (n : ℕ) : |(x.2 - Real.sqrt 2 * x.1) + n * κ| ≤ 1 := by
    have k := (h n).2.2.2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k
    have e : x.2 + n * v.2 - Real.sqrt 2 * (x.1 + n * v.1) =
        (x.2 - Real.sqrt 2 * x.1) + n * κ := by rw [hκ]; ring
    rwa [e] at k
  have κ0 : κ = 0 := by
    by_contra hne
    have pos : 0 < |κ| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / |κ|)
    have big : 2 < n * |κ| := by rwa [div_lt_iff₀ pos] at hn
    have k := line n
    have t := abs_add_le ((x.2 - Real.sqrt 2 * x.1) + n * κ) (-(x.2 - Real.sqrt 2 * x.1))
    have e : (x.2 - Real.sqrt 2 * x.1) + n * κ + -(x.2 - Real.sqrt 2 * x.1) = n * κ := by ring
    rw [e, abs_mul, Nat.abs_cast, abs_neg] at t
    linarith
  rw [hκ, v1, v2, sub_eq_zero] at κ0
  have j0 := int_mul_sqrt_two κ0
  rw [j0, Int.cast_zero, mul_zero] at κ0
  have k0 : b' - b = 0 := by exact_mod_cast κ0
  apply hv
  ext
  · rw [v1, j0]; simp
  · rw [v2, k0]; simp

/-- `S` is unbounded: `(n, ⌊√2 n⌋) ∈ S` for every natural `n`. -/
lemma far (B : ℝ) : ∃ x ∈ S, B < ‖x‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨((n:ℝ), ((⌊Real.sqrt 2 * n⌋ : ℤ):ℝ)), ⟨⟨n, by simp⟩, ⟨_, rfl⟩, by positivity, ?_⟩, ?_⟩
  · show |((⌊Real.sqrt 2 * n⌋ : ℤ):ℝ) - Real.sqrt 2 * n| ≤ 1
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (Real.sqrt 2 * n)]
    · linarith [Int.floor_le (Real.sqrt 2 * n)]
  · refine lt_of_lt_of_le hn ?_
    simp

/-- Proposition 1.2 (iii): `𝒟(S)` fails. -/
theorem not_conclusion : ¬ conclusion S := by
  rintro ⟨C, P, cfin, _, hC, hP, eq⟩
  have empty : ∀ U ∈ P, ∀ x ∈ U, False := by
    intro U hU x hx
    obtain ⟨_, v, hv, per⟩ := hP U hU
    have sub : U ⊆ S := by rw [eq]; exact fun y hy => Or.inr ⟨U, hU, hy⟩
    exact no_period (sub hx) hv (fun n => sub (per x hx n))
  have comp : IsCompact (⋃₀ C) := cfin.isCompact_sUnion (fun U hU => (hC U hU).1)
  obtain ⟨B, hB⟩ := comp.isBounded.exists_norm_le
  obtain ⟨x, hx, big⟩ := far B
  rw [eq] at hx
  rcases hx with hx | ⟨U, hU, hx⟩
  · exact (hB x hx).not_gt big
  · exact empty U hU x hx

/-- The given representation is NOT rational in the sense of LVZ Definition 5.1:
    the identity map already fails the unclosed-cone test. -/
theorem not_indexTest : ¬ indexTest I := by
  intro h
  rcases (Paper.index_iff I).mp h (Fin 3) id Recession.qa_id with hb | ⟨r, hr, hm⟩
  · rw [Set.image_id] at hb
    obtain ⟨C, hC⟩ := hb
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have mem : (![(n:ℝ), 0, 1/2] : R 3) ∈ I := by
      rw [I_eq]; left
      simp only [Set.mem_ofPred_eq, v0, v2]
      norm_num
    have := hC _ mem 0
    rw [v0, abs_of_nonneg (by positivity)] at this
    linarith
  · rw [Set.image_id] at hm
    have z0 : (0 : R 3) ∈ I := by
      rw [I_eq]; right
      simp
    have mv (t : ℝ) (ht : 0 ≤ t) := hm 0 z0 t ht
    simp only [zero_add] at mv
    have r2 : r 2 = 0 := by
      have k := I_sub (mv 1 zero_le_one)
      simp only [one_smul, Recession.emb] at k
      have u : r 2 < 1 := by exact_mod_cast (show (r 2:ℝ) < 1 by linarith [k.2.2])
      have w : 0 ≤ r 2 := by exact_mod_cast k.2.1
      omega
    have line (t : ℝ) (ht : 0 ≤ t) : t * |(r 1:ℝ) - Real.sqrt 2 * r 0| ≤ 1 := by
      have k := mv t ht
      rw [I_eq] at k
      simp only [Recession.emb, Set.mem_union, Set.mem_ofPred_eq, Pi.smul_apply,
        smul_eq_mul, r2, Int.cast_zero, mul_zero, lt_irrefl, false_and, and_false,
        false_or] at k
      have e : t * (r 1:ℝ) - Real.sqrt 2 * (t * r 0) = t * ((r 1:ℝ) - Real.sqrt 2 * r 0) := by
        ring
      rw [e, abs_mul, abs_of_nonneg ht] at k
      exact k.2.2
    have κ0 : (r 1:ℝ) - Real.sqrt 2 * r 0 = 0 := by
      by_contra hne
      have pos : 0 < |(r 1:ℝ) - Real.sqrt 2 * r 0| := abs_pos.mpr hne
      have := line (2 / |(r 1:ℝ) - Real.sqrt 2 * r 0|) (by positivity)
      rw [div_mul_cancel₀ _ pos.ne'] at this
      linarith
    rw [sub_eq_zero] at κ0
    have j0 := int_mul_sqrt_two κ0
    rw [j0, Int.cast_zero, mul_zero] at κ0
    have k0 : r 1 = 0 := by exact_mod_cast κ0
    apply hr
    funext i
    fin_cases i
    · exact j0
    · exact k0
    · exact r2

/-- Consequently `S` has no closed rational MICP representation at all
    (LVZ Theorem 5.1 with uniform diameter bound `0`, here via `Paper.answer`). -/
theorem not_representable : ¬ representable S := by
  intro hrep
  have hans := (Paper.answer (fun _ => 0) (fun _ _ => le_rfl)).mpr
    ⟨fun n => n, tendsto_natCast_atTop_atTop, by simp⟩
  apply not_conclusion
  refine hans (ℝ × ℝ) S S_closed hrep ⟨0, ?_⟩
  intro r _ U cv sub x hx y hy
  have := convex_subsingleton U cv (fun z hz => (sub hz).1) hx hy
  rw [this, dist_self]

/-- **Proposition 1.2** of Paper 1B, with the manuscript's `M` (`d = 3`, `p = 3`).
    Besides (i)–(iii) it records that the same `I` fails the unclosed-cone test
    and that `S` has no closed rational MICP representation. -/
theorem proposition_1_2 :
    ∃ S : Set (ℝ × ℝ), IsClosed S ∧
      ∃ M : Set ((ℝ × ℝ) × R 3 × R 3), IsClosed M ∧ Convex ℝ M ∧
        (∀ x, x ∈ S ↔ ∃ y : R 3, ∃ z : Fin 3 → ℤ, (x, y, fun i => (z i:ℝ)) ∈ M) ∧
        closedIndexTest {z | ∃ x y, (x, y, z) ∈ M} ∧
        (∀ U : Set (ℝ × ℝ), Convex ℝ U → U ⊆ S → U.Subsingleton) ∧
        ¬ conclusion S ∧
        ¬ indexTest {z | ∃ x y, (x, y, z) ∈ M} ∧ ¬ representable S :=
  ⟨S, S_closed, M, M_closed, M_convex, S_rep, closed_test, convex_subsingleton,
    not_conclusion, not_indexTest, not_representable⟩

end
end Paper1B

#print axioms Paper1B.rot_cone
#print axioms Paper1B.M_closed
#print axioms Paper1B.M_convex
#print axioms Paper1B.I_eq
#print axioms Paper1B.box_sub_closure
#print axioms Paper1B.closure_I
#print axioms Paper1B.column_recession
#print axioms Paper1B.closed_test
#print axioms Paper1B.S_closed
#print axioms Paper1B.S_rep
#print axioms Paper1B.convex_subsingleton
#print axioms Paper1B.int_mul_sqrt_two
#print axioms Paper1B.no_period
#print axioms Paper1B.far
#print axioms Paper1B.not_conclusion
#print axioms Paper1B.not_indexTest
#print axioms Paper1B.not_representable
#print axioms Paper1B.proposition_1_2
