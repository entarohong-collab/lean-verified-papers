module

public import SlowColors.SlowColors
public import SlowColors.MICPLemmaL

@[expose] public section


/-!
# Corollary of Paper 1A, §7: `T_slow` has no MICP representation, for any number `d` of
integer variables

The proof is the manuscript's: apply Lemma L (`LemmaL.lemmaL`) to the integer witnesses of the
tips with radii `loss i / 2`, lift the resulting convex combination into the convex set, and
contradict the window lemma `SlowColors.window`.

`SlowColors.lean` (frozen package, unchanged copy) provides `T`, `tip`, `window` and
`Realizes` (already stated for every `d` and every real auxiliary space `F`);
`MICPLemmaL.lean` provides Lemma L.
-/

set_option autoImplicit false

open Set

namespace SlowColors

/-- The representation notion of `Stair.MICPRepresentable` (`FiniteCriteriaV2.lean`), with the
    planar set `T` in place of `Inside t h`. -/
def MICPRepresentable (d : ℕ) : Prop :=
  ∃ C : Set ((ℝ × ℝ) × (Fin d → ℝ)),
    (∀ u v, u ∈ C → v ∈ C → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ((a * u.1.1 + (1 - a) * v.1.1, a * u.1.2 + (1 - a) * v.1.2),
        fun r => a * u.2 r + (1 - a) * v.2 r) ∈ C) ∧
    (∀ x y : ℝ, (x, y) ∈ T ↔ ∃ z : Fin d → ℤ, ((x, y), fun r => (z r : ℝ)) ∈ C)

/-- Convex combinations of later tips have nonnegative abscissa and lie below `h (i+1)`. -/
lemma tips_below (i : ℕ) :
    convexHull ℝ (tip '' Ioi i) ⊆ {q : Plane | 0 ≤ q.1 ∧ q.2 ≤ h (i + 1)} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨(t_pos k).le, h_anti (Nat.succ_le_of_lt hk)⟩
  · intro p hp q hq a b ha hb hab
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    have e : b = 1 - a := by linarith
    subst e
    refine ⟨?_, ?_⟩
    · show 0 ≤ a * p.1 + (1 - a) * q.1
      positivity
    · show a * p.2 + (1 - a) * q.2 ≤ h (i + 1)
      nlinarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 hb]

/-- **Corollary.** No convex set `K` (closed or not, with any real auxiliary space `F`)
    represents `T` with `d` integer variables, for any `d`. -/
theorem no_integer_lift (d : ℕ) {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × (Fin d → ℝ)) × F)) (cv : Convex ℝ K) : ¬ Realizes K T := by
  intro rep
  choose Z Y hmem using fun i => (rep (tip i)).mp (tip_in i)
  obtain ⟨i, p, hp, s, hs0, hs1, w, hw⟩ :=
    LemmaL.lemmaL d Z (fun i => loss i / 2) (fun i => by have := loss_pos i; positivity)
  let Q : ℕ → (Plane × (Fin d → ℝ)) × F := fun k => ((tip k, LemmaL.cast (Z k)), Y k)
  have hQ : ∀ k, Q k ∈ K := fun k => hmem k
  let πz : ((Plane × (Fin d → ℝ)) × F) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.snd ℝ Plane (Fin d → ℝ) ∘ₗ LinearMap.fst ℝ (Plane × (Fin d → ℝ)) F
  let πp : ((Plane × (Fin d → ℝ)) × F) →ₗ[ℝ] Plane :=
    LinearMap.fst ℝ Plane (Fin d → ℝ) ∘ₗ LinearMap.fst ℝ (Plane × (Fin d → ℝ)) F
  have himg : πz '' (Q '' Ioi i) = (fun k => LemmaL.cast (Z k)) '' Ioi i := by
    rw [Set.image_image]; rfl
  have hp' : p ∈ πz '' convexHull ℝ (Q '' Ioi i) := by
    rw [LinearMap.image_convexHull, himg]; exact hp
  obtain ⟨q, hq, hqp⟩ := hp'
  have hqK : q ∈ K :=
    (cv.convexHull_subset_iff.mpr (by rintro _ ⟨k, -, rfl⟩; exact hQ k)) hq
  have hq' : πp q ∈ convexHull ℝ (tip '' Ioi i) := by
    have h0 : πp q ∈ πp '' convexHull ℝ (Q '' Ioi i) := ⟨q, hq, rfl⟩
    rw [LinearMap.image_convexHull, Set.image_image] at h0
    exact h0
  obtain ⟨hq1, hq2⟩ := tips_below i hq'
  have hs1' : s ≤ 1 := by
    have h1 : s ≤ loss i / 2 := hs1
    have h2 := loss_bound i
    linarith
  have hX : (1 - s) • Q i + s • q ∈ K := cv (hQ i) hqK (by linarith) hs0.le (by ring)
  have hz : πz ((1 - s) • Q i + s • q) = LemmaL.cast w := by
    rw [map_add, map_smul, map_smul, hqp, hw]
    show (1 - s) • LemmaL.cast (Z i) + s • p = LemmaL.cast (Z i) + s • (p - LemmaL.cast (Z i))
    module
  have hin : πp ((1 - s) • Q i + s • q) ∈ T := by
    apply (rep _).mpr
    refine ⟨w, ((1 - s) • Q i + s • q).2, ?_⟩
    have e : ((πp ((1 - s) • Q i + s • q), fun r => (w r : ℝ)), ((1 - s) • Q i + s • q).2) =
        (1 - s) • Q i + s • q := Prod.ext (Prod.ext rfl hz.symm) rfl
    rw [e]; exact hX
  have e2 : πp ((1 - s) • Q i + s • q) = (1 - s) • tip i + s • πp q := by
    rw [map_add, map_smul, map_smul]; rfl
  have hlow : (πp q).2 < h i := lt_of_le_of_lt hq2 (h_strict (Nat.lt_succ_self i))
  exact window hq1 hlow hs0 hs1 (e2 ▸ hin)

/-- **Corollary**, in the representation format of `FiniteCriteriaV2`: for every `d`,
    `T` is not `MICPRepresentable`. -/
theorem no_micp_representation (d : ℕ) : ¬ MICPRepresentable d := by
  rintro ⟨C, hconv, hrep⟩
  let K : Set ((Plane × (Fin d → ℝ)) × Unit) := {p | p.1 ∈ C}
  have cv : Convex ℝ K := by
    intro u hu v hv a b ha hb hab
    have e : b = 1 - a := by linarith
    subst e
    have hm := hconv u.1 v.1 hu hv a ha (by linarith)
    have e2 : (a • u + (1 - a) • v).1 =
        ((a * u.1.1.1 + (1 - a) * v.1.1.1, a * u.1.1.2 + (1 - a) * v.1.1.2),
          fun r => a * u.1.2 r + (1 - a) * v.1.2 r) := rfl
    show (a • u + (1 - a) • v).1 ∈ C
    rw [e2]; exact hm
  have rep : Realizes K T := by
    intro x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := (hrep x.1 x.2).mp hx
      exact ⟨z, (), hz⟩
    · rintro ⟨z, y, hz⟩
      exact (hrep x.1 x.2).mpr ⟨z, hz⟩
  exact no_integer_lift d K cv rep

/-- Summary (Theorem 5 of Paper 1A together with the corollary): one compact star-shaped
    planar set passes the residue test `R(X,d)` for every `d ≥ 1`, yet no convex lift with any
    number `d` of integer variables represents it. -/
theorem residue_test_insufficient_all_d : ∃ X : Set Plane,
    IsCompact X ∧ StarConvex ℝ (0,1) X ∧ (∀ d, 1 ≤ d → ResidueTest X d) ∧
    (∀ (d : ℕ) (F : Type) [AddCommGroup F] [Module ℝ F] (K : Set ((Plane × (Fin d → ℝ)) × F)),
      Convex ℝ K → ¬ Realizes K X) ∧
    (∀ d : ℕ, ¬ MICPRepresentable d) :=
  ⟨T, compact, star, passes, fun d _ _ _ K cv => no_integer_lift d K cv,
    no_micp_representation⟩

end SlowColors

#print axioms SlowColors.no_integer_lift
#print axioms SlowColors.no_micp_representation
#print axioms SlowColors.residue_test_insufficient_all_d
