module

public import FiniteCriteriaV2
public import Mathlib.Analysis.Convex.Basic

@[expose] public section


set_option autoImplicit false

namespace Stair

variable {t : ℕ → ℝ} {h : ℝ}

/-- Projection bridge: projecting out a continuous auxiliary vector space F preserves convexity. -/
theorem no_micp_representation_wide (s : Scale t) (hp : 0 < h) (hlt : h < 1) (d : ℕ)
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Set (((ℝ × ℝ) × (Fin d → ℝ)) × F)) (cv : Convex ℝ K) :
    ¬ (∀ x y : ℝ, Inside t h x y ↔
      ∃ z : Fin d → ℤ, ∃ w : F, (((x, y), fun r => (z r : ℝ)), w) ∈ K) := by
  intro hrep
  apply no_micp_representation s hp hlt d
  refine ⟨{p | ∃ w : F, (p, w) ∈ K}, ?_, ?_⟩
  · rintro u v ⟨wu, hu⟩ ⟨wv, hv⟩ a ha0 ha1
    refine ⟨a • wu + (1 - a) • wv, ?_⟩
    have := cv hu hv ha0 (sub_nonneg.mpr ha1) (by ring)
    convert this using 1
  · intro x y
    rw [hrep x y]
    exact ⟨fun ⟨z, w, hw⟩ => ⟨z, w, hw⟩, fun ⟨z, w, hw⟩ => ⟨z, w, hw⟩⟩

end Stair

#print axioms Stair.no_micp_representation_wide
