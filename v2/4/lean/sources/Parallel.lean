/-
  Parallel.lean
  Averkov-Hojny-Schymura (Math. Program. 2023) Conjecture 10:
  1. Elementary Fourier-Motzkin Asymptotic Recession Theorem (`fm_asymptotic_recession`)
  2. Exact 2D Lattice-Convex Interior-Row Lemma (`interior_row_exists_on_z1`)
  3. Case 6a: Explicit 4-Facet Global Relaxation for Every Lattice-Convex Prism in Z x Delta_2
  4. Case 6b (Crown Theorem): Parallel-Line Local-to-Global Theorem for Width-1 Type-(2,1) Sets
-/
module

public import Defs

@[expose] public section


namespace AHSC10

/-! ### Section 1: Elementary Fourier-Motzkin Asymptotic Recession Lemma -/

def dotFin {D : ℕ} (a v : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, a i * v i

lemma dotFin_eq_head_add_tail {D : ℕ} (a v : Fin (D + 1) → ℝ) :
    dotFin a v = a 0 * v 0 + dotFin (fun i => a i.succ) (fun i => v i.succ) := by
  simp [dotFin, Fin.sum_univ_succ]

lemma dotFin_add_div {D : ℕ} (a b v : Fin D → ℝ) (c d : ℝ) :
    dotFin (fun i => a i / c + b i / d) v = dotFin a v / c + dotFin b v / d := by
  simp only [dotFin, add_mul, Finset.sum_add_distrib, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

private lemma exists_between_lists (lows highs : List ℝ)
    (h : ∀ l ∈ lows, ∀ u ∈ highs, l ≤ u) :
    ∃ y : ℝ, (∀ l ∈ lows, l ≤ y) ∧ (∀ u ∈ highs, y ≤ u) := by
  induction lows with
  | nil =>
    clear h
    induction highs with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons u us ih =>
      rcases ih with ⟨y, _, hyu⟩
      refine ⟨min u y, by simp, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hyu x hx)
  | cons l ls ih =>
    have h_ls : ∀ l' ∈ ls, ∀ u ∈ highs, l' ≤ u :=
      fun l' hl' u hu => h l' (List.mem_cons_of_mem _ hl') u hu
    rcases ih h_ls with ⟨y, hyl, hyu⟩
    by_cases hls : ls = []
    · subst hls
      refine ⟨l, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact le_rfl
      · intro u hu; exact h l (List.mem_cons_self ..) u hu
    · refine ⟨max l y, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact le_trans (hyl x hx) (le_max_right _ _)
      · intro u hu
        exact max_le (h l (List.mem_cons_self ..) u hu) (hyu u hu)

/-- Weighted Fourier-Motzkin asymptotic recession theorem. -/
theorem fm_recession_weighted :
    ∀ (D : ℕ)
      (L1 : List ((Fin D → ℝ) × ℝ))
      (L2 : List ((Fin D → ℝ) × ℝ × ℝ)),
      (∀ p ∈ L2, 0 < p.2.2) →
      (∀ M : ℝ, ∃ v : Fin D → ℝ,
        (∀ p ∈ L1, p.2 ≤ dotFin p.1 v) ∧
        (∀ p ∈ L2, p.2.2 * M + p.2.1 ≤ dotFin p.1 v)) →
      ∃ w : Fin D → ℝ,
        (∀ p ∈ L1, 0 ≤ dotFin p.1 w) ∧
        (∀ p ∈ L2, p.2.2 ≤ dotFin p.1 w)
  | 0, L1, L2, hμ, hfeas => by
    cases L2 with
    | nil =>
      refine ⟨Fin.elim0, fun p _ => ?_, by simp⟩
      simp [dotFin]
    | cons p ps =>
      have hpμ : 0 < p.2.2 := hμ p (List.mem_cons_self ..)
      rcases hfeas ((1 - p.2.1) / p.2.2) with ⟨v, _, hv2⟩
      have h1 := hv2 p (List.mem_cons_self ..)
      have hdot : dotFin p.1 v = 0 := by simp [dotFin]
      rw [hdot] at h1
      have hmul : p.2.2 * ((1 - p.2.1) / p.2.2) = 1 - p.2.1 :=
        mul_div_cancel₀ _ (ne_of_gt hpμ)
      linarith
  | D + 1, L1, L2, hμ, hfeas => by
    classical
    let tail : (Fin (D + 1) → ℝ) → (Fin D → ℝ) := fun a i => a i.succ
    let Z1 := L1.filter (fun p => decide (p.1 0 = 0))
    let P1 := L1.filter (fun p => decide (0 < p.1 0))
    let N1 := L1.filter (fun p => decide (p.1 0 < 0))
    let Z2 := L2.filter (fun p => decide (p.1 0 = 0))
    let P2 := L2.filter (fun p => decide (0 < p.1 0))
    let N2 := L2.filter (fun p => decide (p.1 0 < 0))
    let L1_Z : List ((Fin D → ℝ) × ℝ) := Z1.map fun p => (tail p.1, p.2)
    let L1_PN : List ((Fin D → ℝ) × ℝ) :=
      P1.flatMap fun p => N1.map fun q =>
        ((fun i => tail p.1 i / p.1 0 + tail q.1 i / (-q.1 0)),
         p.2 / p.1 0 + q.2 / (-q.1 0))
    let L1' := L1_Z ++ L1_PN
    let L2_Z : List ((Fin D → ℝ) × ℝ × ℝ) := Z2.map fun p => (tail p.1, p.2.1, p.2.2)
    let L2_P2N1 : List ((Fin D → ℝ) × ℝ × ℝ) :=
      P2.flatMap fun p => N1.map fun q =>
        ((fun i => tail p.1 i / p.1 0 + tail q.1 i / (-q.1 0)),
         p.2.1 / p.1 0 + q.2 / (-q.1 0),
         p.2.2 / p.1 0)
    let L2_P1N2 : List ((Fin D → ℝ) × ℝ × ℝ) :=
      P1.flatMap fun p => N2.map fun q =>
        ((fun i => tail p.1 i / p.1 0 + tail q.1 i / (-q.1 0)),
         p.2 / p.1 0 + q.2.1 / (-q.1 0),
         q.2.2 / (-q.1 0))
    let L2_P2N2 : List ((Fin D → ℝ) × ℝ × ℝ) :=
      P2.flatMap fun p => N2.map fun q =>
        ((fun i => tail p.1 i / p.1 0 + tail q.1 i / (-q.1 0)),
         p.2.1 / p.1 0 + q.2.1 / (-q.1 0),
         p.2.2 / p.1 0 + q.2.2 / (-q.1 0))
    let L2' := L2_Z ++ L2_P2N1 ++ L2_P1N2 ++ L2_P2N2
    have hμ' : ∀ r ∈ L2', 0 < r.2.2 := by
      intro r hr
      simp only [L2', L2_Z, L2_P2N1, L2_P1N2, L2_P2N2, List.mem_append, List.mem_map,
        List.mem_flatMap, Z2, P2, N1, P1, N2, List.mem_filter, decide_eq_true_eq] at hr
      rcases hr with (((⟨p, ⟨hpL, _⟩, rfl⟩ | ⟨p, ⟨hpL, hp0⟩, q, _, rfl⟩) |
        ⟨p, _, q, ⟨hqL, hq0⟩, rfl⟩) | ⟨p, ⟨hpL, hp0⟩, q, ⟨hqL, hq0⟩, rfl⟩)
      · exact hμ p hpL
      · exact div_pos (hμ p hpL) hp0
      · exact div_pos (hμ q hqL) (neg_pos.mpr hq0)
      · exact add_pos (div_pos (hμ p hpL) hp0) (div_pos (hμ q hqL) (neg_pos.mpr hq0))
    have hfeas' : ∀ M : ℝ, ∃ v' : Fin D → ℝ,
        (∀ r ∈ L1', r.2 ≤ dotFin r.1 v') ∧
        (∀ r ∈ L2', r.2.2 * M + r.2.1 ≤ dotFin r.1 v') := by
      intro M
      rcases hfeas M with ⟨v, hv1, hv2⟩
      refine ⟨tail v, ?_, ?_⟩
      · intro r hr
        simp only [L1', L1_Z, L1_PN, List.mem_append, List.mem_map, List.mem_flatMap,
          Z1, P1, N1, List.mem_filter, decide_eq_true_eq] at hr
        rcases hr with ⟨p, ⟨hpL, hp0⟩, rfl⟩ | ⟨p, ⟨hpL, hp0⟩, q, ⟨hqL, hq0⟩, rfl⟩
        · have h1 := hv1 p hpL
          rw [dotFin_eq_head_add_tail, hp0, zero_mul, zero_add] at h1
          exact h1
        · have hp := hv1 p hpL
          have hq := hv1 q hqL
          rw [dotFin_eq_head_add_tail] at hp hq
          have hlo : (p.2 - dotFin (tail p.1) (tail v)) / p.1 0 ≤ v 0 := by
            rw [div_le_iff₀ hp0]; linarith
          have hhi : v 0 ≤ (dotFin (tail q.1) (tail v) - q.2) / (-q.1 0) := by
            rw [le_div_iff₀ (neg_pos.mpr hq0)]; linarith
          have hcomb := le_trans hlo hhi
          rw [dotFin_add_div]
          have hsub1 : (p.2 - dotFin (tail p.1) (tail v)) / p.1 0 =
              p.2 / p.1 0 - dotFin (tail p.1) (tail v) / p.1 0 := sub_div _ _ _
          have hsub2 : (dotFin (tail q.1) (tail v) - q.2) / (-q.1 0) =
              dotFin (tail q.1) (tail v) / (-q.1 0) - q.2 / (-q.1 0) := sub_div _ _ _
          linarith
      · intro r hr
        simp only [L2', L2_Z, L2_P2N1, L2_P1N2, L2_P2N2, List.mem_append, List.mem_map,
          List.mem_flatMap, Z2, P2, N1, P1, N2, List.mem_filter, decide_eq_true_eq] at hr
        rcases hr with (((⟨p, ⟨hpL, hp0⟩, rfl⟩ | ⟨p, ⟨hpL, hp0⟩, q, ⟨hqL, hq0⟩, rfl⟩) |
          ⟨p, ⟨hpL, hp0⟩, q, ⟨hqL, hq0⟩, rfl⟩) | ⟨p, ⟨hpL, hp0⟩, q, ⟨hqL, hq0⟩, rfl⟩)
        · have h1 := hv2 p hpL
          rw [dotFin_eq_head_add_tail, hp0, zero_mul, zero_add] at h1
          exact h1
        · have hp := hv2 p hpL
          have hq := hv1 q hqL
          rw [dotFin_eq_head_add_tail] at hp hq
          have hlo : (p.2.2 * M + p.2.1 - dotFin (tail p.1) (tail v)) / p.1 0 ≤ v 0 := by
            rw [div_le_iff₀ hp0]; linarith
          have hhi : v 0 ≤ (dotFin (tail q.1) (tail v) - q.2) / (-q.1 0) := by
            rw [le_div_iff₀ (neg_pos.mpr hq0)]; linarith
          have hcomb := le_trans hlo hhi
          rw [dotFin_add_div]
          have h1 : (p.2.2 * M + p.2.1 - dotFin (tail p.1) (tail v)) / p.1 0 =
              p.2.2 / p.1 0 * M + p.2.1 / p.1 0 - dotFin (tail p.1) (tail v) / p.1 0 := by ring
          have h2 : (dotFin (tail q.1) (tail v) - q.2) / (-q.1 0) =
              dotFin (tail q.1) (tail v) / (-q.1 0) - q.2 / (-q.1 0) := sub_div _ _ _
          linarith
        · have hp := hv1 p hpL
          have hq := hv2 q hqL
          rw [dotFin_eq_head_add_tail] at hp hq
          have hlo : (p.2 - dotFin (tail p.1) (tail v)) / p.1 0 ≤ v 0 := by
            rw [div_le_iff₀ hp0]; linarith
          have hhi : v 0 ≤ (dotFin (tail q.1) (tail v) - q.2.2 * M - q.2.1) / (-q.1 0) := by
            rw [le_div_iff₀ (neg_pos.mpr hq0)]; linarith
          have hcomb := le_trans hlo hhi
          rw [dotFin_add_div]
          have h1 : (p.2 - dotFin (tail p.1) (tail v)) / p.1 0 =
              p.2 / p.1 0 - dotFin (tail p.1) (tail v) / p.1 0 := sub_div _ _ _
          have h2 : (dotFin (tail q.1) (tail v) - q.2.2 * M - q.2.1) / (-q.1 0) =
              dotFin (tail q.1) (tail v) / (-q.1 0) - q.2.2 / (-q.1 0) * M -
                q.2.1 / (-q.1 0) := by ring
          linarith
        · have hp := hv2 p hpL
          have hq := hv2 q hqL
          rw [dotFin_eq_head_add_tail] at hp hq
          have hlo : (p.2.2 * M + p.2.1 - dotFin (tail p.1) (tail v)) / p.1 0 ≤ v 0 := by
            rw [div_le_iff₀ hp0]; linarith
          have hhi : v 0 ≤ (dotFin (tail q.1) (tail v) - q.2.2 * M - q.2.1) / (-q.1 0) := by
            rw [le_div_iff₀ (neg_pos.mpr hq0)]; linarith
          have hcomb := le_trans hlo hhi
          rw [dotFin_add_div]
          have h1 : (p.2.2 * M + p.2.1 - dotFin (tail p.1) (tail v)) / p.1 0 =
              p.2.2 / p.1 0 * M + p.2.1 / p.1 0 - dotFin (tail p.1) (tail v) / p.1 0 := by ring
          have h2 : (dotFin (tail q.1) (tail v) - q.2.2 * M - q.2.1) / (-q.1 0) =
              dotFin (tail q.1) (tail v) / (-q.1 0) - q.2.2 / (-q.1 0) * M -
                q.2.1 / (-q.1 0) := by ring
          linarith
    rcases fm_recession_weighted D L1' L2' hμ' hfeas' with ⟨w', hw'1, hw'2⟩
    let lows : List ℝ :=
      (P1.map fun p => - dotFin (tail p.1) w' / p.1 0) ++
      (P2.map fun p => (p.2.2 - dotFin (tail p.1) w') / p.1 0)
    let highs : List ℝ :=
      (N1.map fun q => dotFin (tail q.1) w' / (-q.1 0)) ++
      (N2.map fun q => (dotFin (tail q.1) w' - q.2.2) / (-q.1 0))
    have hlu : ∀ l ∈ lows, ∀ u ∈ highs, l ≤ u := by
      intro l hl u hu
      simp only [lows, highs, List.mem_append, List.mem_map] at hl hu
      rcases hl with ⟨p, hpP, rfl⟩ | ⟨p, hpP, rfl⟩ <;>
        rcases hu with ⟨q, hqN, rfl⟩ | ⟨q, hqN, rfl⟩
      · have hmem : ((fun i => tail p.1 i / p.1 0 + tail q.1 i / (-q.1 0)),
            p.2 / p.1 0 + q.2 / (-q.1 0)) ∈ L1' := by
          simp only [L1', L1_PN, List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨p, hpP, q, hqN, rfl⟩
        have h0 := hw'1 _ hmem
        rw [dotFin_add_div] at h0
        linarith [neg_div (p.1 0) (dotFin (tail p.1) w')]
      · have hmem : ((fun i => tail p.1 i / p.1 0 + tail q.1 i / (-q.1 0)),
            p.2 / p.1 0 + q.2.1 / (-q.1 0), q.2.2 / (-q.1 0)) ∈ L2' := by
          simp only [L2', L2_P1N2, List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inl (Or.inr ⟨p, hpP, q, hqN, rfl⟩)
        have h0 := hw'2 _ hmem
        rw [dotFin_add_div] at h0
        have h1 : (dotFin (tail q.1) w' - q.2.2) / (-q.1 0) =
            dotFin (tail q.1) w' / (-q.1 0) - q.2.2 / (-q.1 0) := sub_div _ _ _
        linarith [neg_div (p.1 0) (dotFin (tail p.1) w')]
      · have hmem : ((fun i => tail p.1 i / p.1 0 + tail q.1 i / (-q.1 0)),
            p.2.1 / p.1 0 + q.2 / (-q.1 0), p.2.2 / p.1 0) ∈ L2' := by
          simp only [L2', L2_P2N1, List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inl (Or.inl (Or.inr ⟨p, hpP, q, hqN, rfl⟩))
        have h0 := hw'2 _ hmem
        rw [dotFin_add_div] at h0
        have h1 : (p.2.2 - dotFin (tail p.1) w') / p.1 0 =
            p.2.2 / p.1 0 - dotFin (tail p.1) w' / p.1 0 := sub_div _ _ _
        linarith
      · have hmem : ((fun i => tail p.1 i / p.1 0 + tail q.1 i / (-q.1 0)),
            p.2.1 / p.1 0 + q.2.1 / (-q.1 0),
            p.2.2 / p.1 0 + q.2.2 / (-q.1 0)) ∈ L2' := by
          simp only [L2', L2_P2N2, List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨p, hpP, q, hqN, rfl⟩
        have h0 := hw'2 _ hmem
        rw [dotFin_add_div] at h0
        have h1 : (p.2.2 - dotFin (tail p.1) w') / p.1 0 =
            p.2.2 / p.1 0 - dotFin (tail p.1) w' / p.1 0 := sub_div _ _ _
        have h2 : (dotFin (tail q.1) w' - q.2.2) / (-q.1 0) =
            dotFin (tail q.1) w' / (-q.1 0) - q.2.2 / (-q.1 0) := sub_div _ _ _
        linarith
    rcases exists_between_lists lows highs hlu with ⟨y, hyl, hyu⟩
    refine ⟨Fin.cons y w', ?_, ?_⟩
    · intro p hpL
      rw [dotFin_eq_head_add_tail]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rcases lt_trichotomy (p.1 0) 0 with hlt | heq | hgt
      · have hpN : p ∈ N1 := by simp [N1, hpL, hlt]
        have hu : y ≤ dotFin (tail p.1) w' / (-p.1 0) :=
          hyu _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hpN, rfl⟩))
        rw [le_div_iff₀ (neg_pos.mpr hlt)] at hu
        linarith
      · have hpZ : p ∈ Z1 := by simp [Z1, hpL, heq]
        have hmem : (tail p.1, p.2) ∈ L1' :=
          List.mem_append_left _ (List.mem_map.mpr ⟨p, hpZ, rfl⟩)
        have h0 := hw'1 _ hmem
        rw [heq, zero_mul, zero_add]; exact h0
      · have hpP : p ∈ P1 := by simp [P1, hpL, hgt]
        have hl : -dotFin (tail p.1) w' / p.1 0 ≤ y :=
          hyl _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hpP, rfl⟩))
        rw [div_le_iff₀ hgt] at hl
        linarith
    · intro p hpL
      rw [dotFin_eq_head_add_tail]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rcases lt_trichotomy (p.1 0) 0 with hlt | heq | hgt
      · have hpN : p ∈ N2 := by simp [N2, hpL, hlt]
        have hu : y ≤ (dotFin (tail p.1) w' - p.2.2) / (-p.1 0) :=
          hyu _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hpN, rfl⟩))
        rw [le_div_iff₀ (neg_pos.mpr hlt)] at hu
        linarith
      · have hpZ : p ∈ Z2 := by simp [Z2, hpL, heq]
        have hmem : (tail p.1, p.2.1, p.2.2) ∈ L2' :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨p, hpZ, rfl⟩)))
        have h0 := hw'2 _ hmem
        rw [heq, zero_mul, zero_add]; exact h0
      · have hpP : p ∈ P2 := by simp [P2, hpL, hgt]
        have hl : (p.2.2 - dotFin (tail p.1) w') / p.1 0 ≤ y :=
          hyl _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hpP, rfl⟩))
        rw [div_le_iff₀ hgt] at hl
        linarith

/-- Unweighted corollary: if `{a · v ≥ c}` and `{ℓ · v ≥ M}` is feasible for all `M : ℝ`,
    then there exists `w` with `a · w ≥ 0` and `ℓ · w ≥ 1`. -/
theorem fm_asymptotic_recession {D : ℕ}
    (L1 : List ((Fin D → ℝ) × ℝ))
    (L2 : List (Fin D → ℝ))
    (hfeas : ∀ M : ℝ, ∃ v : Fin D → ℝ,
      (∀ p ∈ L1, p.2 ≤ dotFin p.1 v) ∧
      (∀ ℓ ∈ L2, M ≤ dotFin ℓ v)) :
    ∃ w : Fin D → ℝ,
      (∀ p ∈ L1, 0 ≤ dotFin p.1 w) ∧
      (∀ ℓ ∈ L2, 1 ≤ dotFin ℓ w) := by
  let L2w : List ((Fin D → ℝ) × ℝ × ℝ) := L2.map fun ℓ => (ℓ, 0, 1)
  have hμ : ∀ p ∈ L2w, 0 < p.2.2 := by
    intro p hp; simp only [L2w, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩; norm_num
  have hfeas' : ∀ M : ℝ, ∃ v : Fin D → ℝ,
      (∀ p ∈ L1, p.2 ≤ dotFin p.1 v) ∧
      (∀ p ∈ L2w, p.2.2 * M + p.2.1 ≤ dotFin p.1 v) := by
    intro M
    rcases hfeas M with ⟨v, hv1, hv2⟩
    refine ⟨v, hv1, fun p hp => ?_⟩
    simp only [L2w, List.mem_map] at hp
    rcases hp with ⟨ℓ, hℓ, rfl⟩
    simpa using hv2 ℓ hℓ
  rcases fm_recession_weighted D L1 L2w hμ hfeas' with ⟨w, hw1, hw2⟩
  refine ⟨w, hw1, fun ℓ hℓ => ?_⟩
  exact hw2 (ℓ, 0, 1) (List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩)

/-! ### Section 2: Exact 2D Interior-Row Lemma (Case 6b Prerequisite) -/

/-- Any 3D lattice-convex set `X` whose `z = 1` slice contains points at `y_min` and `y_max`
    with `y_min + 2 ≤ y_max` and is 2-dimensional on `z = 1`
    contains a lattice point `(x_star, y_star, 1) ∈ X` with `y_min < y_star < y_max`. -/
lemma interior_row_exists_on_z1 (X : Finset Z3)
    (hLC : LatticeConvex3 X)
    (y_min y_max : ℤ) (hH : y_min + 2 ≤ y_max)
    (hbounds : ∀ p ∈ X, p.2.2 = 1 → y_min ≤ p.2.1 ∧ p.2.1 ≤ y_max)
    (hlo : ∃ x : ℤ, (x, y_min, 1) ∈ X)
    (hhi : ∃ x : ℤ, (x, y_max, 1) ∈ X)
    (h2d : ∃ p1 ∈ X, ∃ p2 ∈ X, ∃ p3 ∈ X,
      p1.2.2 = 1 ∧ p2.2.2 = 1 ∧ p3.2.2 = 1 ∧
      (p2.1 - p1.1) * (p3.2.1 - p1.2.1) ≠ (p3.1 - p1.1) * (p2.2.1 - p1.2.1)) :
    ∃ x_star y_star : ℤ, y_min < y_star ∧ y_star < y_max ∧ (x_star, y_star, 1) ∈ X := by
  classical
  by_cases hex : ∃ p ∈ X, p.2.2 = 1 ∧ y_min < p.2.1 ∧ p.2.1 < y_max
  · rcases hex with ⟨p, hpX, hpz, h1, h2⟩
    refine ⟨p.1, p.2.1, h1, h2, ?_⟩
    convert hpX using 1
    exact Prod.ext rfl (Prod.ext rfl hpz.symm)
  · push Not at hex
    have hon : ∀ p ∈ X, p.2.2 = 1 → p.2.1 = y_min ∨ p.2.1 = y_max := by
      intro p hpX hpz
      have hb := hbounds p hpX hpz
      by_cases h1 : y_min < p.2.1
      · right; have := hex p hpX hpz h1; omega
      · left; omega
    have htwo : (∃ a a' : ℤ, a < a' ∧ (a, y_min, 1) ∈ X ∧ (a', y_min, 1) ∈ X) ∨
        (∃ a a' : ℤ, a < a' ∧ (a, y_max, 1) ∈ X ∧ (a', y_max, 1) ∈ X) := by
      rcases h2d with ⟨p1, hp1, p2, hp2, p3, hp3, hz1, hz2, hz3, hnc⟩
      have h1 := hon p1 hp1 hz1
      have h2 := hon p2 hp2 hz2
      have h3 := hon p3 hp3 hz3
      have mk_pair : ∀ (u v : Z3), u ∈ X → v ∈ X → u.2.2 = 1 → v.2.2 = 1 →
          ∀ y0 : ℤ, u.2.1 = y0 → v.2.1 = y0 → u.1 ≠ v.1 →
          ∃ a a' : ℤ, a < a' ∧ (a, y0, 1) ∈ X ∧ (a', y0, 1) ∈ X := by
        intro u v hu hv huz hvz y0 huy hvy hne
        have hu' : (u.1, y0, 1) ∈ X := by
          convert hu using 1; exact Prod.ext rfl (Prod.ext huy.symm huz.symm)
        have hv' : (v.1, y0, 1) ∈ X := by
          convert hv using 1; exact Prod.ext rfl (Prod.ext hvy.symm hvz.symm)
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨u.1, v.1, h, hu', hv'⟩
        · exact ⟨v.1, u.1, h, hv', hu'⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · exfalso; apply hnc; rw [h1, h2, h3]; ring
      · left; apply mk_pair p1 p2 hp1 hp2 hz1 hz2 y_min h1 h2
        intro heq; apply hnc; rw [heq, h1, h2]; ring
      · left; apply mk_pair p1 p3 hp1 hp3 hz1 hz3 y_min h1 h3
        intro heq; apply hnc; rw [heq, h1, h3]; ring
      · right; apply mk_pair p2 p3 hp2 hp3 hz2 hz3 y_max h2 h3
        intro heq; apply hnc; rw [heq, h2, h3]
      · left; apply mk_pair p2 p3 hp2 hp3 hz2 hz3 y_min h2 h3
        intro heq; apply hnc; rw [heq, h2, h3]
      · right; apply mk_pair p1 p3 hp1 hp3 hz1 hz3 y_max h1 h3
        intro heq; apply hnc; rw [heq, h1, h3]; ring
      · right; apply mk_pair p1 p2 hp1 hp2 hz1 hz2 y_max h1 h2
        intro heq; apply hnc; rw [heq, h1, h2]; ring
      · exfalso; apply hnc; rw [h1, h2, h3]; ring
    have hstep : ∀ (a a' b y0 y1 : ℤ), a < a' → (a, y0, 1) ∈ X → (a', y0, 1) ∈ X →
        (b, y1, 1) ∈ X → 2 ≤ |y1 - y0| →
        ∃ x_s y_s : ℤ, min y0 y1 < y_s ∧ y_s < max y0 y1 ∧ (x_s, y_s, 1) ∈ X := by
      intro a a' b y0 y1 haa ha ha' hb hgap
      have ha1 : (a + 1, y0, 1) ∈ X := by
        rw [← hLC]
        let pA : Z3 := (a, y0, 1)
        let pB : Z3 := (a', y0, 1)
        have hne : pA ≠ pB := by
          intro h; have := congrArg Prod.fst h; simp [pA, pB] at this; omega
        have hLpos : (0 : ℝ) < (a' : ℝ) - (a : ℝ) := by
          have : (a : ℝ) < (a' : ℝ) := by exact_mod_cast haa
          linarith
        have hLne : (a' : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt hLpos
        let w : Z3 → ℝ := fun z =>
          if z = pA then ((a' : ℝ) - (a : ℝ) - 1) / ((a' : ℝ) - (a : ℝ))
          else if z = pB then 1 / ((a' : ℝ) - (a : ℝ)) else 0
        have hsub : ({pA, pB} : Finset Z3) ⊆ X := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact ha; exact ha'
        have hsum2 : ∀ f : Z3 → ℝ, (∀ z, z ≠ pA → z ≠ pB → f z = 0) →
            ∑ z ∈ X, f z = f pA + f pB := by
          intro f hf
          rw [← Finset.sum_subset hsub (fun z _ hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            exact hf z hz.1 hz.2)]
          exact Finset.sum_pair hne
        refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
        · intro z _
          dsimp [w]
          split_ifs
          · apply div_nonneg _ (le_of_lt hLpos)
            have : (1 : ℝ) ≤ (a' : ℝ) - (a : ℝ) := by
              have h1 : (a + 1 : ℤ) ≤ a' := by omega
              have h1R : ((a + 1 : ℤ) : ℝ) ≤ (a' : ℝ) := by exact_mod_cast h1
              push_cast at h1R; linarith
            linarith
          · exact div_nonneg zero_le_one (le_of_lt hLpos)
          · exact le_rfl
        · rw [hsum2 w (fun z h1 h2 => by simp [w, h1, h2])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (hne.symm h).elim)]
          field_simp [hLne]; ring
        · rw [hsum2 (fun z => w z * (z.1 : ℝ)) (fun z h1 h2 => by simp [w, h1, h2])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (hne.symm h).elim), pA, pB, ofZ3]
          push_cast; field_simp [hLne]; ring
        · rw [hsum2 (fun z => w z * (z.2.1 : ℝ)) (fun z h1 h2 => by simp [w, h1, h2])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (hne.symm h).elim), pA, pB, ofZ3]
          field_simp [hLne]; ring
        · rw [hsum2 (fun z => w z * (z.2.2 : ℝ)) (fun z h1 h2 => by simp [w, h1, h2])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (hne.symm h).elim), pA, pB, ofZ3]
          push_cast; field_simp [hLne]; ring
      let H : ℤ := |y1 - y0|
      have hH2 : 2 ≤ H := hgap
      have hHpos : (0 : ℤ) < H := by omega
      have hHRpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
      have hHRne : (H : ℝ) ≠ 0 := ne_of_gt hHRpos
      have hy_ne : y0 ≠ y1 := by
        intro heq; subst heq; simp [H] at hH2
      let sgn : ℤ := if y0 < y1 then 1 else -1
      have hsgn_eq : y1 - y0 = sgn * H := by
        dsimp [sgn, H]
        split_ifs with h
        · rw [abs_of_pos (by omega)]; ring
        · rw [abs_of_neg (by omega)]; ring
      let q : ℤ := (b - a) / H
      let r : ℤ := (b - a) % H
      have hqr : b - a = H * q + r := (Int.mul_ediv_add_emod (b - a) H).symm
      have hr0 : 0 ≤ r := Int.emod_nonneg (b - a) (by omega)
      have hrH : r < H := Int.emod_lt_of_pos (b - a) hHpos
      let p0 : Z3 := (a, y0, 1)
      let p1 : Z3 := (a + 1, y0, 1)
      let p2 : Z3 := (b, y1, 1)
      have h01 : p0 ≠ p1 := by intro h; have := congrArg Prod.fst h; simp [p0, p1] at this
      have h02 : p0 ≠ p2 := by
        intro h; have := congrArg (fun z : Z3 => z.2.1) h; simp [p0, p2] at this; exact hy_ne this
      have h12 : p1 ≠ p2 := by
        intro h; have := congrArg (fun z : Z3 => z.2.1) h; simp [p1, p2] at this; exact hy_ne this
      have hsub3 : ({p0, p1, p2} : Finset Z3) ⊆ X := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exact ha; exact ha1; exact hb
      have hys_lo : min y0 y1 < y0 + sgn := by
        dsimp [sgn]; split_ifs with h
        · rw [min_eq_left (by omega)]; omega
        · rw [min_eq_right (by omega)]
          have : y0 - y1 = H := by dsimp [H]; rw [abs_of_neg (by omega)]; ring
          omega
      have hys_hi : y0 + sgn < max y0 y1 := by
        dsimp [sgn]; split_ifs with h
        · rw [max_eq_right (by omega)]
          have : y1 - y0 = H := by dsimp [H]; rw [abs_of_pos (by omega)]
          omega
        · rw [max_eq_left (by omega)]; omega
      by_cases hr_zero : r = 0
      · refine ⟨a + q, y0 + sgn, hys_lo, hys_hi, ?_⟩
        rw [← hLC]
        let w : Z3 → ℝ := fun z =>
          if z = p0 then ((H - 1 : ℤ) : ℝ) / (H : ℝ)
          else if z = p2 then 1 / (H : ℝ) else 0
        have hsub2 : ({p0, p2} : Finset Z3) ⊆ X := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact ha; exact hb
        have hsum2 : ∀ f : Z3 → ℝ, (∀ z, z ≠ p0 → z ≠ p2 → f z = 0) →
            ∑ z ∈ X, f z = f p0 + f p2 := by
          intro f hf
          rw [← Finset.sum_subset hsub2 (fun z _ hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            exact hf z hz.1 hz.2)]
          exact Finset.sum_pair h02
        refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
        · intro z _; dsimp [w]; split_ifs
          · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ H - 1 by omega)) (le_of_lt hHRpos)
          · exact div_nonneg zero_le_one (le_of_lt hHRpos)
          · exact le_rfl
        · rw [hsum2 w (fun z h1 h2 => by simp [w, h1, h2])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (h02.symm h).elim)]
          push_cast; field_simp [hHRne]; ring
        · rw [hsum2 (fun z => w z * (z.1 : ℝ)) (fun z h1 h2 => by simp [w, h1, h2])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (h02.symm h).elim), p0, p2, ofZ3]
          have hb_eq : (b : ℝ) = (a : ℝ) + (H : ℝ) * (q : ℝ) := by
            exact_mod_cast (show b = a + H * q by omega)
          rw [hb_eq]; push_cast; field_simp [hHRne]; ring
        · rw [hsum2 (fun z => w z * (z.2.1 : ℝ)) (fun z h1 h2 => by simp [w, h1, h2])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (h02.symm h).elim), p0, p2, ofZ3]
          have hy1_eq : (y1 : ℝ) = (y0 : ℝ) + (sgn : ℝ) * (H : ℝ) := by
            exact_mod_cast (show y1 = y0 + sgn * H by linarith)
          rw [hy1_eq]; push_cast; field_simp [hHRne]; ring
        · rw [hsum2 (fun z => w z * (z.2.2 : ℝ)) (fun z h1 h2 => by simp [w, h1, h2])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (h02.symm h).elim), p0, p2, ofZ3]
          push_cast; field_simp [hHRne]; ring
      · refine ⟨a + q + 1, y0 + sgn, hys_lo, hys_hi, ?_⟩
        rw [← hLC]
        let w : Z3 → ℝ := fun z =>
          if z = p0 then ((r - 1 : ℤ) : ℝ) / (H : ℝ)
          else if z = p1 then ((H - r : ℤ) : ℝ) / (H : ℝ)
          else if z = p2 then 1 / (H : ℝ) else 0
        have hsum3 : ∀ f : Z3 → ℝ, (∀ z, z ≠ p0 → z ≠ p1 → z ≠ p2 → f z = 0) →
            ∑ z ∈ X, f z = f p0 + f p1 + f p2 := by
          intro f hf
          rw [← Finset.sum_subset hsub3 (fun z _ hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            exact hf z hz.1 hz.2.1 hz.2.2)]
          rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; ring
        refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
        · intro z _; dsimp [w]; split_ifs
          · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ r - 1 by omega)) (le_of_lt hHRpos)
          · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ H - r by omega)) (le_of_lt hHRpos)
          · exact div_nonneg zero_le_one (le_of_lt hHRpos)
          · exact le_rfl
        · rw [hsum3 w (fun z h1 h2 h3 => by simp [w, h1, h2, h3])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (h01.symm h).elim),
            ite_eq_right_iff.mpr (fun h => (h02.symm h).elim),
            ite_eq_right_iff.mpr (fun h => (h12.symm h).elim)]
          push_cast; field_simp [hHRne]; ring
        · rw [hsum3 (fun z => w z * (z.1 : ℝ)) (fun z h1 h2 h3 => by simp [w, h1, h2, h3])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (h01.symm h).elim),
            ite_eq_right_iff.mpr (fun h => (h02.symm h).elim),
            ite_eq_right_iff.mpr (fun h => (h12.symm h).elim), p0, p1, p2, ofZ3]
          have hb_eq : (b : ℝ) = (a : ℝ) + (H : ℝ) * (q : ℝ) + (r : ℝ) := by
            exact_mod_cast (show b = a + H * q + r by omega)
          rw [hb_eq]; push_cast; field_simp [hHRne]; ring
        · rw [hsum3 (fun z => w z * (z.2.1 : ℝ)) (fun z h1 h2 h3 => by simp [w, h1, h2, h3])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (h01.symm h).elim),
            ite_eq_right_iff.mpr (fun h => (h02.symm h).elim),
            ite_eq_right_iff.mpr (fun h => (h12.symm h).elim), p0, p1, p2, ofZ3]
          have hy1_eq : (y1 : ℝ) = (y0 : ℝ) + (sgn : ℝ) * (H : ℝ) := by
            exact_mod_cast (show y1 = y0 + sgn * H by linarith)
          rw [hy1_eq]; push_cast; field_simp [hHRne]; ring
        · rw [hsum3 (fun z => w z * (z.2.2 : ℝ)) (fun z h1 h2 h3 => by simp [w, h1, h2, h3])]
          simp only [w, ite_true, ite_eq_right_iff.mpr (fun h => (h01.symm h).elim),
            ite_eq_right_iff.mpr (fun h => (h02.symm h).elim),
            ite_eq_right_iff.mpr (fun h => (h12.symm h).elim), p0, p1, p2, ofZ3]
          push_cast; field_simp [hHRne]; ring
    rcases htwo with ⟨a, a', haa, ha, ha'⟩ | ⟨a, a', haa, ha, ha'⟩
    · rcases hhi with ⟨b, hb⟩
      rcases hstep a a' b y_min y_max haa ha ha' hb (by rw [abs_of_pos (by omega)]; omega) with
        ⟨xs, ys, h1, h2, hmem⟩
      rw [min_eq_left (by omega)] at h1
      rw [max_eq_right (by omega)] at h2
      exact ⟨xs, ys, h1, h2, hmem⟩
    · rcases hlo with ⟨b, hb⟩
      rcases hstep a a' b y_max y_min haa ha ha' hb (by rw [abs_of_neg (by omega)]; omega) with
        ⟨xs, ys, h1, h2, hmem⟩
      rw [min_eq_right (by omega)] at h1
      rw [max_eq_left (by omega)] at h2
      exact ⟨xs, ys, h1, h2, hmem⟩

/-! ### Section 3: Case 6a — Explicit 4-Facet Global Relaxation on Z x Delta_2 -/

/-- Case 6a (New Theorem 1): Every full-dimensional finite lattice-convex subset of
    `Z × {(0,0), (0,1), (1,1)}` (normalized by integer shear so column lower endpoints are 0)
    admits an explicit 4-facet global relaxation in `R^3`. -/
theorem case6a_delta2_prism_rc4 (A B C : ℕ) (X : Finset Z3)
    (hX : ∀ p : Z3, p ∈ X ↔
      ((p.2.1 = 0 ∧ p.2.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ (A : ℤ)) ∨
       (p.2.1 = 0 ∧ p.2.2 = 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ (B : ℤ)) ∨
       (p.2.1 = 1 ∧ p.2.2 = 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ (C : ℤ)))) :
    ∃ P : Fin 4 → Halfspace3, IsRelaxation3 X P := by
  let M : ℝ := (A : ℝ) + (B : ℝ) + (C : ℝ) + 1
  have hMpos : 0 < M := by positivity
  let ε : ℝ := 1 / (5 * M)
  have hεpos : 0 < ε := by positivity
  have hεA : ε * (A : ℝ) < 1 / 5 := by
    dsimp [ε, M]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεB : ε * (B : ℝ) < 1 / 5 := by
    dsimp [ε, M]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεC : ε * (C : ℝ) < 1 / 5 := by
    dsimp [ε, M]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε_absCB : |ε * ((C : ℝ) - (B : ℝ))| < 1 / 5 := by
    rw [abs_lt]; constructor <;> nlinarith [hεA, hεB, hεC, Nat.cast_nonneg (α := ℝ) A,
      Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) C]
  let P : Fin 4 → Halfspace3 := ![
    ⟨(ε, -(1 + ε * ((C : ℝ) - (B : ℝ))), -ε * ((B : ℝ) - (A : ℝ))), ε * (A : ℝ)⟩,
    ⟨(ε, 1 - ε * ((C : ℝ) - (B : ℝ)), -(1 + ε * ((B : ℝ) - (A : ℝ)))), ε * (A : ℝ)⟩,
    ⟨(0, 0, 1), 1⟩,
    ⟨(-1, 0, 0), 0⟩
  ]
  refine ⟨P, fun p => ?_⟩
  constructor
  · intro hP
    have h0 : ε * (p.1 : ℝ) - (1 + ε * ((C : ℝ) - (B : ℝ))) * (p.2.1 : ℝ) -
        ε * ((B : ℝ) - (A : ℝ)) * (p.2.2 : ℝ) ≤ ε * (A : ℝ) := by
      have := hP 0; simp [P, Halfspace3.sat, dot3, ofZ3] at this; linarith
    have h1 : ε * (p.1 : ℝ) + (1 - ε * ((C : ℝ) - (B : ℝ))) * (p.2.1 : ℝ) -
        (1 + ε * ((B : ℝ) - (A : ℝ))) * (p.2.2 : ℝ) ≤ ε * (A : ℝ) := by
      have := hP 1; simp [P, Halfspace3.sat, dot3, ofZ3] at this; linarith
    have h2 : (p.2.2 : ℝ) ≤ 1 := by
      have := hP 2; simp [P, Halfspace3.sat, dot3, ofZ3] at this; linarith
    have hx0 : 0 ≤ p.1 := by
      have := hP 3; simp [P, Halfspace3.sat, dot3, ofZ3] at this; exact this
    have h3 : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hx0
    have hz1 : p.2.2 ≤ 1 := by exact_mod_cast h2
    have hcb_lo : -1 / 5 < ε * ((C : ℝ) - (B : ℝ)) := by linarith [(abs_lt.mp hε_absCB).1]
    have hcb_hi : ε * ((C : ℝ) - (B : ℝ)) < 1 / 5 := (abs_lt.mp hε_absCB).2
    have hw1 : 0 < 1 - ε * ((C : ℝ) - (B : ℝ)) := by linarith
    have hw2 : 0 < 1 + ε * ((C : ℝ) - (B : ℝ)) := by linarith
    have hcomb : (1 - ε * ((C : ℝ) - (B : ℝ))) *
          (ε * (p.1 : ℝ) - (1 + ε * ((C : ℝ) - (B : ℝ))) * (p.2.1 : ℝ) -
            ε * ((B : ℝ) - (A : ℝ)) * (p.2.2 : ℝ)) +
        (1 + ε * ((C : ℝ) - (B : ℝ))) *
          (ε * (p.1 : ℝ) + (1 - ε * ((C : ℝ) - (B : ℝ))) * (p.2.1 : ℝ) -
            (1 + ε * ((B : ℝ) - (A : ℝ))) * (p.2.2 : ℝ)) ≤
        (1 - ε * ((C : ℝ) - (B : ℝ))) * (ε * (A : ℝ)) +
        (1 + ε * ((C : ℝ) - (B : ℝ))) * (ε * (A : ℝ)) := by
      nlinarith
    have hcomb_simp : 2 * ε * (p.1 : ℝ) -
        (1 + ε * ((C : ℝ) + (B : ℝ) - 2 * (A : ℝ))) * (p.2.2 : ℝ) ≤ 2 * ε * (A : ℝ) := by
      linarith
    have hz0 : 0 ≤ p.2.2 := by
      by_contra hneg
      have hzle : (p.2.2 : ℝ) ≤ -1 := by exact_mod_cast (show p.2.2 ≤ -1 by omega)
      have hcoeff : 3 / 5 < 1 + ε * ((C : ℝ) + (B : ℝ) - 2 * (A : ℝ)) := by
        nlinarith [hεA, hεB, hεC, Nat.cast_nonneg (α := ℝ) A,
          Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) C]
      nlinarith
    have hz01 : p.2.2 = 0 ∨ p.2.2 = 1 := by omega
    have hy0 : 0 ≤ p.2.1 := by
      by_contra hneg
      have hyle : (p.2.1 : ℝ) ≤ -1 := by exact_mod_cast (show p.2.1 ≤ -1 by omega)
      rcases hz01 with hz | hz
      · rw [hz] at h0; simp at h0; nlinarith
      · rw [hz] at h0; simp at h0; nlinarith
    have hyz : p.2.1 ≤ p.2.2 := by
      by_contra hgt
      have hdiff : (p.2.2 : ℝ) - (p.2.1 : ℝ) ≤ -1 := by
        exact_mod_cast (show p.2.2 - p.2.1 ≤ -1 by omega)
      rcases hz01 with hz | hz
      · rw [hz] at h1 hdiff; simp at h1 hdiff; nlinarith
      · rw [hz] at h1 hdiff; simp at h1 hdiff; nlinarith
    rw [hX]
    rcases hz01 with hz | hz
    · have hy : p.2.1 = 0 := by omega
      left; refine ⟨hy, hz, hx0, ?_⟩
      rw [hy, hz] at h0; simp at h0
      have hxA : (p.1 : ℝ) ≤ (A : ℝ) := by nlinarith
      exact_mod_cast hxA
    · have hy01 : p.2.1 = 0 ∨ p.2.1 = 1 := by omega
      rcases hy01 with hy | hy
      · right; left; refine ⟨hy, hz, hx0, ?_⟩
        rw [hy, hz] at h0; simp at h0
        have hxB : (p.1 : ℝ) ≤ (B : ℝ) := by nlinarith
        exact_mod_cast hxB
      · right; right; refine ⟨hy, hz, hx0, ?_⟩
        rw [hy, hz] at h1; simp at h1
        have hxC : (p.1 : ℝ) ≤ (C : ℝ) := by nlinarith
        exact_mod_cast hxC
  · intro hpX
    rw [hX] at hpX
    intro i
    rcases hpX with ⟨hy, hz, hx0, hxU⟩ | ⟨hy, hz, hx0, hxU⟩ | ⟨hy, hz, hx0, hxU⟩
    · have hxU' : (p.1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hxU
      fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3, hy, hz] <;> first | exact hx0 | nlinarith
    · have hxU' : (p.1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hxU
      fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3, hy, hz] <;> first | exact hx0 | nlinarith
    · have hxU' : (p.1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hxU
      fin_cases i <;> simp [P, Halfspace3.sat, dot3, ofZ3, hy, hz] <;> first | exact hx0 | nlinarith

/-! ### Section 4: Case 6b (Crown Theorem) — Parallel-Line Local-to-Global Theorem -/

/-- Finite pigeonhole over an unbounded predicate on `ℕ`. -/
lemma unbounded_pigeonhole {α : Type*} [Fintype α] (S : ℕ → Prop)
    (hS : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ S N) (f : ℕ → α) :
    ∃ a : α, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ S N ∧ f N = a := by
  by_contra h
  push Not at h
  choose B hB using h
  let M0 : ℕ := Finset.univ.sup B
  rcases hS M0 with ⟨N, hMN, hSN⟩
  have hle : B (f N) ≤ N := le_trans (Finset.le_sup (Finset.mem_univ (f N))) hMN
  exact hB (f N) N hle hSN rfl

inductive Sign3 where
  | neg : Sign3
  | zero : Sign3
  | pos : Sign3
  deriving DecidableEq

instance : Fintype Sign3 where
  elems := {.neg, .zero, .pos}
  complete := fun x => by cases x <;> simp

def Sign3.toReal : Sign3 → ℝ
  | .neg => -1
  | .zero => 0
  | .pos => 1

private lemma normalize_halfspace_x (h : Halfspace3) :
    ∃ (e : Sign3) (β γ b : ℝ),
      ∀ p : R3, h.sat p ↔ e.toReal * p.1 + β * p.2.1 + γ * p.2.2 ≤ b := by
  rcases lt_trichotomy h.a.1 0 with hlt | heq | hgt
  · refine ⟨.neg, h.a.2.1 / (-h.a.1), h.a.2.2 / (-h.a.1), h.b / (-h.a.1), fun p => ?_⟩
    have hpos : 0 < -h.a.1 := neg_pos.mpr hlt
    have hne : h.a.1 ≠ 0 := ne_of_lt hlt
    simp only [Halfspace3.sat, dot3, Sign3.toReal]
    constructor
    · intro hs
      have hdiv := div_le_div_of_nonneg_right hs (le_of_lt hpos)
      have hrew : (h.a.1 * p.1 + h.a.2.1 * p.2.1 + h.a.2.2 * p.2.2) / (-h.a.1) =
          -1 * p.1 + h.a.2.1 / (-h.a.1) * p.2.1 + h.a.2.2 / (-h.a.1) * p.2.2 := by
        field_simp [hne]; ring
      linarith
    · intro hs
      have hmul := mul_le_mul_of_nonneg_right hs (le_of_lt hpos)
      have hrew : (-1 * p.1 + h.a.2.1 / (-h.a.1) * p.2.1 + h.a.2.2 / (-h.a.1) * p.2.2) *
          (-h.a.1) = h.a.1 * p.1 + h.a.2.1 * p.2.1 + h.a.2.2 * p.2.2 := by
        field_simp [hne]; ring
      have hrew2 : h.b / (-h.a.1) * (-h.a.1) = h.b := div_mul_cancel₀ _ (ne_of_gt hpos)
      linarith
  · refine ⟨.zero, h.a.2.1, h.a.2.2, h.b, fun p => ?_⟩
    simp [Halfspace3.sat, dot3, Sign3.toReal, heq]
  · refine ⟨.pos, h.a.2.1 / h.a.1, h.a.2.2 / h.a.1, h.b / h.a.1, fun p => ?_⟩
    have hne : h.a.1 ≠ 0 := ne_of_gt hgt
    simp only [Halfspace3.sat, dot3, Sign3.toReal]
    constructor
    · intro hs
      have hdiv := div_le_div_of_nonneg_right hs (le_of_lt hgt)
      have hrew : (h.a.1 * p.1 + h.a.2.1 * p.2.1 + h.a.2.2 * p.2.2) / h.a.1 =
          1 * p.1 + h.a.2.1 / h.a.1 * p.2.1 + h.a.2.2 / h.a.1 * p.2.2 := by
        field_simp [hne]
      linarith
    · intro hs
      have hmul := mul_le_mul_of_nonneg_right hs (le_of_lt hgt)
      have hrew : (1 * p.1 + h.a.2.1 / h.a.1 * p.2.1 + h.a.2.2 / h.a.1 * p.2.2) * h.a.1 =
          h.a.1 * p.1 + h.a.2.1 * p.2.1 + h.a.2.2 * p.2.2 := by
        field_simp [hne]
      have hrew2 : h.b / h.a.1 * h.a.1 = h.b := div_mul_cancel₀ _ hne
      linarith

private lemma empty_line_witness {k : ℕ} (e : Fin k → Sign3) (g : Fin k → ℝ)
    (hempty : ∀ x : ℝ, ¬ ∀ j : Fin k, (e j).toReal * x ≤ g j) :
    (∃ j : Fin k, e j = .zero ∧ g j < 0) ∨
    (∃ j1 j2 : Fin k, e j1 = .pos ∧ e j2 = .neg ∧ g j1 + g j2 < 0) := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, hpn⟩
  let lows : List ℝ := ((List.finRange k).filter (fun j => e j == .neg)).map (fun j => -g j)
  let highs : List ℝ := ((List.finRange k).filter (fun j => e j == .pos)).map g
  have hlu : ∀ l ∈ lows, ∀ u ∈ highs, l ≤ u := by
    intro l hl u hu
    simp only [lows, highs, List.mem_map, List.mem_filter, beq_iff_eq] at hl hu
    rcases hl with ⟨j2, ⟨_, hj2⟩, rfl⟩
    rcases hu with ⟨j1, ⟨_, hj1⟩, rfl⟩
    have := hpn j1 j2 hj1 hj2
    linarith
  rcases exists_between_lists lows highs hlu with ⟨x, hxl, hxu⟩
  apply hempty x
  intro j
  cases hj : e j with
  | zero => simp only [Sign3.toReal, zero_mul]; exact h0 j hj
  | pos =>
    simp only [Sign3.toReal, one_mul]
    exact hxu (g j) (List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj]⟩, rfl⟩)
  | neg =>
    simp only [Sign3.toReal, neg_mul, one_mul]
    have hl := hxl (-g j)
      (List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj]⟩, rfl⟩)
    linarith

inductive EmptyWit (k : ℕ) where
  | zero (j : Fin k) : EmptyWit k
  | pair (j1 j2 : Fin k) : EmptyWit k
  deriving DecidableEq

instance (k : ℕ) : Fintype (EmptyWit k) :=
  Fintype.ofEquiv (Fin k ⊕ (Fin k × Fin k))
    { toFun := fun s => match s with | .inl j => .zero j | .inr (a, b) => .pair a b
      invFun := fun w => match w with | .zero j => .inl j | .pair a b => .inr (a, b)
      left_inv := fun s => by rcases s with j | ⟨a, b⟩ <;> rfl
      right_inv := fun w => by rcases w with j | ⟨a, b⟩ <;> rfl }

inductive LineMode where
  | empty : LineMode
  | gap (n0 : ℤ) : LineMode
  | pushRight : LineMode
  | pushLeft : LineMode

private lemma classify_line_seq_hereditary {k : ℕ} (P : ℕ → Fin k → Halfspace3) (s : ℤ)
    (hsep : ∀ N : ℕ, ∀ x : ℤ, -(N : ℤ) ≤ x → x ≤ (N : ℤ) → ¬ InPoly3 (P N) (ofZ3 (x, s, 0)))
    (S : ℕ → Prop) (hS : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ S N) :
    ∃ (mode : LineMode) (S' : ℕ → Prop),
      (∀ N, S' N → S N) ∧ (∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ S' N) ∧
      match mode with
      | .empty => ∀ N, S' N → ∀ x : ℝ, ¬ InPoly3 (P N) (x, (s : ℝ), 0)
      | .gap n0 => ∀ N, S' N →
          ¬ InPoly3 (P N) (ofZ3 (n0, s, 0)) ∧ ¬ InPoly3 (P N) (ofZ3 (n0 + 1, s, 0)) ∧
          (∃ t : ℝ, (n0 : ℝ) < t ∧ t < (n0 + 1 : ℝ) ∧ InPoly3 (P N) (t, (s : ℝ), 0))
      | .pushRight => ∀ B : ℕ, ∃ M_B : ℕ, ∀ N : ℕ, M_B ≤ N → S' N →
          (∃ t : ℝ, (B : ℝ) < t ∧ InPoly3 (P N) (t, (s : ℝ), 0)) ∧
          ¬ InPoly3 (P N) (ofZ3 ((B : ℤ), s, 0))
      | .pushLeft => ∀ B : ℕ, ∃ M_B : ℕ, ∀ N : ℕ, M_B ≤ N → S' N →
          (∃ t : ℝ, t < -(B : ℝ) ∧ InPoly3 (P N) (t, (s : ℝ), 0)) ∧
          ¬ InPoly3 (P N) (ofZ3 (-(B : ℤ), s, 0)) := by
  classical
  by_cases hemp : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ S N ∧ (∀ x : ℝ, ¬ InPoly3 (P N) (x, (s : ℝ), 0))
  · exact ⟨.empty, fun N => S N ∧ ∀ x : ℝ, ¬ InPoly3 (P N) (x, (s : ℝ), 0),
      fun _ h => h.1, hemp, fun _ h => h.2⟩
  · push Not at hemp
    rcases hemp with ⟨M1, hM1⟩
    let hasPt (N : ℕ) : Prop := ∃ t : ℝ, InPoly3 (P N) (t, (s : ℝ), 0)
    have hhas : ∀ N, M1 ≤ N → S N → hasPt N :=
      fun N hMN hSN => hM1 N hMN hSN
    let tSeq : ℕ → ℝ := fun N =>
      if h : hasPt N then Classical.choose h else 0
    have htSeq : ∀ N, M1 ≤ N → S N → InPoly3 (P N) (tSeq N, (s : ℝ), 0) := by
      intro N hMN hSN
      have h := hhas N hMN hSN
      simp only [tSeq, h, ↓reduceDIte]
      exact Classical.choose_spec h
    by_cases hbdd : ∃ B : ℕ, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ S N ∧ |tSeq N| ≤ (B : ℝ)
    · rcases hbdd with ⟨B, hB⟩
      let S1 : ℕ → Prop := fun N => M1 ≤ N ∧ B + 1 ≤ N ∧ S N ∧ |tSeq N| ≤ (B : ℝ)
      have hS1 : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ S1 N := by
        intro M
        rcases hB (max M (max M1 (B + 1))) with ⟨N, hN, hSN, hle⟩
        exact ⟨N, le_trans (le_max_left _ _) hN,
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN,
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN, hSN, hle⟩
      let I : Finset ℤ := Finset.Icc (-(B : ℤ) - 1) (B : ℤ)
      have hmemI : ∀ N, S1 N → ⌊tSeq N⌋ ∈ I := by
        intro N hN
        have habs := abs_le.mp hN.2.2.2
        simp only [I, Finset.mem_Icc]
        constructor
        · have : (-(B : ℤ) - 1 : ℝ) ≤ tSeq N := by push_cast; linarith
          exact Int.le_floor.mpr (by exact_mod_cast this)
        · have hfl : (⌊tSeq N⌋ : ℝ) ≤ tSeq N := Int.floor_le _
          exact_mod_cast (show (⌊tSeq N⌋ : ℝ) ≤ (B : ℝ) by linarith)
      let f : ℕ → {z : ℤ // z ∈ I} := fun N =>
        if h : S1 N then ⟨⌊tSeq N⌋, hmemI N h⟩ else ⟨0, by simp [I]⟩
      rcases unbounded_pigeonhole S1 hS1 f with ⟨⟨n0, hn0I⟩, hn0⟩
      refine ⟨.gap n0, fun N => S1 N ∧ f N = ⟨n0, hn0I⟩, fun _ h => h.1.2.2.1, hn0, ?_⟩
      intro N ⟨hS1N, hfn⟩
      have hfl : ⌊tSeq N⌋ = n0 := by
        have := congrArg Subtype.val hfn
        simpa [f, hS1N] using this
      have hn0_bounds : -(B : ℤ) - 1 ≤ n0 ∧ n0 ≤ (B : ℤ) := by simpa [I] using hn0I
      have hNge : (B : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hS1N.2.1
      have hnot0 : ¬ InPoly3 (P N) (ofZ3 (n0, s, 0)) := hsep N n0 (by omega) (by omega)
      have hnot1 : ¬ InPoly3 (P N) (ofZ3 (n0 + 1, s, 0)) := hsep N (n0 + 1) (by omega) (by omega)
      have hin : InPoly3 (P N) (tSeq N, (s : ℝ), 0) := htSeq N hS1N.1 hS1N.2.2.1
      have hlt1 : tSeq N < (n0 + 1 : ℝ) := by
        have := Int.lt_floor_add_one (tSeq N); rw [hfl] at this; exact_mod_cast this
      have hle0 : (n0 : ℝ) ≤ tSeq N := by
        have := Int.floor_le (tSeq N); rw [hfl] at this; exact this
      have hlt0 : (n0 : ℝ) < tSeq N := by
        rcases eq_or_lt_of_le hle0 with heq | hlt
        · exfalso; apply hnot0; simpa [ofZ3, heq] using hin
        · exact hlt
      exact ⟨hnot0, hnot1, tSeq N, hlt0, hlt1, hin⟩
    · push Not at hbdd
      by_cases hpos : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ S N ∧ 0 < tSeq N
      · refine ⟨.pushRight, fun N => M1 ≤ N ∧ S N ∧ 0 < tSeq N, fun _ h => h.2.1, ?_, ?_⟩
        · intro M
          rcases hpos (max M M1) with ⟨N, hN, hSN, htpos⟩
          exact ⟨N, le_trans (le_max_left _ _) hN, le_trans (le_max_right _ _) hN, hSN, htpos⟩
        · intro B
          rcases hbdd B with ⟨M_B, hMB⟩
          refine ⟨max B (max M1 M_B), fun N hN ⟨hM1N, hSN, htpos⟩ => ?_⟩
          have hBN : B ≤ N := le_trans (le_max_left _ _) hN
          have hMBN : M_B ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
          have habs : (B : ℝ) < |tSeq N| := hMB N hMBN hSN
          rw [abs_of_pos htpos] at habs
          exact ⟨⟨tSeq N, habs, htSeq N hM1N hSN⟩,
            hsep N (B : ℤ) (by omega) (by exact_mod_cast hBN)⟩
      · push Not at hpos
        rcases hpos with ⟨M2, hM2⟩
        refine ⟨.pushLeft, fun N => max M1 M2 ≤ N ∧ S N, fun _ h => h.2, ?_, ?_⟩
        · intro M
          rcases hS (max M (max M1 M2)) with ⟨N, hN, hSN⟩
          exact ⟨N, le_trans (le_max_left _ _) hN, le_trans (le_max_right _ _) hN, hSN⟩
        · intro B
          rcases hbdd B with ⟨M_B, hMB⟩
          refine ⟨max B (max M1 (max M2 M_B)), fun N hN ⟨hM12, hSN⟩ => ?_⟩
          have hBN : B ≤ N := le_trans (le_max_left _ _) hN
          have hM1N : M1 ≤ N := le_trans (le_max_left _ _) hM12
          have hM2N : M2 ≤ N := le_trans (le_max_right _ _) hM12
          have hMBN : M_B ≤ N :=
            le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
          have habs : (B : ℝ) < |tSeq N| := hMB N hMBN hSN
          have htle : tSeq N ≤ 0 := hM2 N hM2N hSN
          rw [abs_of_nonpos htle] at habs
          exact ⟨⟨tSeq N, by linarith, htSeq N hM1N hSN⟩,
            hsep N (-(B : ℤ)) (by exact_mod_cast (show -(N : ℤ) ≤ -(B : ℤ) by omega)) (by omega)⟩

private lemma interior_vanish_z0_nonneg (β γ b : ℝ) (y_min y_star y_max : ℤ)
    (h1 : y_min < y_star) (h2 : y_star < y_max)
    (h00 : 0 ≤ b)
    (hlo : 0 ≤ b - β * (y_min : ℝ) - γ)
    (hhi : 0 ≤ b - β * (y_max : ℝ) - γ)
    (hmid : b - β * (y_star : ℝ) - γ = 0) :
    β = 0 ∧ ∀ y : ℝ, 0 ≤ b - β * y := by
  have hy1 : (y_min : ℝ) < (y_star : ℝ) := by exact_mod_cast h1
  have hy2 : (y_star : ℝ) < (y_max : ℝ) := by exact_mod_cast h2
  have hβ1 : 0 ≤ β * ((y_star : ℝ) - (y_min : ℝ)) := by
    have : β * ((y_star : ℝ) - (y_min : ℝ)) =
        (b - β * (y_min : ℝ) - γ) - (b - β * (y_star : ℝ) - γ) := by ring
    linarith
  have hβ2 : β * ((y_max : ℝ) - (y_star : ℝ)) ≤ 0 := by
    have : β * ((y_max : ℝ) - (y_star : ℝ)) =
        (b - β * (y_star : ℝ) - γ) - (b - β * (y_max : ℝ) - γ) := by ring
    linarith
  have hβ_ge : 0 ≤ β := nonneg_of_mul_nonneg_left hβ1 (by linarith)
  have hβ_le : β ≤ 0 := nonpos_of_mul_nonpos_left hβ2 (by linarith)
  have hβ : β = 0 := le_antisymm hβ_le hβ_ge
  exact ⟨hβ, fun y => by rw [hβ]; linarith⟩

private def idxB {k : ℕ} (j : Fin k) : Fin (3 * k) := ⟨3 * j.val, by omega⟩
private def idxG {k : ℕ} (j : Fin k) : Fin (3 * k) := ⟨3 * j.val + 1, by omega⟩
private def idxC {k : ℕ} (j : Fin k) : Fin (3 * k) := ⟨3 * j.val + 2, by omega⟩

private def evalVec {k : ℕ} (j : Fin k) (y z : ℝ) : Fin (3 * k) → ℝ :=
  fun t =>
    if t = idxC j then 1
    else if t = idxB j then -y
    else if t = idxG j then -z
    else 0

private lemma dotFin_evalVec {k : ℕ} (j : Fin k) (y z : ℝ) (v : Fin (3 * k) → ℝ) :
    dotFin (evalVec j y z) v = v (idxC j) - v (idxB j) * y - v (idxG j) * z := by
  unfold dotFin evalVec
  have hCB : idxC j ≠ idxB j := by intro h; have := congrArg Fin.val h; simp [idxC, idxB] at this
  have hCG : idxC j ≠ idxG j := by intro h; have := congrArg Fin.val h; simp [idxC, idxG] at this
  have hBG : idxB j ≠ idxG j := by intro h; have := congrArg Fin.val h; simp [idxB, idxG] at this
  have hsub : ({idxC j, idxB j, idxG j} : Finset (Fin (3 * k))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun t _ ht => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [ht.1, ht.2.1, ht.2.2])]
  rw [Finset.sum_insert (by simp [hCB, hCG]), Finset.sum_pair hBG]
  simp only [ite_true, ite_eq_right_iff.mpr (fun h => (hCB.symm h).elim),
    ite_eq_right_iff.mpr (fun h => (hCG.symm h).elim),
    ite_eq_right_iff.mpr (fun h => (hBG.symm h).elim)]
  ring

private def negVec {D : ℕ} (u : Fin D → ℝ) : Fin D → ℝ := fun t => -u t
private def addVec {D : ℕ} (u w : Fin D → ℝ) : Fin D → ℝ := fun t => u t + w t

private lemma dotFin_negVec {D : ℕ} (u v : Fin D → ℝ) :
    dotFin (negVec u) v = -dotFin u v := by
  simp [dotFin, negVec, Finset.sum_neg_distrib]

private lemma dotFin_addVec {D : ℕ} (u w v : Fin D → ℝ) :
    dotFin (addVec u w) v = dotFin u v + dotFin w v := by
  simp [dotFin, addVec, add_mul, Finset.sum_add_distrib]

private def packV {k : ℕ} (β γ b : Fin k → ℝ) : Fin (3 * k) → ℝ :=
  fun t =>
    let j : Fin k := ⟨t.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    if t.val % 3 = 0 then β j
    else if t.val % 3 = 1 then γ j
    else b j

private lemma packV_B {k : ℕ} (β γ b : Fin k → ℝ) (j : Fin k) :
    packV β γ b (idxB j) = β j := by
  simp only [packV, idxB]
  have h1 : (3 * j.val) % 3 = 0 := by omega
  have h2 : (3 * j.val) / 3 = j.val := by omega
  simp [h1, h2]

private lemma packV_G {k : ℕ} (β γ b : Fin k → ℝ) (j : Fin k) :
    packV β γ b (idxG j) = γ j := by
  simp only [packV, idxG]
  have h1 : (3 * j.val + 1) % 3 = 1 := by omega
  have h2 : (3 * j.val + 1) / 3 = j.val := by omega
  simp [h1, h2]

private lemma packV_C {k : ℕ} (β γ b : Fin k → ℝ) (j : Fin k) :
    packV β γ b (idxC j) = b j := by
  simp only [packV, idxC]
  have h1 : (3 * j.val + 2) % 3 = 2 := by omega
  have h2 : (3 * j.val + 2) / 3 = j.val := by omega
  simp [h1, h2]

inductive LineWit (k : ℕ) where
  | emp (w : EmptyWit k) : LineWit k
  | gap (jLo jHi : Fin k) : LineWit k
  | push (j : Fin k) : LineWit k
  deriving DecidableEq

instance (k : ℕ) : Fintype (LineWit k) :=
  Fintype.ofEquiv (EmptyWit k ⊕ ((Fin k × Fin k) ⊕ Fin k))
    { toFun := fun s => match s with
        | .inl w => .emp w
        | .inr (.inl (a, b)) => .gap a b
        | .inr (.inr j) => .push j
      invFun := fun lw => match lw with
        | .emp w => .inl w
        | .gap a b => .inr (.inl (a, b))
        | .push j => .inr (.inr j)
      left_inv := fun s => by rcases s with w | (⟨a, b⟩ | j) <;> rfl
      right_inv := fun lw => by rcases lw with w | ⟨a, b⟩ | j <;> rfl }

/-- Clean predicate capturing per-line witness condition at parameter `B` on line `y = s, z = 0`. -/
private def LineCond {k : ℕ} (e : Fin k → Sign3) (v : Fin (3 * k) → ℝ)
    (s : ℝ) (B : ℕ) (mode : LineMode) (lw : LineWit k) : Prop :=
  match mode, lw with
  | .empty, .emp (.zero j) => e j = .zero ∧ dotFin (evalVec j s 0) v < 0
  | .empty, .emp (.pair j1 j2) => e j1 = .pos ∧ e j2 = .neg ∧
      dotFin (evalVec j1 s 0) v + dotFin (evalVec j2 s 0) v < 0
  | .gap n0, .gap jLo jHi => e jLo = .neg ∧ e jHi = .pos ∧
      dotFin (evalVec jLo s 0) v < -(n0 : ℝ) ∧
      dotFin (evalVec jHi s 0) v < ((n0 + 1 : ℤ) : ℝ)
  | .pushRight, .push j => e j = .neg ∧ dotFin (evalVec j s 0) v < -(B : ℝ)
  | .pushLeft, .push j => e j = .pos ∧ dotFin (evalVec j s 0) v < -(B : ℝ)
  | _, _ => False

/-- Clean predicate capturing combined `(v0, w)` line condition for `case6b_zeroing_construction`. -/
private def LinePairCond {k : ℕ} (e : Fin k → Sign3) (v0 w : Fin (3 * k) → ℝ)
    (s : ℝ) (mode : LineMode) (lw : LineWit k) : Prop :=
  match mode, lw with
  | .empty, .emp (.zero j) =>
      e j = .zero ∧ dotFin (evalVec j s 0) v0 < 0 ∧ dotFin (evalVec j s 0) w ≤ 0
  | .empty, .emp (.pair j1 j2) =>
      e j1 = .pos ∧ e j2 = .neg ∧
      dotFin (evalVec j1 s 0) v0 + dotFin (evalVec j2 s 0) v0 < 0 ∧
      dotFin (evalVec j1 s 0) w + dotFin (evalVec j2 s 0) w ≤ 0
  | .gap n0, .gap jLo jHi =>
      e jLo = .neg ∧ e jHi = .pos ∧
      dotFin (evalVec jLo s 0) v0 < -(n0 : ℝ) ∧ dotFin (evalVec jLo s 0) w ≤ 0 ∧
      dotFin (evalVec jHi s 0) v0 < ((n0 + 1 : ℤ) : ℝ) ∧ dotFin (evalVec jHi s 0) w ≤ 0
  | .pushRight, .push j => e j = .neg ∧ dotFin (evalVec j s 0) w ≤ -1
  | .pushLeft, .push j => e j = .pos ∧ dotFin (evalVec j s 0) w ≤ -1
  | _, _ => False

private def lineConstraintsL1 {k : ℕ} (s : ℝ) (mode : LineMode) (lw : LineWit k) :
    List ((Fin (3 * k) → ℝ) × ℝ) :=
  match mode, lw with
  | .empty, .emp (.zero j) => [(negVec (evalVec j s 0), 0)]
  | .empty, .emp (.pair j1 j2) =>
      [(negVec (addVec (evalVec j1 s 0) (evalVec j2 s 0)), 0)]
  | .gap n0, .gap jLo jHi =>
      [(negVec (evalVec jLo s 0), (n0 : ℝ)),
       (negVec (evalVec jHi s 0), -((n0 + 1 : ℤ) : ℝ))]
  | _, _ => []

private def lineConstraintsL2 {k : ℕ} (s : ℝ) (mode : LineMode) (lw : LineWit k) :
    List (Fin (3 * k) → ℝ) :=
  match mode, lw with
  | .pushRight, .push j => [negVec (evalVec j s 0)]
  | .pushLeft, .push j => [negVec (evalVec j s 0)]
  | _, _ => []

private lemma lineConstraintsL1_sat {k : ℕ} (e : Fin k → Sign3) (v : Fin (3 * k) → ℝ)
    (s : ℝ) (B : ℕ) (mode : LineMode) (lw : LineWit k)
    (hc : LineCond e v s B mode lw) :
    ∀ p ∈ lineConstraintsL1 s mode lw, p.2 ≤ dotFin p.1 v := by
  intro p hp
  cases mode with
  | empty =>
    cases lw with
    | emp ew =>
      cases ew with
      | zero j =>
        simp only [lineConstraintsL1, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; rw [dotFin_negVec]; rcases hc with ⟨_, hlt⟩; linarith
      | pair j1 j2 =>
        simp only [lineConstraintsL1, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; rw [dotFin_negVec, dotFin_addVec]; rcases hc with ⟨_, _, hlt⟩; linarith
    | gap _ _ => exact False.elim hc
    | push _ => exact False.elim hc
  | gap n0 =>
    cases lw with
    | gap jLo jHi =>
      simp only [lineConstraintsL1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hc with ⟨_, _, h1, h2⟩
      rcases hp with rfl | rfl <;> (rw [dotFin_negVec]; linarith)
    | emp _ => exact False.elim hc
    | push _ => exact False.elim hc
  | pushRight => simp [lineConstraintsL1] at hp
  | pushLeft => simp [lineConstraintsL1] at hp

private lemma lineConstraintsL2_sat {k : ℕ} (e : Fin k → Sign3) (v : Fin (3 * k) → ℝ)
    (s : ℝ) (B : ℕ) (M : ℝ) (hBM : M ≤ (B : ℝ)) (mode : LineMode) (lw : LineWit k)
    (hc : LineCond e v s B mode lw) :
    ∀ ℓ ∈ lineConstraintsL2 s mode lw, M ≤ dotFin ℓ v := by
  intro ℓ hℓ
  cases mode with
  | empty => simp [lineConstraintsL2] at hℓ
  | gap _ => simp [lineConstraintsL2] at hℓ
  | pushRight =>
    cases lw with
    | push j =>
      simp only [lineConstraintsL2, List.mem_cons, List.not_mem_nil, or_false] at hℓ
      subst hℓ; rw [dotFin_negVec]; rcases hc with ⟨_, hlt⟩; linarith
    | emp _ => exact False.elim hc
    | gap _ _ => exact False.elim hc
  | pushLeft =>
    cases lw with
    | push j =>
      simp only [lineConstraintsL2, List.mem_cons, List.not_mem_nil, or_false] at hℓ
      subst hℓ; rw [dotFin_negVec]; rcases hc with ⟨_, hlt⟩; linarith
    | emp _ => exact False.elim hc
    | gap _ _ => exact False.elim hc

private lemma linePairCond_of_fm {k : ℕ} (e : Fin k → Sign3) (v0 w : Fin (3 * k) → ℝ)
    (s : ℝ) (B0 : ℕ) (mode : LineMode) (lw : LineWit k)
    (hc0 : LineCond e v0 s B0 mode lw)
    (hw1 : ∀ p ∈ lineConstraintsL1 s mode lw, 0 ≤ dotFin p.1 w)
    (hw2 : ∀ ℓ ∈ lineConstraintsL2 s mode lw, 1 ≤ dotFin ℓ w) :
    LinePairCond e v0 w s mode lw := by
  cases mode with
  | empty =>
    cases lw with
    | emp ew =>
      cases ew with
      | zero j =>
        rcases hc0 with ⟨hej, hv0⟩
        have h := hw1 (negVec (evalVec j s 0), 0) (by simp [lineConstraintsL1])
        rw [dotFin_negVec] at h
        exact ⟨hej, hv0, by linarith⟩
      | pair j1 j2 =>
        rcases hc0 with ⟨he1, he2, hv0⟩
        have h := hw1 (negVec (addVec (evalVec j1 s 0) (evalVec j2 s 0)), 0)
          (by simp [lineConstraintsL1])
        rw [dotFin_negVec, dotFin_addVec] at h
        exact ⟨he1, he2, hv0, by linarith⟩
    | gap _ _ => exact False.elim hc0
    | push _ => exact False.elim hc0
  | gap n0 =>
    cases lw with
    | gap jLo jHi =>
      rcases hc0 with ⟨heLo, heHi, hvLo, hvHi⟩
      have h1 := hw1 (negVec (evalVec jLo s 0), (n0 : ℝ)) (by simp [lineConstraintsL1])
      have h2 := hw1 (negVec (evalVec jHi s 0), -((n0 + 1 : ℤ) : ℝ)) (by simp [lineConstraintsL1])
      rw [dotFin_negVec] at h1 h2
      exact ⟨heLo, heHi, hvLo, by linarith, hvHi, by linarith⟩
    | emp _ => exact False.elim hc0
    | push _ => exact False.elim hc0
  | pushRight =>
    cases lw with
    | push j =>
      rcases hc0 with ⟨hej, _⟩
      have h := hw2 (negVec (evalVec j s 0)) (by simp [lineConstraintsL2])
      rw [dotFin_negVec] at h
      exact ⟨hej, by linarith⟩
    | emp _ => exact False.elim hc0
    | gap _ _ => exact False.elim hc0
  | pushLeft =>
    cases lw with
    | push j =>
      rcases hc0 with ⟨hej, _⟩
      have h := hw2 (negVec (evalVec j s 0)) (by simp [lineConstraintsL2])
      rw [dotFin_negVec] at h
      exact ⟨hej, by linarith⟩
    | emp _ => exact False.elim hc0
    | gap _ _ => exact False.elim hc0

/-- Core algebra step for Case 6b: zero out `w` on `{j_R, j_L}` and scale by a large `t > 0`. -/
private lemma case6b_zeroing_construction
    (X Y0 : Finset Z3) (k : ℕ)
    (x0 : ℤ) (hx0 : (x0, 0, 0) ∈ X)
    (y_min y_star y_max : ℤ) (hy1 : y_min < y_star) (hy2 : y_star < y_max)
    (x_lo x_R x_L x_hi : ℤ)
    (hlo : (x_lo, y_min, 1) ∈ X)
    (hpR : (x_R, y_star, 1) ∈ X)
    (hpL : (x_L, y_star, 1) ∈ X)
    (hhi : (x_hi, y_max, 1) ∈ X)
    (e : Fin k → Sign3)
    (v0 w : Fin (3 * k) → ℝ)
    (hv0_X : ∀ x ∈ X, ∀ j : Fin k, (e j).toReal * (x.1 : ℝ) ≤ dotFin (evalVec j (x.2.1 : ℝ) (x.2.2 : ℝ)) v0)
    (hw_X : ∀ x ∈ X, ∀ j : Fin k, 0 ≤ dotFin (evalVec j (x.2.1 : ℝ) (x.2.2 : ℝ)) w)
    (σ : {q : Z3 // q ∈ Y0} → Fin k)
    (hv0_Y0 : ∀ q : {q : Z3 // q ∈ Y0},
      dotFin (evalVec (σ q) (q.1.2.1 : ℝ) (q.1.2.2 : ℝ)) v0 < (e (σ q)).toReal * (q.1.1 : ℝ))
    (hw_Y0 : ∀ q : {q : Z3 // q ∈ Y0},
      dotFin (evalVec (σ q) (q.1.2.1 : ℝ) (q.1.2.2 : ℝ)) w ≤ 0)
    (j_R j_L : Fin k)
    (hv0_qR : dotFin (evalVec j_R (y_star : ℝ) 1) v0 < (e j_R).toReal * ((x_R + 1 : ℤ) : ℝ))
    (hw_qR : dotFin (evalVec j_R (y_star : ℝ) 1) w ≤ 0)
    (hv0_qL : dotFin (evalVec j_L (y_star : ℝ) 1) v0 < (e j_L).toReal * ((x_L - 1 : ℤ) : ℝ))
    (hw_qL : dotFin (evalVec j_L (y_star : ℝ) 1) w ≤ 0)
    (modeP modeM : LineMode) (lwP lwM : LineWit k)
    (hlineP : LinePairCond e v0 w 1 modeP lwP)
    (hlineM : LinePairCond e v0 w (-1) modeM lwM) :
    ∃ P : Fin k → Halfspace3,
      (∀ x ∈ X, InPoly3 P (ofZ3 x)) ∧
      (∀ y ∈ Y0, ¬ InPoly3 P (ofZ3 y)) ∧
      (∀ x : ℤ, ¬ InPoly3 P (ofZ3 (x, 1, 0))) ∧
      (∀ x : ℤ, ¬ InPoly3 P (ofZ3 (x, -1, 0))) := by
  have heR : e j_R = .pos := by
    have h1 := hv0_X (x_R, y_star, 1) hpR j_R
    simp only [Int.cast_one] at h1
    have hlt : (e j_R).toReal * (x_R : ℝ) < (e j_R).toReal * ((x_R + 1 : ℤ) : ℝ) :=
      lt_of_le_of_lt h1 hv0_qR
    cases h : e j_R with
    | neg => simp [Sign3.toReal, h] at hlt; linarith
    | zero => simp [Sign3.toReal, h] at hlt
    | pos => rfl
  have heL : e j_L = .neg := by
    have h1 := hv0_X (x_L, y_star, 1) hpL j_L
    simp only [Int.cast_one] at h1
    have hlt : (e j_L).toReal * (x_L : ℝ) < (e j_L).toReal * ((x_L - 1 : ℤ) : ℝ) :=
      lt_of_le_of_lt h1 hv0_qL
    cases h : e j_L with
    | neg => rfl
    | zero => simp [Sign3.toReal, h] at hlt
    | pos => simp [Sign3.toReal, h] at hlt; linarith
  have hwR_z0 : ∀ y : ℝ, 0 ≤ dotFin (evalVec j_R y 0) w := by
    have h00 : 0 ≤ w (idxC j_R) := by
      have := hw_X (x0, 0, 0) hx0 j_R; rw [dotFin_evalVec] at this; simp at this; exact this
    have hlo' : 0 ≤ w (idxC j_R) - w (idxB j_R) * (y_min : ℝ) - w (idxG j_R) := by
      have := hw_X (x_lo, y_min, 1) hlo j_R; rw [dotFin_evalVec] at this; simpa using this
    have hhi' : 0 ≤ w (idxC j_R) - w (idxB j_R) * (y_max : ℝ) - w (idxG j_R) := by
      have := hw_X (x_hi, y_max, 1) hhi j_R; rw [dotFin_evalVec] at this; simpa using this
    have hmid_ge : 0 ≤ w (idxC j_R) - w (idxB j_R) * (y_star : ℝ) - w (idxG j_R) := by
      have := hw_X (x_R, y_star, 1) hpR j_R; rw [dotFin_evalVec] at this; simpa using this
    have hmid_le : w (idxC j_R) - w (idxB j_R) * (y_star : ℝ) - w (idxG j_R) ≤ 0 := by
      rw [dotFin_evalVec] at hw_qR; simpa using hw_qR
    have hmid_eq := le_antisymm hmid_le hmid_ge
    have ⟨_, hpos⟩ := interior_vanish_z0_nonneg (w (idxB j_R)) (w (idxG j_R)) (w (idxC j_R))
      y_min y_star y_max hy1 hy2 h00 hlo' hhi' hmid_eq
    intro y; rw [dotFin_evalVec]; simpa using hpos y
  have hwL_z0 : ∀ y : ℝ, 0 ≤ dotFin (evalVec j_L y 0) w := by
    have h00 : 0 ≤ w (idxC j_L) := by
      have := hw_X (x0, 0, 0) hx0 j_L; rw [dotFin_evalVec] at this; simp at this; exact this
    have hlo' : 0 ≤ w (idxC j_L) - w (idxB j_L) * (y_min : ℝ) - w (idxG j_L) := by
      have := hw_X (x_lo, y_min, 1) hlo j_L; rw [dotFin_evalVec] at this; simpa using this
    have hhi' : 0 ≤ w (idxC j_L) - w (idxB j_L) * (y_max : ℝ) - w (idxG j_L) := by
      have := hw_X (x_hi, y_max, 1) hhi j_L; rw [dotFin_evalVec] at this; simpa using this
    have hmid_ge : 0 ≤ w (idxC j_L) - w (idxB j_L) * (y_star : ℝ) - w (idxG j_L) := by
      have := hw_X (x_L, y_star, 1) hpL j_L; rw [dotFin_evalVec] at this; simpa using this
    have hmid_le : w (idxC j_L) - w (idxB j_L) * (y_star : ℝ) - w (idxG j_L) ≤ 0 := by
      rw [dotFin_evalVec] at hw_qL; simpa using hw_qL
    have hmid_eq := le_antisymm hmid_le hmid_ge
    have ⟨_, hpos⟩ := interior_vanish_z0_nonneg (w (idxB j_L)) (w (idxG j_L)) (w (idxC j_L))
      y_min y_star y_max hy1 hy2 h00 hlo' hhi' hmid_eq
    intro y; rw [dotFin_evalVec]; simpa using hpos y
  let wStar : Fin (3 * k) → ℝ :=
    packV (fun j => if j = j_R ∨ j = j_L then 0 else w (idxB j))
          (fun j => if j = j_R ∨ j = j_L then 0 else w (idxG j))
          (fun j => if j = j_R ∨ j = j_L then 0 else w (idxC j))
  have hwStar_eval : ∀ (j : Fin k) (y z : ℝ),
      dotFin (evalVec j y z) wStar =
        if j = j_R ∨ j = j_L then 0 else dotFin (evalVec j y z) w := by
    intro j y z
    rw [dotFin_evalVec, dotFin_evalVec]
    simp only [wStar, packV_B, packV_G, packV_C]
    split_ifs <;> ring
  let Bmax : ℝ := ∑ j : Fin k,
    (|dotFin (evalVec j 1 0) v0| + |dotFin (evalVec j (-1) 0) v0|)
  have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => by positivity
  let t : ℝ := Bmax + |dotFin (evalVec j_R 1 0) v0| + |dotFin (evalVec j_R (-1) 0) v0| +
    |dotFin (evalVec j_L 1 0) v0| + |dotFin (evalVec j_L (-1) 0) v0| + 1
  have ht_pos : 0 < t := by positivity
  let vt : Fin (3 * k) → ℝ := fun idx => v0 idx + t * wStar idx
  have hvt_eval : ∀ (j : Fin k) (y z : ℝ),
      dotFin (evalVec j y z) vt =
        dotFin (evalVec j y z) v0 + t * dotFin (evalVec j y z) wStar := by
    intro j y z
    rw [dotFin_evalVec, dotFin_evalVec, dotFin_evalVec]
    dsimp [vt]; ring
  let P : Fin k → Halfspace3 := fun j =>
    ⟨((e j).toReal, vt (idxB j), vt (idxG j)), vt (idxC j)⟩
  have hPsat : ∀ (j : Fin k) (x y z : ℝ),
      (P j).sat (x, y, z) ↔ (e j).toReal * x ≤ dotFin (evalVec j y z) vt := by
    intro j x y z
    simp only [P, Halfspace3.sat, dot3, dotFin_evalVec]
    constructor <;> intro h <;> linarith
  have hline_kill : ∀ (s : ℤ) (sR : ℝ) (hsR : (s : ℝ) = sR) (hs : sR = 1 ∨ sR = -1)
      (mode : LineMode) (lw : LineWit k),
      LinePairCond e v0 w sR mode lw →
      ∀ x : ℤ, ¬ InPoly3 P (ofZ3 (x, s, 0)) := by
    intro s sR hsR hs mode lw hcond x hPx
    have hPx' : ∀ j : Fin k, (e j).toReal * (x : ℝ) ≤ dotFin (evalVec j sR 0) vt := by
      intro j
      have := hPx j
      simp only [ofZ3, Int.cast_zero, hsR] at this
      exact (hPsat j (x : ℝ) sR 0).mp this
    have hbound_j : ∀ j : Fin k, |dotFin (evalVec j sR 0) v0| ≤ Bmax := by
      intro j
      have h1 : |dotFin (evalVec j 1 0) v0| + |dotFin (evalVec j (-1) 0) v0| ≤ Bmax :=
        Finset.single_le_sum (f := fun j' : Fin k =>
          |dotFin (evalVec j' 1 0) v0| + |dotFin (evalVec j' (-1) 0) v0|)
          (fun _ _ => by positivity) (Finset.mem_univ j)
      rcases hs with rfl | rfl
      · linarith [abs_nonneg (dotFin (evalVec j (-1) 0) v0)]
      · linarith [abs_nonneg (dotFin (evalVec j 1 0) v0)]
    have hw_z0_spec : ∀ j : Fin k, j = j_R ∨ j = j_L → 0 ≤ dotFin (evalVec j sR 0) w := by
      intro j hj; rcases hj with rfl | rfl; exact hwR_z0 sR; exact hwL_z0 sR
    cases mode with
    | empty =>
      cases lw with
      | emp ew =>
        cases ew with
        | zero j =>
          rcases hcond with ⟨hej, hv0, hww⟩
          have hj := hPx' j
          rw [hej, Sign3.toReal, zero_mul, hvt_eval, hwStar_eval] at hj
          split_ifs at hj <;> nlinarith
        | pair j1 j2 =>
          rcases hcond with ⟨he1, he2, hv0, hww⟩
          have hj1 := hPx' j1
          have hj2 := hPx' j2
          rw [he1, Sign3.toReal, one_mul, hvt_eval] at hj1
          rw [he2, Sign3.toReal, neg_mul, one_mul, hvt_eval] at hj2
          have hsum_wStar : dotFin (evalVec j1 sR 0) wStar +
              dotFin (evalVec j2 sR 0) wStar ≤ 0 := by
            rw [hwStar_eval, hwStar_eval]
            split_ifs with h1 h2 h2
            · linarith
            · have := hw_z0_spec j1 h1; linarith
            · have := hw_z0_spec j2 h2; linarith
            · exact hww
          nlinarith
      | gap _ _ => exact hcond
      | push _ => exact hcond
    | gap n0 =>
      cases lw with
      | gap jLo jHi =>
        rcases hcond with ⟨heLo, heHi, hv0Lo, hwLo, hv0Hi, hwHi⟩
        by_cases hle : x ≤ n0
        · have hj := hPx' jLo
          rw [heLo, Sign3.toReal, neg_mul, one_mul, hvt_eval, hwStar_eval] at hj
          have hxR : (x : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast hle
          split_ifs at hj <;> nlinarith
        · have hj := hPx' jHi
          rw [heHi, Sign3.toReal, one_mul, hvt_eval, hwStar_eval] at hj
          have hxR : ((n0 + 1 : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show n0 + 1 ≤ x by omega)
          split_ifs at hj <;> nlinarith
      | emp _ => exact hcond
      | push _ => exact hcond
    | pushRight =>
      cases lw with
      | push j =>
        rcases hcond with ⟨hej, hww⟩
        have hj_not : ¬ (j = j_R ∨ j = j_L) := by
          intro hmem; have := hw_z0_spec j hmem; linarith
        have hj := hPx' j
        have hR := hPx' j_R
        rw [hej, Sign3.toReal, neg_mul, one_mul, hvt_eval, hwStar_eval,
          ite_eq_right_iff.mpr (fun h => (hj_not h).elim)] at hj
        rw [heR, Sign3.toReal, one_mul, hvt_eval, hwStar_eval,
          ite_eq_left_iff.mpr (fun h => (h (Or.inl rfl)).elim)] at hR
        have hb1 : dotFin (evalVec j sR 0) v0 ≤ Bmax :=
          le_trans (le_abs_self _) (hbound_j j)
        have hb2 : dotFin (evalVec j_R sR 0) v0 ≤
            |dotFin (evalVec j_R 1 0) v0| + |dotFin (evalVec j_R (-1) 0) v0| := by
          rcases hs with rfl | rfl
          · linarith [le_abs_self (dotFin (evalVec j_R 1 0) v0),
              abs_nonneg (dotFin (evalVec j_R (-1) 0) v0)]
          · linarith [le_abs_self (dotFin (evalVec j_R (-1) 0) v0),
              abs_nonneg (dotFin (evalVec j_R 1 0) v0)]
        have ht_ge : Bmax + |dotFin (evalVec j_R 1 0) v0| + |dotFin (evalVec j_R (-1) 0) v0| + 1 ≤ t := by
          dsimp [t]; linarith [abs_nonneg (dotFin (evalVec j_L 1 0) v0),
            abs_nonneg (dotFin (evalVec j_L (-1) 0) v0)]
        nlinarith
      | emp _ => exact hcond
      | gap _ _ => exact hcond
    | pushLeft =>
      cases lw with
      | push j =>
        rcases hcond with ⟨hej, hww⟩
        have hj_not : ¬ (j = j_R ∨ j = j_L) := by
          intro hmem; have := hw_z0_spec j hmem; linarith
        have hj := hPx' j
        have hL := hPx' j_L
        rw [hej, Sign3.toReal, one_mul, hvt_eval, hwStar_eval,
          ite_eq_right_iff.mpr (fun h => (hj_not h).elim)] at hj
        rw [heL, Sign3.toReal, neg_mul, one_mul, hvt_eval, hwStar_eval,
          ite_eq_left_iff.mpr (fun h => (h (Or.inr rfl)).elim)] at hL
        have hb1 : dotFin (evalVec j sR 0) v0 ≤ Bmax :=
          le_trans (le_abs_self _) (hbound_j j)
        have hb2 : dotFin (evalVec j_L sR 0) v0 ≤
            |dotFin (evalVec j_L 1 0) v0| + |dotFin (evalVec j_L (-1) 0) v0| := by
          rcases hs with rfl | rfl
          · linarith [le_abs_self (dotFin (evalVec j_L 1 0) v0),
              abs_nonneg (dotFin (evalVec j_L (-1) 0) v0)]
          · linarith [le_abs_self (dotFin (evalVec j_L (-1) 0) v0),
              abs_nonneg (dotFin (evalVec j_L 1 0) v0)]
        have ht_ge : Bmax + |dotFin (evalVec j_L 1 0) v0| + |dotFin (evalVec j_L (-1) 0) v0| + 1 ≤ t := by
          dsimp [t]; linarith [abs_nonneg (dotFin (evalVec j_R 1 0) v0),
            abs_nonneg (dotFin (evalVec j_R (-1) 0) v0)]
        nlinarith
      | emp _ => exact hcond
      | gap _ _ => exact hcond
  refine ⟨P, ?_, ?_,
    hline_kill 1 1 (by norm_num) (Or.inl rfl) modeP lwP hlineP,
    hline_kill (-1) (-1) (by norm_num) (Or.inr rfl) modeM lwM hlineM⟩
  · intro x hx j
    rw [ofZ3, hPsat, hvt_eval, hwStar_eval]
    have h0 := hv0_X x hx j
    have hw := hw_X x hx j
    split_ifs <;> nlinarith
  · intro y hy hPy
    let q : {z : Z3 // z ∈ Y0} := ⟨y, hy⟩
    have hj := (hPsat (σ q) (y.1 : ℝ) (y.2.1 : ℝ) (y.2.2 : ℝ)).mp (hPy (σ q))
    rw [hvt_eval, hwStar_eval] at hj
    have h0 := hv0_Y0 q
    have hw := hw_Y0 q
    split_ifs at hj <;> nlinarith

/-- **Case 6b (Crown Theorem of AHS Conjecture 10)**:
    Parallel-line local-to-global theorem for width-1 type-`(2,1)` sets with `y_max - y_min ≥ 2`. -/
theorem case6b_parallel_lines_local_to_global
    (X Y0 : Finset Z3) (k : ℕ)
    (x0 : ℤ) (hx0 : (x0, 0, 0) ∈ X)
    (y_min y_star y_max : ℤ) (hy1 : y_min < y_star) (hy2 : y_star < y_max)
    (x_lo x_mid x_hi : ℤ)
    (hlo : (x_lo, y_min, 1) ∈ X)
    (hmid : (x_mid, y_star, 1) ∈ X)
    (hhi : (x_hi, y_max, 1) ∈ X)
    (hY0_disj : ∀ y ∈ Y0, y ∉ X)
    (hLp_disj : ∀ x : ℤ, (x, 1, 0) ∉ X)
    (hLm_disj : ∀ x : ℤ, (x, -1, 0) ∉ X)
    (h_loc : ∀ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) → ∃ P : Fin k → Halfspace3, Separates3 X Y P) :
    ∃ P : Fin k → Halfspace3,
      (∀ x ∈ X, InPoly3 P (ofZ3 x)) ∧
      (∀ y ∈ Y0, ¬ InPoly3 P (ofZ3 y)) ∧
      (∀ x : ℤ, ¬ InPoly3 P (ofZ3 (x, 1, 0))) ∧
      (∀ x : ℤ, ¬ InPoly3 P (ofZ3 (x, -1, 0))) := by
  classical
  let rowX : Finset ℤ := (X.filter fun p => p.2.1 = y_star ∧ p.2.2 = 1).image Prod.fst
  have hrow_ne : rowX.Nonempty := ⟨x_mid, Finset.mem_image.mpr
    ⟨(x_mid, y_star, 1), Finset.mem_filter.mpr ⟨hmid, rfl, rfl⟩, rfl⟩⟩
  let x_R : ℤ := rowX.max' hrow_ne
  let x_L : ℤ := rowX.min' hrow_ne
  have hpR : (x_R, y_star, 1) ∈ X := by
    have hm := Finset.max'_mem rowX hrow_ne
    rcases Finset.mem_image.mp hm with ⟨p, hp, hpx⟩
    rcases Finset.mem_filter.mp hp with ⟨hpX, hpy, hpz⟩
    convert hpX using 1
    exact Prod.ext hpx.symm (Prod.ext hpy.symm hpz.symm)
  have hqR_not : (x_R + 1, y_star, 1) ∉ X := by
    intro hmem
    have : x_R + 1 ∈ rowX := Finset.mem_image.mpr
      ⟨(x_R + 1, y_star, 1), Finset.mem_filter.mpr ⟨hmem, rfl, rfl⟩, rfl⟩
    have := Finset.le_max' rowX (x_R + 1) this
    omega
  have hpL : (x_L, y_star, 1) ∈ X := by
    have hm := Finset.min'_mem rowX hrow_ne
    rcases Finset.mem_image.mp hm with ⟨p, hp, hpx⟩
    rcases Finset.mem_filter.mp hp with ⟨hpX, hpy, hpz⟩
    convert hpX using 1
    exact Prod.ext hpx.symm (Prod.ext hpy.symm hpz.symm)
  have hqL_not : (x_L - 1, y_star, 1) ∉ X := by
    intro hmem
    have : x_L - 1 ∈ rowX := Finset.mem_image.mpr
      ⟨(x_L - 1, y_star, 1), Finset.mem_filter.mpr ⟨hmem, rfl, rfl⟩, rfl⟩
    have := Finset.min'_le rowX (x_L - 1) this
    omega
  let YN (N : ℕ) : Finset Z3 :=
    Y0 ∪ {(x_R + 1, y_star, 1), (x_L - 1, y_star, 1)} ∪
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun x => (x, 1, 0)) ∪
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun x => (x, -1, 0))
  have hYN_disj : ∀ N, ∀ y ∈ YN N, y ∉ X := by
    intro N y hy
    simp only [YN, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hy
    rcases hy with (((hy0 | (rfl | rfl)) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩)
    · exact hY0_disj y hy0
    · exact hqR_not
    · exact hqL_not
    · exact hLp_disj x
    · exact hLm_disj x
  choose P hP using fun N => h_loc (YN N) (hYN_disj N)
  have hP_X : ∀ N : ℕ, ∀ x ∈ X, InPoly3 (P N) (ofZ3 x) := fun N => (hP N).1
  have hP_Y0 : ∀ N : ℕ, ∀ y ∈ Y0, ¬ InPoly3 (P N) (ofZ3 y) := fun N y hy =>
    (hP N).2 y (by simp [YN, hy]) (hY0_disj y hy)
  have hP_qR : ∀ N : ℕ, ¬ InPoly3 (P N) (ofZ3 (x_R + 1, y_star, 1)) := fun N =>
    (hP N).2 _ (by simp [YN]) hqR_not
  have hP_qL : ∀ N : ℕ, ¬ InPoly3 (P N) (ofZ3 (x_L - 1, y_star, 1)) := fun N =>
    (hP N).2 _ (by simp [YN]) hqL_not
  have hP_Lp : ∀ (N : ℕ) (x : ℤ), -(N : ℤ) ≤ x → x ≤ (N : ℤ) → ¬ InPoly3 (P N) (ofZ3 (x, 1, 0)) :=
    fun N x hx1 hx2 =>
      (hP N).2 _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hx1, hx2⟩, rfl⟩))) (hLp_disj x)
  have hP_Lm : ∀ (N : ℕ) (x : ℤ), -(N : ℤ) ≤ x → x ≤ (N : ℤ) → ¬ InPoly3 (P N) (ofZ3 (x, -1, 0)) :=
    fun N x hx1 hx2 =>
      (hP N).2 _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hx1, hx2⟩, rfl⟩)) (hLm_disj x)
  rcases classify_line_seq_hereditary P 1 hP_Lp (fun _ => True) (fun M => ⟨M, le_rfl, trivial⟩) with
    ⟨modeP, S1, _, hS1_unb, hmodeP⟩
  rcases classify_line_seq_hereditary P (-1) hP_Lm S1 hS1_unb with
    ⟨modeM, S2, hS2_sub, hS2_unb, hmodeM⟩
  have hnorm : ∀ N (j : Fin k), ∃ (e : Sign3) (β γ b : ℝ),
      ∀ p : R3, (P N j).sat p ↔ e.toReal * p.1 + β * p.2.1 + γ * p.2.2 ≤ b :=
    fun N j => normalize_halfspace_x (P N j)
  let eN : ℕ → Fin k → Sign3 := fun N j => Classical.choose (hnorm N j)
  let βN : ℕ → Fin k → ℝ := fun N j => Classical.choose (Classical.choose_spec (hnorm N j))
  let γN : ℕ → Fin k → ℝ := fun N j =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hnorm N j)))
  let bN : ℕ → Fin k → ℝ := fun N j =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnorm N j))))
  let vN : ℕ → Fin (3 * k) → ℝ := fun N => packV (βN N) (γN N) (bN N)
  have hvN_iff : ∀ N (j : Fin k) (p : R3),
      (P N j).sat p ↔ (eN N j).toReal * p.1 ≤ dotFin (evalVec j p.2.1 p.2.2) (vN N) := by
    intro N j p
    have hsp := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnorm N j)))) p
    rw [hsp, dotFin_evalVec]
    simp only [vN, packV_B, packV_G, packV_C]
    constructor <;> intro h <;> linarith
  have hpick_sep : ∀ (N : ℕ) (q : Z3), ¬ InPoly3 (P N) (ofZ3 q) →
      ∃ j : Fin k, dotFin (evalVec j (q.2.1 : ℝ) (q.2.2 : ℝ)) (vN N) < (eN N j).toReal * (q.1 : ℝ) := by
    intro N q hnot
    unfold InPoly3 at hnot; push Not at hnot
    rcases hnot with ⟨j, hj⟩
    rw [ofZ3, hvN_iff] at hj
    exact ⟨j, lt_of_not_ge hj⟩
  have hline_wit_exists : ∀ (s : ℤ) (sR : ℝ) (hsR : (s : ℝ) = sR) (mode : LineMode) (S' : ℕ → Prop),
      (match mode with
        | .empty => ∀ N, S' N → ∀ x : ℝ, ¬ InPoly3 (P N) (x, (s : ℝ), 0)
        | .gap n0 => ∀ N, S' N →
            ¬ InPoly3 (P N) (ofZ3 (n0, s, 0)) ∧ ¬ InPoly3 (P N) (ofZ3 (n0 + 1, s, 0)) ∧
            (∃ t : ℝ, (n0 : ℝ) < t ∧ t < (n0 + 1 : ℝ) ∧ InPoly3 (P N) (t, (s : ℝ), 0))
        | .pushRight => ∀ B : ℕ, ∃ M_B : ℕ, ∀ N : ℕ, M_B ≤ N → S' N →
            (∃ t : ℝ, (B : ℝ) < t ∧ InPoly3 (P N) (t, (s : ℝ), 0)) ∧
            ¬ InPoly3 (P N) (ofZ3 ((B : ℤ), s, 0))
        | .pushLeft => ∀ B : ℕ, ∃ M_B : ℕ, ∀ N : ℕ, M_B ≤ N → S' N →
            (∃ t : ℝ, t < -(B : ℝ) ∧ InPoly3 (P N) (t, (s : ℝ), 0)) ∧
            ¬ InPoly3 (P N) (ofZ3 (-(B : ℤ), s, 0))) →
      ∀ B : ℕ, ∃ M_B : ℕ, ∀ N : ℕ, M_B ≤ N → S' N →
        ∃ lw : LineWit k, LineCond (eN N) (vN N) sR B mode lw := by
    intro s sR hsR mode S' hmode B
    cases mode with
    | empty =>
      refine ⟨0, fun N _ hSN => ?_⟩
      have hemp : ∀ x : ℝ, ¬ ∀ j : Fin k, (eN N j).toReal * x ≤ dotFin (evalVec j sR 0) (vN N) := by
        intro x hall; apply hmode N hSN x
        intro j; rw [hsR]; exact (hvN_iff N j (x, sR, 0)).mpr (hall j)
      rcases empty_line_witness (eN N) (fun j => dotFin (evalVec j sR 0) (vN N)) hemp with
        ⟨j, hj0, hglt⟩ | ⟨j1, j2, hj1, hj2, hglt⟩
      · exact ⟨.emp (.zero j), hj0, hglt⟩
      · exact ⟨.emp (.pair j1 j2), hj1, hj2, hglt⟩
    | gap n0 =>
      refine ⟨0, fun N _ hSN => ?_⟩
      rcases hmode N hSN with ⟨hnot0, hnot1, t, ht0, ht1, hPt⟩
      rcases hpick_sep N (n0, s, 0) hnot0 with ⟨jLo, hjLo⟩
      rcases hpick_sep N (n0 + 1, s, 0) hnot1 with ⟨jHi, hjHi⟩
      simp only [Int.cast_zero, hsR] at hjLo hjHi
      have hPtLo := (hvN_iff N jLo (t, (s : ℝ), 0)).mp (hPt jLo)
      have hPtHi := (hvN_iff N jHi (t, (s : ℝ), 0)).mp (hPt jHi)
      simp only [hsR] at hPtLo hPtHi
      have heLo : eN N jLo = .neg := by
        have hlt : (eN N jLo).toReal * t < (eN N jLo).toReal * (n0 : ℝ) := lt_of_le_of_lt hPtLo hjLo
        cases h : eN N jLo with
        | neg => rfl
        | zero => simp [Sign3.toReal, h] at hlt
        | pos => simp [Sign3.toReal, h] at hlt; linarith
      have heHi : eN N jHi = .pos := by
        have hlt : (eN N jHi).toReal * t < (eN N jHi).toReal * ((n0 + 1 : ℤ) : ℝ) :=
          lt_of_le_of_lt hPtHi hjHi
        cases h : eN N jHi with
        | neg => simp [Sign3.toReal, h] at hlt; linarith
        | zero => simp [Sign3.toReal, h] at hlt
        | pos => rfl
      refine ⟨.gap jLo jHi, heLo, heHi, ?_, ?_⟩
      · simpa [heLo, Sign3.toReal] using hjLo
      · simpa [heHi, Sign3.toReal] using hjHi
    | pushRight =>
      rcases hmode B with ⟨M_B, hMB⟩
      refine ⟨M_B, fun N hMN hSN => ?_⟩
      rcases hMB N hMN hSN with ⟨⟨t, htB, hPt⟩, hnotB⟩
      rcases hpick_sep N ((B : ℤ), s, 0) hnotB with ⟨j, hj⟩
      simp only [Int.cast_zero, Int.cast_natCast, hsR] at hj
      have hPtj := (hvN_iff N j (t, (s : ℝ), 0)).mp (hPt j)
      simp only [hsR] at hPtj
      have hej : eN N j = .neg := by
        have hlt : (eN N j).toReal * t < (eN N j).toReal * (B : ℝ) := lt_of_le_of_lt hPtj hj
        cases h : eN N j with
        | neg => rfl
        | zero => simp [Sign3.toReal, h] at hlt
        | pos => simp [Sign3.toReal, h] at hlt; linarith
      refine ⟨.push j, hej, ?_⟩
      simpa [hej, Sign3.toReal] using hj
    | pushLeft =>
      rcases hmode B with ⟨M_B, hMB⟩
      refine ⟨M_B, fun N hMN hSN => ?_⟩
      rcases hMB N hMN hSN with ⟨⟨t, htB, hPt⟩, hnotB⟩
      rcases hpick_sep N (-(B : ℤ), s, 0) hnotB with ⟨j, hj⟩
      simp only [Int.cast_zero, Int.cast_neg, Int.cast_natCast, hsR] at hj
      have hPtj := (hvN_iff N j (t, (s : ℝ), 0)).mp (hPt j)
      simp only [hsR] at hPtj
      have hej : eN N j = .pos := by
        have hlt : (eN N j).toReal * t < (eN N j).toReal * -(B : ℝ) := lt_of_le_of_lt hPtj hj
        cases h : eN N j with
        | neg => simp [Sign3.toReal, h] at hlt; linarith
        | zero => simp [Sign3.toReal, h] at hlt
        | pos => rfl
      refine ⟨.push j, hej, ?_⟩
      simpa [hej, Sign3.toReal] using hj
  have hwitP := hline_wit_exists 1 1 (by norm_num) modeP S2 (by
    cases modeP with
    | empty => intro N hS2N; exact hmodeP N (hS2_sub N hS2N)
    | gap n0 => intro N hS2N; exact hmodeP N (hS2_sub N hS2N)
    | pushRight => intro B; rcases hmodeP B with ⟨MB, hMB⟩; exact ⟨MB, fun N h1 h2 => hMB N h1 (hS2_sub N h2)⟩
    | pushLeft => intro B; rcases hmodeP B with ⟨MB, hMB⟩; exact ⟨MB, fun N h1 h2 => hMB N h1 (hS2_sub N h2)⟩)
  have hwitM := hline_wit_exists (-1) (-1) (by norm_num) modeM S2 hmodeM
  let Config := (Fin k → Sign3) × ({q : Z3 // q ∈ Y0} → Fin k) × Fin k × Fin k × LineWit k × LineWit k
  have hB_sol : ∀ B : ℕ, ∃ (N : ℕ) (cfg : Config),
      (cfg.1 = eN N) ∧
      (∀ q : {q : Z3 // q ∈ Y0},
        dotFin (evalVec (cfg.2.1 q) (q.1.2.1 : ℝ) (q.1.2.2 : ℝ)) (vN N) <
          (cfg.1 (cfg.2.1 q)).toReal * (q.1.1 : ℝ)) ∧
      (dotFin (evalVec cfg.2.2.1 (y_star : ℝ) 1) (vN N) <
        (cfg.1 cfg.2.2.1).toReal * ((x_R + 1 : ℤ) : ℝ)) ∧
      (dotFin (evalVec cfg.2.2.2.1 (y_star : ℝ) 1) (vN N) <
        (cfg.1 cfg.2.2.2.1).toReal * ((x_L - 1 : ℤ) : ℝ)) ∧
      LineCond cfg.1 (vN N) 1 B modeP cfg.2.2.2.2.1 ∧
      LineCond cfg.1 (vN N) (-1) B modeM cfg.2.2.2.2.2 := by
    intro B
    rcases hwitP B with ⟨MP, hMP⟩
    rcases hwitM B with ⟨MM, hMM⟩
    rcases hS2_unb (max MP MM) with ⟨N, hN, hS2N⟩
    rcases hMP N (le_trans (le_max_left _ _) hN) hS2N with ⟨lwP, hlwP⟩
    rcases hMM N (le_trans (le_max_right _ _) hN) hS2N with ⟨lwM, hlwM⟩
    choose σN hσN using fun q : {q : Z3 // q ∈ Y0} => hpick_sep N q.1 (hP_Y0 N q.1 q.2)
    rcases hpick_sep N (x_R + 1, y_star, 1) (hP_qR N) with ⟨jR, hjR⟩
    rcases hpick_sep N (x_L - 1, y_star, 1) (hP_qL N) with ⟨jL, hjL⟩
    simp only [Int.cast_one] at hjR hjL
    exact ⟨N, (eN N, σN, jR, jL, lwP, lwM), rfl, hσN, hjR, hjL, hlwP, hlwM⟩
  choose NB cfgB hcfgB using hB_sol
  rcases unbounded_pigeonhole (fun _ => True) (fun M => ⟨M, le_rfl, trivial⟩) cfgB with
    ⟨⟨e, σ, j_R, j_L, lwP, lwM⟩, hcfg_unb⟩
  rcases hcfg_unb 0 with ⟨B0, _, _, hB0_eq⟩
  let v0 : Fin (3 * k) → ℝ := vN (NB B0)
  have hB0 := hcfgB B0
  rw [hB0_eq] at hB0
  rcases hB0 with ⟨he0, hσ0, hjR0, hjL0, hlwP0, hlwM0⟩
  let L1_X : List ((Fin (3 * k) → ℝ) × ℝ) :=
    X.toList.flatMap fun x => (List.finRange k).map fun j =>
      (evalVec j (x.2.1 : ℝ) (x.2.2 : ℝ), (e j).toReal * (x.1 : ℝ))
  let L1_Y0 : List ((Fin (3 * k) → ℝ) × ℝ) :=
    (Finset.univ : Finset {q : Z3 // q ∈ Y0}).toList.map fun q =>
      (negVec (evalVec (σ q) (q.1.2.1 : ℝ) (q.1.2.2 : ℝ)), -(e (σ q)).toReal * (q.1.1 : ℝ))
  let L1_RL : List ((Fin (3 * k) → ℝ) × ℝ) :=
    [(negVec (evalVec j_R (y_star : ℝ) 1), -(e j_R).toReal * ((x_R + 1 : ℤ) : ℝ)),
     (negVec (evalVec j_L (y_star : ℝ) 1), -(e j_L).toReal * ((x_L - 1 : ℤ) : ℝ))]
  let L1 : List ((Fin (3 * k) → ℝ) × ℝ) :=
    L1_X ++ L1_Y0 ++ L1_RL ++ lineConstraintsL1 1 modeP lwP ++ lineConstraintsL1 (-1) modeM lwM
  let L2 : List (Fin (3 * k) → ℝ) :=
    lineConstraintsL2 1 modeP lwP ++ lineConstraintsL2 (-1) modeM lwM
  have hfeas : ∀ M : ℝ, ∃ v : Fin (3 * k) → ℝ,
      (∀ p ∈ L1, p.2 ≤ dotFin p.1 v) ∧ (∀ ℓ ∈ L2, M ≤ dotFin ℓ v) := by
    intro M
    let Btarget : ℕ := max 0 (Int.toNat ⌈M⌉)
    rcases hcfg_unb Btarget with ⟨B, hBM, _, hBeq⟩
    have hB_ge_M : M ≤ (B : ℝ) := by
      have h1 : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
      have h2 : (⌈M⌉ : ℝ) ≤ (Int.toNat ⌈M⌉ : ℝ) := by exact_mod_cast Int.self_le_toNat ⌈M⌉
      have h3 : (Int.toNat ⌈M⌉ : ℝ) ≤ (Btarget : ℝ) := by exact_mod_cast le_max_right 0 (Int.toNat ⌈M⌉)
      have h4 : (Btarget : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBM
      linarith
    have hspec := hcfgB B
    rw [hBeq] at hspec
    rcases hspec with ⟨heB, hσB, hjRB, hjLB, hlwPB, hlwMB⟩
    refine ⟨vN (NB B), ?_, ?_⟩
    · intro p hp
      simp only [L1, List.mem_append] at hp
      rcases hp with ((((hpX | hpY0) | hpRL) | hpP) | hpM)
      · simp only [L1_X, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hpX
        rcases hpX with ⟨x, hxX, j, _, rfl⟩
        have hsat := (hvN_iff (NB B) j (ofZ3 x)).mp (hP_X (NB B) x hxX j)
        have heBj : eN (NB B) j = e j := by rw [← heB]
        simpa [ofZ3, heBj] using hsat
      · simp only [L1_Y0, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hpY0
        rcases hpY0 with ⟨q, rfl⟩
        rw [dotFin_negVec]; linarith [hσB q]
      · simp only [L1_RL, List.mem_cons, List.not_mem_nil, or_false] at hpRL
        rcases hpRL with rfl | rfl <;> (rw [dotFin_negVec]; linarith)
      · exact lineConstraintsL1_sat e (vN (NB B)) 1 B modeP lwP hlwPB p hpP
      · exact lineConstraintsL1_sat e (vN (NB B)) (-1) B modeM lwM hlwMB p hpM
    · intro ℓ hℓ
      simp only [L2, List.mem_append] at hℓ
      rcases hℓ with hℓP | hℓM
      · exact lineConstraintsL2_sat e (vN (NB B)) 1 B M hB_ge_M modeP lwP hlwPB ℓ hℓP
      · exact lineConstraintsL2_sat e (vN (NB B)) (-1) B M hB_ge_M modeM lwM hlwMB ℓ hℓM
  rcases fm_asymptotic_recession L1 L2 hfeas with ⟨w, hw1, hw2⟩
  have hv0_X : ∀ x ∈ X, ∀ j : Fin k,
      (e j).toReal * (x.1 : ℝ) ≤ dotFin (evalVec j (x.2.1 : ℝ) (x.2.2 : ℝ)) v0 := by
    intro x hx j
    have hsat := (hvN_iff (NB B0) j (ofZ3 x)).mp (hP_X (NB B0) x hx j)
    have he0j : eN (NB B0) j = e j := by rw [← he0]
    simpa [v0, ofZ3, he0j] using hsat
  have hw_X : ∀ x ∈ X, ∀ j : Fin k, 0 ≤ dotFin (evalVec j (x.2.1 : ℝ) (x.2.2 : ℝ)) w := by
    intro x hx j
    have hmem : (evalVec j (x.2.1 : ℝ) (x.2.2 : ℝ), (e j).toReal * (x.1 : ℝ)) ∈ L1 := by
      simp only [L1, L1_X, List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, j, List.mem_finRange j, rfl⟩)))
    exact hw1 _ hmem
  have hw_Y0 : ∀ q : {q : Z3 // q ∈ Y0},
      dotFin (evalVec (σ q) (q.1.2.1 : ℝ) (q.1.2.2 : ℝ)) w ≤ 0 := by
    intro q
    have hmem : (negVec (evalVec (σ q) (q.1.2.1 : ℝ) (q.1.2.2 : ℝ)),
        -(e (σ q)).toReal * (q.1.1 : ℝ)) ∈ L1 := by
      simp only [L1, L1_Y0, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨q, trivial, rfl⟩)))
    have := hw1 _ hmem; rw [dotFin_negVec] at this; linarith
  have hw_qR : dotFin (evalVec j_R (y_star : ℝ) 1) w ≤ 0 := by
    have hmem : (negVec (evalVec j_R (y_star : ℝ) 1),
        -(e j_R).toReal * ((x_R + 1 : ℤ) : ℝ)) ∈ L1 := by simp [L1, L1_RL]
    have := hw1 _ hmem; rw [dotFin_negVec] at this; linarith
  have hw_qL : dotFin (evalVec j_L (y_star : ℝ) 1) w ≤ 0 := by
    have hmem : (negVec (evalVec j_L (y_star : ℝ) 1),
        -(e j_L).toReal * ((x_L - 1 : ℤ) : ℝ)) ∈ L1 := by simp [L1, L1_RL]
    have := hw1 _ hmem; rw [dotFin_negVec] at this; linarith
  have hlineP : LinePairCond e v0 w 1 modeP lwP :=
    linePairCond_of_fm e v0 w 1 B0 modeP lwP hlwP0
      (fun p hp => hw1 p (by simp [L1, hp]))
      (fun ℓ hℓ => hw2 ℓ (by simp [L2, hℓ]))
  have hlineM : LinePairCond e v0 w (-1) modeM lwM :=
    linePairCond_of_fm e v0 w (-1) B0 modeM lwM hlwM0
      (fun p hp => hw1 p (by simp [L1, hp]))
      (fun ℓ hℓ => hw2 ℓ (by simp [L2, hℓ]))
  exact case6b_zeroing_construction X Y0 k x0 hx0 y_min y_star y_max hy1 hy2
    x_lo x_R x_L x_hi hlo hpR hpL hhi e v0 w hv0_X hw_X σ hσ0 hw_Y0 j_R j_L
    hjR0 hw_qR hjL0 hw_qL modeP modeM lwP lwM hlineP hlineM

#print axioms fm_asymptotic_recession
#print axioms interior_row_exists_on_z1
#print axioms case6a_delta2_prism_rc4
#print axioms case6b_parallel_lines_local_to_global

end AHSC10
