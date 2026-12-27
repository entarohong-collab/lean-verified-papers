/-
Q21HChi.lean -- general inequality `H(X) <= chi(G(X))` for every finite nonempty lattice-convex
set `X ⊆ Z^d` (`d >= 0`):

* `seg_transfer`            : segment separation from `conv S` transfers along `o_i ∈ conv({h_i} ∪ S)`;
* `hull_insert_antisymm`    : `q ∈ conv({p} ∪ S)` and `p ∈ conv({q} ∪ S)` outside `conv S` force `p = q`;
* `exists_observer`         : every lattice point `z ∉ X` dominates an observer `o ∈ conv({z} ∪ X)`;
* `hiding_card_le_coloring` : every hiding set `H` and proper `m`-colouring of `G(X)` satisfy `|H| <= m`;
* `HN_le_chiN`              : `H(X) <= chi(G(X))` whenever `G(X)` admits a finite colouring.
-/
module

public import Q21Data
public import Q21Core
public import Q21Main
public import Q21Ext

@[expose] public section


namespace Q21

lemma seg_transfer {d : ℕ} {S : Set (Fin d → ℝ)} (hS : S.Finite)
    {h1 h2 o1 o2 : Fin d → ℝ}
    (ho1 : o1 ∈ convexHull ℝ (insert h1 S))
    (ho2 : o2 ∈ convexHull ℝ (insert h2 S))
    (h : segment ℝ o1 o2 ∩ convexHull ℝ S = ∅) :
    segment ℝ h1 h2 ∩ convexHull ℝ S = ∅ := by
  rcases S.eq_empty_or_nonempty with rfl | _
  · simp [convexHull_empty]
  have hs_conv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hs_comp : IsCompact (convexHull ℝ S) := Set.Finite.isCompact_convexHull ℝ hS
  have ht_conv : Convex ℝ (segment ℝ o1 o2) := convex_segment o1 o2
  have ht_closed : IsClosed (segment ℝ o1 o2) := by
    rw [← convexHull_pair (𝕜 := ℝ) o1 o2]
    exact (Set.Finite.isCompact_convexHull ℝ ((Set.finite_singleton o2).insert o1)).isClosed
  have hdisj : Disjoint (convexHull ℝ S) (segment ℝ o1 o2) :=
    Set.disjoint_iff_inter_eq_empty.2 (by rw [Set.inter_comm]; exact h)
  obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
    geometric_hahn_banach_compact_closed hs_conv hs_comp ht_conv ht_closed hdisj
  have ho1_gt : u < f o1 := huv.trans (hvf o1 (left_mem_segment ℝ o1 o2))
  have ho2_gt : u < f o2 := huv.trans (hvf o2 (right_mem_segment ℝ o1 o2))
  have hh1_gt : u < f h1 := by
    by_contra hle
    have hle' : f h1 ≤ u := le_of_not_gt hle
    have hsub : insert h1 S ⊆ {x : Fin d → ℝ | f x ≤ u} := by
      rintro x (rfl | hx)
      · exact hle'
      · exact (hfu x (subset_convexHull ℝ S hx)).le
    have hconv_le : Convex ℝ {x : Fin d → ℝ | f x ≤ u} :=
      convex_halfSpace_le f.toLinearMap.isLinear u
    have := convexHull_min hsub hconv_le ho1
    exact absurd this (not_le.2 ho1_gt)
  have hh2_gt : u < f h2 := by
    by_contra hle
    have hle' : f h2 ≤ u := le_of_not_gt hle
    have hsub : insert h2 S ⊆ {x : Fin d → ℝ | f x ≤ u} := by
      rintro x (rfl | hx)
      · exact hle'
      · exact (hfu x (subset_convexHull ℝ S hx)).le
    have hconv_le : Convex ℝ {x : Fin d → ℝ | f x ≤ u} :=
      convex_halfSpace_le f.toLinearMap.isLinear u
    have := convexHull_min hsub hconv_le ho2
    exact absurd this (not_le.2 ho2_gt)
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hzs hzc
  have hz_gt : u < f z :=
    (convex_halfSpace_gt f.toLinearMap.isLinear u).segment_subset hh1_gt hh2_gt hzs
  have hz_lt : f z < u := hfu z hzc
  linarith

private lemma mem_join_of_hull_insert {d : ℕ} {S : Set (Fin d → ℝ)} (hSne : S.Nonempty)
    {p q : Fin d → ℝ} (hq : q ∈ convexHull ℝ (insert p S)) :
    ∃ (t : ℝ) (s : Fin d → ℝ), 0 ≤ t ∧ t ≤ 1 ∧ s ∈ convexHull ℝ S ∧ q = (1 - t) • s + t • p := by
  obtain ⟨s0, hs0⟩ := hSne
  have hs0_hull : s0 ∈ convexHull ℝ S := subset_convexHull ℝ S hs0
  let C : Set (Fin d → ℝ) :=
    {x | ∃ (t : ℝ) (s : Fin d → ℝ), 0 ≤ t ∧ t ≤ 1 ∧ s ∈ convexHull ℝ S ∧ x = (1 - t) • s + t • p}
  have hsub : insert p S ⊆ C := by
    rintro x (rfl | hx)
    · exact ⟨1, s0, by norm_num, by norm_num, hs0_hull, by simp⟩
    · exact ⟨0, x, by norm_num, by norm_num, subset_convexHull ℝ S hx, by simp⟩
  have hconv : Convex ℝ C := by
    rintro x1 ⟨t1, s1, ht1_0, ht1_1, hs1, rfl⟩ x2 ⟨t2, s2, ht2_0, ht2_1, hs2, rfl⟩ a b ha hb hab
    by_cases h1 : 1 - (a * t1 + b * t2) = 0
    · have ht_eq : a * t1 + b * t2 = 1 := by linarith
      have ha1 : a * (1 - t1) = 0 := by nlinarith
      have hb1 : b * (1 - t2) = 0 := by nlinarith
      refine ⟨1, s0, by norm_num, by norm_num, hs0_hull, ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * ((1 - t1) * s1 i + t1 * p i) + b * ((1 - t2) * s2 i + t2 * p i)
          = (a * (1 - t1)) * s1 i + (b * (1 - t2)) * s2 i + (a * t1 + b * t2) * p i := by ring
        _ = 0 * s1 i + 0 * s2 i + 1 * p i := by rw [ha1, hb1, ht_eq]
        _ = (1 - 1) * s0 i + 1 * p i := by ring
    · have hpos : 0 < 1 - (a * t1 + b * t2) := by
        have hle : a * t1 + b * t2 ≤ a * 1 + b * 1 := by nlinarith
        have : 0 ≤ 1 - (a * t1 + b * t2) := by linarith
        exact lt_of_le_of_ne this (Ne.symm h1)
      let w1 := a * (1 - t1) / (1 - (a * t1 + b * t2))
      let w2 := b * (1 - t2) / (1 - (a * t1 + b * t2))
      have hw1 : 0 ≤ w1 := div_nonneg (by nlinarith) hpos.le
      have hw2 : 0 ≤ w2 := div_nonneg (by nlinarith) hpos.le
      have hwsum : w1 + w2 = 1 := by
        dsimp [w1, w2]
        rw [← add_div, div_eq_one_iff_eq hpos.ne']
        linarith
      have hs_mem : w1 • s1 + w2 • s2 ∈ convexHull ℝ S :=
        (convex_convexHull ℝ S) hs1 hs2 hw1 hw2 hwsum
      refine ⟨a * t1 + b * t2, w1 • s1 + w2 • s2, by nlinarith, by nlinarith, hs_mem, ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [w1, w2]
      field_simp [hpos.ne']
      ring
  exact convexHull_min hsub hconv hq

lemma hull_insert_antisymm {d : ℕ} {S : Set (Fin d → ℝ)} (hS : S.Finite)
    {p q : Fin d → ℝ} (hq : q ∉ convexHull ℝ S)
    (h1 : q ∈ convexHull ℝ (insert p S)) (h2 : p ∈ convexHull ℝ (insert q S)) : p = q := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hemp : insert p (∅ : Set (Fin d → ℝ)) = {p} := by ext x; simp
    rw [hemp, convexHull_singleton, Set.mem_singleton_iff] at h1
    exact h1.symm
  obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
    geometric_hahn_banach_compact_closed (convex_convexHull ℝ S) (Set.Finite.isCompact_convexHull ℝ hS)
      (convex_singleton q) isClosed_singleton (Set.disjoint_singleton_right.2 hq)
  have huq : u < f q := huv.trans (hvf q (Set.mem_singleton q))
  obtain ⟨t1, s1, ht1_0, ht1_1, hs1, hq_eq⟩ := mem_join_of_hull_insert hSne h1
  obtain ⟨t2, s2, ht2_0, ht2_1, hs2, hp_eq⟩ := mem_join_of_hull_insert hSne h2
  have hfs1 : f s1 < u := hfu s1 hs1
  have hfs2 : f s2 < u := hfu s2 hs2
  have hfq : f q = (1 - t1) * f s1 + t1 * f p := by
    rw [hq_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hfp : f p = (1 - t2) * f s2 + t2 * f q := by
    rw [hp_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have ht1_eq1 : t1 = 1 := by
    by_contra hne
    have ht1_lt : t1 < 1 := lt_of_le_of_ne ht1_1 hne
    have hfp_le : f p ≤ (1 - t2) * u + t2 * f q := by nlinarith
    have hfq_lt : f q < (1 - t1) * u + t1 * f p := by nlinarith
    have hcomb : f q < (1 - t1 * t2) * u + (t1 * t2) * f q := by nlinarith
    have hprod_lt : t1 * t2 < 1 := by nlinarith
    nlinarith
  rw [ht1_eq1] at hq_eq
  simpa using hq_eq.symm

lemma exists_observer {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : LatticeConvex X)
    {z : Fin d → ℤ} (hz : z ∉ X) :
    ∃ o : Fin d → ℤ, IsObserver X o ∧
      emb o ∈ convexHull ℝ (emb '' ((insert z X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) := by
  classical
  let ZX : Finset (Fin d → ℤ) := insert z X
  let R : ℤ := ∑ p ∈ ZX, ∑ i : Fin d, |p i|
  have hR_nonneg : 0 ≤ R :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hbound_ZX : ∀ p ∈ ZX, ∀ i : Fin d, |p i| ≤ R := by
    intro p hp i
    calc |p i| ≤ ∑ j : Fin d, |p j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (p j)) (Finset.mem_univ i)
      _ ≤ R :=
          Finset.single_le_sum (fun q _ => Finset.sum_nonneg (fun j _ => abs_nonneg (q j))) hp
  let Box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-R) R)
  have hsub_Box : ∀ p : Fin d → ℤ,
      emb p ∈ convexHull ℝ (emb '' (ZX : Set (Fin d → ℤ))) → p ∈ Box := by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hconv_i : Convex ℝ {w : Fin d → ℝ | -(R : ℝ) ≤ w i ∧ w i ≤ (R : ℝ)} := by
      have c1 : Convex ℝ {w : Fin d → ℝ | -(R : ℝ) ≤ (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) w} :=
        convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).isLinear (-(R : ℝ))
      have c2 : Convex ℝ {w : Fin d → ℝ | (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) w ≤ (R : ℝ)} :=
        convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).isLinear (R : ℝ)
      exact c1.inter c2
    have hZX_i : emb '' (ZX : Set (Fin d → ℤ)) ⊆ {w : Fin d → ℝ | -(R : ℝ) ≤ w i ∧ w i ≤ (R : ℝ)} := by
      rintro _ ⟨q, hq, rfl⟩
      have habs : |(q i : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hbound_ZX q hq i
      exact abs_le.1 habs
    have hpi := convexHull_min hZX_i hconv_i hp
    dsimp [emb] at hpi
    exact ⟨by exact_mod_cast hpi.1, by exact_mod_cast hpi.2⟩
  let pts : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun q =>
    Box.filter (fun p => emb p ∈ convexHull ℝ (emb '' ((insert q X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))))
  let Cands : Finset (Fin d → ℤ) := (pts z).filter (fun q => q ∉ X)
  have hz_hull : emb z ∈ convexHull ℝ (emb '' (ZX : Set (Fin d → ℤ))) :=
    subset_convexHull ℝ _ ⟨z, Finset.mem_coe.2 (Finset.mem_insert_self z X), rfl⟩
  have hz_cand : z ∈ Cands :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hsub_Box z hz_hull, hz_hull⟩, hz⟩
  obtain ⟨o, ho_cand, ho_min⟩ := Finset.exists_min_image Cands (fun q => (pts q).card) ⟨z, hz_cand⟩
  have ho_pts : o ∈ pts z := (Finset.mem_filter.1 ho_cand).1
  have ho_notX : o ∉ X := (Finset.mem_filter.1 ho_cand).2
  have ho_in_z : emb o ∈ convexHull ℝ (emb '' (ZX : Set (Fin d → ℤ))) :=
    (Finset.mem_filter.1 ho_pts).2
  have hhull_mono : ∀ {a b : Fin d → ℤ},
      emb a ∈ convexHull ℝ (emb '' ((insert b X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) →
      convexHull ℝ (emb '' ((insert a X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) ⊆
        convexHull ℝ (emb '' ((insert b X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) := by
    intro a b hab
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨q, hq, rfl⟩
    rcases Finset.mem_insert.1 hq with rfl | hqX
    · exact hab
    · exact subset_convexHull ℝ _ ⟨q, Finset.mem_coe.2 (Finset.mem_insert_of_mem hqX), rfl⟩
  refine ⟨o, ⟨ho_notX, ?_⟩, ho_in_z⟩
  intro p hp_in_o
  by_contra hp_not
  have hp_ne_o : p ≠ o := fun h => hp_not (h ▸ Finset.mem_insert_self o X)
  have hp_notX : p ∉ X := fun h => hp_not (Finset.mem_insert_of_mem h)
  have hp_in_z : emb p ∈ convexHull ℝ (emb '' (ZX : Set (Fin d → ℤ))) :=
    hhull_mono ho_in_z hp_in_o
  have hp_cand : p ∈ Cands :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hsub_Box p hp_in_z, hp_in_z⟩, hp_notX⟩
  have hsub_po : pts p ⊆ pts o := by
    intro w hw
    obtain ⟨hwB, hw_in_p⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hwB, hhull_mono hp_in_o hw_in_p⟩
  have ho_self : o ∈ pts o :=
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ho_pts).1,
      subset_convexHull ℝ _ ⟨o, Finset.mem_coe.2 (Finset.mem_insert_self o X), rfl⟩⟩
  have ho_not_ptsp : o ∉ pts p := by
    intro ho_in_ptsp
    have ho_in_p := (Finset.mem_filter.1 ho_in_ptsp).2
    have hSfin : (emb '' (X : Set (Fin d → ℤ))).Finite := (X.finite_toSet).image emb
    have ho_not_hullX : emb o ∉ convexHull ℝ (emb '' (X : Set (Fin d → ℤ))) :=
      fun hh => ho_notX (hX o hh)
    have himg : ∀ q : Fin d → ℤ,
        emb '' ((insert q X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
          insert (emb q) (emb '' (X : Set (Fin d → ℤ))) := by
      intro q; simp [Finset.coe_insert, Set.image_insert_eq]
    rw [himg p] at ho_in_p
    rw [himg o] at hp_in_o
    have heq : emb p = emb o := hull_insert_antisymm hSfin ho_not_hullX ho_in_p hp_in_o
    apply hp_ne_o
    ext i
    have : (p i : ℝ) = (o i : ℝ) := congrFun heq i
    exact_mod_cast this
  have hlt : (pts p).card < (pts o).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub_po, fun heq => ho_not_ptsp (heq ▸ ho_self)⟩)
  exact absurd (ho_min p hp_cand) (not_le.2 hlt)

theorem hiding_card_le_coloring {d m : ℕ} {X H : Finset (Fin d → ℤ)}
    (hX : LatticeConvex X) (hH : IsHidingSet X H)
    {c : (Fin d → ℤ) → Fin m} (hc : IsHidingColoring X m c) : H.card ≤ m := by
  classical
  have hex : ∀ h ∈ H, ∃ o : Fin d → ℤ, IsObserver X o ∧
      emb o ∈ convexHull ℝ (emb '' ((insert h X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) :=
    fun h hh => exists_observer hX (hH.1 h hh)
  choose! obs hobs using hex
  have hSfin : (emb '' (X : Set (Fin d → ℤ))).Finite := (X.finite_toSet).image emb
  have himg : ∀ q : Fin d → ℤ,
      emb '' ((insert q X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
        insert (emb q) (emb '' (X : Set (Fin d → ℤ))) := by
    intro q; simp [Finset.coe_insert, Set.image_insert_eq]
  have hinj : Set.InjOn (fun h => c (obs h)) (H : Set (Fin d → ℤ)) := by
    intro x hx y hy hcol
    by_contra hxy
    have hseg_xy := hH.2 x hx y hy hxy
    obtain ⟨hox_obs, hox_in⟩ := hobs x hx
    obtain ⟨hoy_obs, hoy_in⟩ := hobs y hy
    rw [himg x] at hox_in
    rw [himg y] at hoy_in
    by_cases hoxy : obs x = obs y
    · have hempty : segment ℝ (emb (obs x)) (emb (obs y)) ∩ convexHull ℝ (emb '' (X : Set (Fin d → ℤ))) = ∅ := by
        rw [← hoxy, segment_same]
        ext w
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl hw
        exact hox_obs.1 (hX (obs x) hw)
      have := seg_transfer hSfin hox_in hoy_in hempty
      rw [this] at hseg_xy
      exact Set.not_nonempty_empty hseg_xy
    · have hseg_obs : (segment ℝ (emb (obs x)) (emb (obs y)) ∩
          convexHull ℝ (emb '' (X : Set (Fin d → ℤ)))).Nonempty := by
        by_contra hnot
        rw [Set.not_nonempty_iff_eq_empty] at hnot
        have := seg_transfer hSfin hox_in hoy_in hnot
        rw [this] at hseg_xy
        exact Set.not_nonempty_empty hseg_xy
      exact hc (obs x) (obs y) hox_obs hoy_obs hoxy hseg_obs hcol
  calc H.card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card_of_injOn (fun h => c (obs h)) (fun _ _ => Finset.mem_univ _) hinj
    _ = m := Finset.card_fin m

theorem HN_le_chiN {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : LatticeConvex X)
    (hcol : ∃ (m : ℕ) (c : (Fin d → ℤ) → Fin m), IsHidingColoring X m c) :
    HN X ≤ chiN X := by
  obtain ⟨m0, c0, hc0⟩ := hcol
  have hne_col : ({m | ∃ c : (Fin d → ℤ) → Fin m, IsHidingColoring X m c} : Set ℕ).Nonempty :=
    ⟨m0, c0, hc0⟩
  obtain ⟨c_min, hc_min⟩ := Nat.sInf_mem hne_col
  unfold HN
  apply csSup_le (show ({m | ∃ H : Finset (Fin d → ℤ), IsHidingSet X H ∧ H.card = m} : Set ℕ).Nonempty
    from ⟨0, ∅, isHidingSet_empty X, rfl⟩)
  rintro _ ⟨H, hH, rfl⟩
  exact hiding_card_le_coloring hX hH hc_min

end Q21

#print axioms Q21.seg_transfer
#print axioms Q21.hull_insert_antisymm
#print axioms Q21.exists_observer
#print axioms Q21.hiding_card_le_coloring
#print axioms Q21.HN_le_chiN
