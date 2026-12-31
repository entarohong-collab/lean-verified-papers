/-
Q21Count2.lean -- manuscript v2 (English draft, 19 Dec 2026), section 5:
* `pieceLabel_eq_iff` : groups of the pieces = translates `Π_τ + 4v` of the five sets of Fact C;
* `lemma10`           : two points of one group are separated from `conv X_k` by one open half-space;
* `pieces_count`      : the translates meeting `D` number `5k^2 + 3k` (table of section 5);
* `prop11_colouring`  : a proper colouring of `G(X_k)` with `5k^2 + 3k + 5` colours.
-/
module

public import Q21Data
public import Q21Win
public import Q21Core
public import Q21Main
public import Q21Ext

@[expose] public section


namespace Q21

def pieceLabel (w : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((ptype w.1 w.2 : ℤ), (w.1 - rep1 w.1 w.2) / 4, (w.2 - rep2 w.1 w.2) / 4)

lemma factC_at {rx ry : ℕ} (hrx : rx < 4) (hry : ry < 4) :
    ((pieceRep rx ry).2.1, (pieceRep rx ry).2.2) ∈ factC.getD (pieceRep rx ry).1 [] := by
  have h := factCOK_eq_true
  unfold factCOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  exact h.2 rx hrx ry hry

lemma factC_pts {τ : ℕ} (hτ : τ < 5) {p : ℤ × ℤ} (hp : p ∈ factC.getD τ []) :
    pieceRep (p.1 % 4).toNat (p.2 % 4).toNat = (τ, p.1, p.2) := by
  have h := factCOK_eq_true
  unfold factCOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  exact h.1 τ hτ p hp

theorem pieceLabel_eq_iff (w : ℤ × ℤ) (τ : ℕ) (v : ℤ × ℤ) :
    pieceLabel w = ((τ : ℤ), v.1, v.2) ↔ τ < 5 ∧ (w.1 - 4 * v.1, w.2 - 4 * v.2) ∈ factC.getD τ [] := by
  constructor
  · intro h
    unfold pieceLabel at h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    obtain ⟨hτ, h1, h2⟩ := h
    obtain ⟨-, -, -, -, -, -, hlt, -⟩ := coverOK_at (res_lt w.1) (res_lt w.2)
    have hx := (rep_eq w.1 w.2).1
    have hy := (rep_eq w.1 w.2).2
    have hm := factC_at (res_lt w.1) (res_lt w.2)
    unfold ptype at hτ
    refine ⟨by rw [← hτ]; exact hlt, ?_⟩
    have e1 : w.1 - 4 * v.1 = (pieceRep (w.1 % 4).toNat (w.2 % 4).toNat).2.1 := by
      unfold rep1 at hx h1; omega
    have e2 : w.2 - 4 * v.2 = (pieceRep (w.1 % 4).toNat (w.2 % 4).toNat).2.2 := by
      unfold rep2 at hy h2; omega
    rw [e1, e2, ← hτ]; exact hm
  · rintro ⟨hτ, hp⟩
    have h := factC_pts hτ hp
    have e1 : (w.1 - 4 * v.1) % 4 = w.1 % 4 := by omega
    have e2 : (w.2 - 4 * v.2) % 4 = w.2 % 4 := by omega
    simp only [e1, e2] at h
    unfold pieceLabel ptype rep1 rep2
    rw [h]
    simp only [Prod.mk.injEq, true_and]
    constructor <;> omega

def Vset (k : ℕ) : ℕ → Finset (ℤ × ℤ)
  | 0 => Finset.Icc 0 ((k : ℤ) - 1) ×ˢ Finset.Icc 0 ((k : ℤ) - 1)
  | 1 => Finset.Icc 0 (k : ℤ) ×ˢ Finset.Icc 0 ((k : ℤ) - 1)
  | 2 => Finset.Icc 0 (k : ℤ) ×ˢ Finset.Icc 0 ((k : ℤ) - 1)
  | 3 => Finset.Icc 0 ((k : ℤ) - 1) ×ˢ Finset.Icc 0 (k : ℤ)
  | 4 => Finset.Icc 0 ((k : ℤ) - 1) ×ˢ Finset.Icc 0 ((k : ℤ) - 1)
  | _ => ∅

def pieceLabels (k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.range 5).biUnion fun τ => (Vset k τ).image fun v => ((τ : ℤ), v.1, v.2)

lemma Vset_card (k : ℕ) :
    (Vset k 0).card = k * k ∧ (Vset k 1).card = (k + 1) * k ∧ (Vset k 2).card = (k + 1) * k ∧
    (Vset k 3).card = k * (k + 1) ∧ (Vset k 4).card = k * k := by
  have a : (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).card = k := by rw [Int.card_Icc]; omega
  have b : (Finset.Icc (0 : ℤ) (k : ℤ)).card = k + 1 := by rw [Int.card_Icc]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Vset, Finset.card_product, a, b]

theorem pieceLabels_card (k : ℕ) : (pieceLabels k).card = 5 * k ^ 2 + 3 * k := by
  unfold pieceLabels
  have inj : ∀ τ : ℕ, Function.Injective (fun v : ℤ × ℤ => ((τ : ℤ), v.1, v.2)) := by
    intro τ v w h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2
  rw [Finset.card_biUnion]
  · have h : ∀ τ ∈ Finset.range 5,
        ((Vset k τ).image fun v => ((τ : ℤ), v.1, v.2)).card = (Vset k τ).card :=
      fun τ _ => Finset.card_image_of_injective _ (inj τ)
    rw [Finset.sum_congr rfl h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    obtain ⟨c0, c1, c2, c3, c4⟩ := Vset_card k
    simp only [c0, c1, c2, c3, c4]
    ring
  · intro x _ y _ hxy
    refine Finset.disjoint_left.2 (fun l hl hl' => ?_)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨v', -, he⟩ := Finset.mem_image.1 hl'
    simp only [Prod.mk.injEq, Nat.cast_inj] at he
    exact hxy he.1.symm

lemma rep_box (x y : ℤ) :
    (ptype x y = 0 → 0 ≤ rep1 x y ∧ rep1 x y ≤ 2 ∧ 0 ≤ rep2 x y ∧ rep2 x y ≤ 2) ∧
    (ptype x y = 1 → -1 ≤ rep1 x y ∧ rep1 x y ≤ 0 ∧ 0 ≤ rep2 x y ∧ rep2 x y ≤ 1) ∧
    (ptype x y = 2 → -1 ≤ rep1 x y ∧ rep1 x y ≤ 0 ∧ 2 ≤ rep2 x y ∧ rep2 x y ≤ 3) ∧
    (ptype x y = 3 → 1 ≤ rep1 x y ∧ rep1 x y ≤ 2 ∧ -1 ≤ rep2 x y ∧ rep2 x y ≤ 0) ∧
    (ptype x y = 4 → 2 ≤ rep1 x y ∧ rep1 x y ≤ 3 ∧ 2 ≤ rep2 x y ∧ rep2 x y ≤ 3) := by
  unfold ptype rep1 rep2
  have h1 := res_lt x
  have h2 := res_lt y
  generalize (x % 4).toNat = r at h1 ⊢
  generalize (y % 4).toNat = s at h2 ⊢
  interval_cases r <;> interval_cases s <;> decide

lemma pieceLabel_mem {k : ℕ} {w : ℤ × ℤ} (hw : w ∈ Dset k) : pieceLabel w ∈ pieceLabels k := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_Dset.1 hw
  obtain ⟨-, -, -, -, -, -, hlt, -⟩ := coverOK_at (res_lt w.1) (res_lt w.2)
  have hlt' : ptype w.1 w.2 < 5 := hlt
  have hx := (rep_eq w.1 w.2).1
  have hy := (rep_eq w.1 w.2).2
  obtain ⟨b0, b1, b2, b3, b4⟩ := rep_box w.1 w.2
  unfold pieceLabels pieceLabel
  rw [Finset.mem_biUnion]
  refine ⟨ptype w.1 w.2, Finset.mem_range.2 hlt', ?_⟩
  rw [Finset.mem_image]
  refine ⟨((w.1 - rep1 w.1 w.2) / 4, (w.2 - rep2 w.1 w.2) / 4), ?_, rfl⟩
  generalize ptype w.1 w.2 = τ at hlt' b0 b1 b2 b3 b4 ⊢
  generalize rep1 w.1 w.2 = R1 at hx b0 b1 b2 b3 b4 ⊢
  generalize rep2 w.1 w.2 = R2 at hy b0 b1 b2 b3 b4 ⊢
  interval_cases τ
  · obtain ⟨c1, c2, c3, c4⟩ := b0 rfl
    simp only [Vset, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨c1, c2, c3, c4⟩ := b1 rfl
    simp only [Vset, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨c1, c2, c3, c4⟩ := b2 rfl
    simp only [Vset, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨c1, c2, c3, c4⟩ := b3 rfl
    simp only [Vset, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨c1, c2, c3, c4⟩ := b4 rfl
    simp only [Vset, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma pieceLabel_of {x y : ℤ} {rx ry : ℕ} (hx : x % 4 = rx) (hy : y % 4 = ry) :
    pieceLabel (x, y) = (((pieceRep rx ry).1 : ℤ), (x - (pieceRep rx ry).2.1) / 4,
      (y - (pieceRep rx ry).2.2) / 4) := by
  have ex : (x % 4).toNat = rx := by rw [hx]; simp
  have ey : (y % 4).toNat = ry := by rw [hy]; simp
  simp only [pieceLabel, ptype, rep1, rep2, ex, ey]

lemma pieceLabels_sub (k : ℕ) : pieceLabels k ⊆ (Dset k).image pieceLabel := by
  intro l hl
  unfold pieceLabels at hl
  obtain ⟨τ, hτ, hl⟩ := Finset.mem_biUnion.1 hl
  obtain ⟨⟨v1, v2⟩, hv, rfl⟩ := Finset.mem_image.1 hl
  have hτ5 : τ < 5 := Finset.mem_range.1 hτ
  rw [Finset.mem_image]
  interval_cases τ
  · simp only [Vset, Finset.mem_product, Finset.mem_Icc] at hv
    refine ⟨(4 * v1, 4 * v2), mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    rw [pieceLabel_of (rx := 0) (ry := 0) (by omega) (by omega)]
    dsimp only [pieceRep]; simp only [Prod.mk.injEq]; refine ⟨trivial, by omega, by omega⟩
  · simp only [Vset, Finset.mem_product, Finset.mem_Icc] at hv
    rcases (show v1 = 0 ∨ 1 ≤ v1 by omega) with h0 | h0
    · refine ⟨(0, 4 * v2 + 1), mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      rw [pieceLabel_of (rx := 0) (ry := 1) (by omega) (by omega)]
      dsimp only [pieceRep]; simp only [Prod.mk.injEq]; refine ⟨trivial, by omega, by omega⟩
    · refine ⟨(4 * v1 - 1, 4 * v2), mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      rw [pieceLabel_of (rx := 3) (ry := 0) (by omega) (by omega)]
      dsimp only [pieceRep]; simp only [Prod.mk.injEq]; refine ⟨trivial, by omega, by omega⟩
  · simp only [Vset, Finset.mem_product, Finset.mem_Icc] at hv
    rcases (show v1 = 0 ∨ 1 ≤ v1 by omega) with h0 | h0
    · refine ⟨(0, 4 * v2 + 2), mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      rw [pieceLabel_of (rx := 0) (ry := 2) (by omega) (by omega)]
      dsimp only [pieceRep]; simp only [Prod.mk.injEq]; refine ⟨trivial, by omega, by omega⟩
    · refine ⟨(4 * v1 - 1, 4 * v2 + 2), mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      rw [pieceLabel_of (rx := 3) (ry := 2) (by omega) (by omega)]
      dsimp only [pieceRep]; simp only [Prod.mk.injEq]; refine ⟨trivial, by omega, by omega⟩
  · simp only [Vset, Finset.mem_product, Finset.mem_Icc] at hv
    rcases (show v2 = 0 ∨ 1 ≤ v2 by omega) with h0 | h0
    · refine ⟨(4 * v1 + 1, 0), mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      rw [pieceLabel_of (rx := 1) (ry := 0) (by omega) (by omega)]
      dsimp only [pieceRep]; simp only [Prod.mk.injEq]; refine ⟨trivial, by omega, by omega⟩
    · refine ⟨(4 * v1 + 1, 4 * v2 - 1), mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      rw [pieceLabel_of (rx := 1) (ry := 3) (by omega) (by omega)]
      dsimp only [pieceRep]; simp only [Prod.mk.injEq]; refine ⟨trivial, by omega, by omega⟩
  · simp only [Vset, Finset.mem_product, Finset.mem_Icc] at hv
    refine ⟨(4 * v1 + 2, 4 * v2 + 2), mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    rw [pieceLabel_of (rx := 2) (ry := 2) (by omega) (by omega)]
    dsimp only [pieceRep]; simp only [Prod.mk.injEq]; refine ⟨trivial, by omega, by omega⟩

theorem pieceLabels_eq_image (k : ℕ) : (Dset k).image pieceLabel = pieceLabels k := by
  apply Finset.Subset.antisymm
  · intro l hl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hl
    exact pieceLabel_mem hw
  · exact pieceLabels_sub k

theorem pieces_count (k : ℕ) : ((Dset k).image pieceLabel).card = 5 * k ^ 2 + 3 * k := by
  rw [pieceLabels_eq_image, pieceLabels_card]

def labels2 (k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ({(-1, 0, 0), (-2, 0, 0), (-2, 1, 0), (-2, 2, 0), (-2, 3, 0)} : Finset (ℤ × ℤ × ℤ)) ∪ pieceLabels k

lemma specials_card :
    ({(-1, 0, 0), (-2, 0, 0), (-2, 1, 0), (-2, 2, 0), (-2, 3, 0)} : Finset (ℤ × ℤ × ℤ)).card = 5 := by
  rfl

theorem labels2_card (k : ℕ) : (labels2 k).card = 5 * k ^ 2 + 3 * k + 5 := by
  unfold labels2
  rw [Finset.card_union_of_disjoint, specials_card, pieceLabels_card]
  · ring
  · refine Finset.disjoint_left.2 (fun l hl hl' => ?_)
    unfold pieceLabels at hl'
    obtain ⟨τ, -, hl'⟩ := Finset.mem_biUnion.1 hl'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hl'
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hl
    omega

lemma bucket_mem2 (k : ℕ) (p : Fin 3 → ℤ) : bucket k p ∈ labels2 k := by
  unfold bucket labels2
  split_ifs with h1 h2 h3 h4 h5
  · simp
  · simp
  · simp
  · simp
  · simp
  · apply Finset.mem_union_right
    have hw : (p 0, p 1) ∈ Dset k := mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩
    exact pieceLabel_mem hw

theorem lemma10 (k : ℕ) (p q : Fin 3 → ℤ) (hp : p ∉ Xk k) (hq : q ∉ Xk k)
    (hpq : bucket k p = bucket k q) :
    (∃ a : Fin 3 → ℝ, ∃ c : ℝ,
      (∀ x ∈ convexHull ℝ (emb '' (Xk k : Set (Fin 3 → ℤ))), ∑ i, a i * x i ≤ c) ∧
      c < ∑ i, a i * emb p i ∧ c < ∑ i, a i * emb q i) ∧
    segment ℝ (emb p) (emb q) ∩ convexHull ℝ (emb '' (Xk k : Set (Fin 3 → ℤ))) = ∅ := by
  obtain ⟨a0, a1, a2, c, hX, hpx, hqx⟩ := bucket_sep k p q hp hq hpq
  refine ⟨⟨![a0, a1, a2], c, ?_, ?_, ?_⟩, seg3_empty (Xk k) a0 a1 a2 c hX hpx hqx⟩
  · intro x hx
    apply hull_le _ ![a0, a1, a2] c _ hx
    rintro _ ⟨y, hy, rfl⟩
    simpa [Fin.sum_univ_three, emb] using hX y hy
  · simpa [Fin.sum_univ_three, emb] using hpx
  · simpa [Fin.sum_univ_three, emb] using hqx

theorem Xk_sepColoring2 (k : ℕ) :
    ∃ c : (Fin 3 → ℤ) → Fin (5 * k ^ 2 + 3 * k + 5), IsSepColoring (Xk k) _ c := by
  classical
  let e := (labels2 k).equivFin
  have hcard : (labels2 k).card ≤ 5 * k ^ 2 + 3 * k + 5 := (labels2_card k).le
  let f : (ℤ × ℤ × ℤ) → Fin (5 * k ^ 2 + 3 * k + 5) := fun x =>
    if hx : x ∈ labels2 k then Fin.castLE hcard (e ⟨x, hx⟩) else ⟨0, by positivity⟩
  have hf : ∀ x ∈ labels2 k, ∀ y ∈ labels2 k, f x = f y → x = y := by
    intro x hx y hy hxy
    simp only [f, hx, hy, ↓reduceDIte] at hxy
    have h1 := Fin.castLE_injective hcard hxy
    have h2 := e.injective h1
    exact congrArg Subtype.val h2
  refine ⟨fun p => f (bucket k p), ?_⟩
  intro x y hx hy _ hc
  have hb := hf _ (bucket_mem2 k x) _ (bucket_mem2 k y) hc
  exact (lemma10 k x y hx hy hb).2

theorem prop11_colouring (k : ℕ) :
    (∃ c : (Fin 3 → ℤ) → Fin (5 * k ^ 2 + 3 * k + 5), IsHidingColoring (Xk k) _ c) ∧
    chiN (Xk k) ≤ 5 * k ^ 2 + 3 * k + 5 ∧ HN (Xk k) ≤ 5 * k ^ 2 + 3 * k + 5 ∧
    ∀ H : Finset (Fin 3 → ℤ), IsHidingSet (Xk k) H → H.card ≤ 5 * k ^ 2 + 3 * k + 5 := by
  obtain ⟨c, hc⟩ := Xk_sepColoring2 k
  obtain ⟨hH, hchi, -⟩ := values_of hc (Xk_has_relaxation k)
  exact ⟨⟨c, hc.hiding⟩, hchi, hH, fun H hH' => hc.card_le hH'⟩

end Q21

#print axioms Q21.pieceLabel_eq_iff
#print axioms Q21.pieceLabels_card
#print axioms Q21.pieces_count
#print axioms Q21.labels2_card
#print axioms Q21.lemma10
#print axioms Q21.Xk_sepColoring2
#print axioms Q21.prop11_colouring
