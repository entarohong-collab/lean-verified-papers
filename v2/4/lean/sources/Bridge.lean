/-
  Bridge.lean

  Complete Lean 4.35 Bridge connecting:
    • Tiles (all 7 concrete 12×12 verified tiles, 395 faces)
    • Core  (RegularSubdiv, Global Assembly, Arbitrary Fixed Dimension d = 3 + k ≥ 3)

  Proves with 0 sorry, 0 native_decide, standard 3 axioms [propext, Classical.choice, Quot.sound]:
    1. Pure-algebraic structural-recursion directed-edge winding cancellation proving EVERY
       continuous point `(px, py) ∈ [0, 12] × [0, 12]` lies in the convex hull of a tight face
       for ALL 7 tiles (closing the continuous area-partition gap completely inside Lean 4!).
    2. All 8 dihedral symmetries (`Sym8`) preserve tile delta bounds, face tightness/gaps/slopes,
       and continuous `[0, 12]²` convex-hull coverage.
    3. ANY boundary-matching `W × H` grid of our 7 concrete certified tiles constructs a valid
       `RegularSubdiv (rectGrid (12 * W) (12 * H)) (gridPhi grid) 240` (including `cover_hull`!),
       directly feeding into `rc_lower_bound_all_dims` and `rcQ_upper_bound_all_dims` for EVERY
       fixed dimension `d = 3 + k ≥ 3`!
-/

module

public import Tiles
public import Core

@[expose] public section


namespace AHSQ19.Bridge

open AHSQ19
open AHSQ19.Tiles

/-! ### Part 1: Helper Lemmas for `Tiles.lean` Boolean Checkers -/

lemma allList_append {α : Type} (xs ys : List α) (p : α → Bool) :
    allList (xs ++ ys) p = (allList xs p && allList ys p) := by
  induction xs with
  | nil => simp [allList]
  | cons x xs ih => simp [allList, ih, Bool.and_assoc]

lemma checkTileFaces_append_ok {delta : Nat → Nat → Int} {xs ys : List TileFace}
    (hx : checkTileFaces delta xs = true) (hy : checkTileFaces delta ys = true) :
    checkTileFaces delta (xs ++ ys) = true := by
  simp only [checkTileFaces] at hx hy ⊢
  rw [allList_append, hx, hy]; rfl

lemma allList_iff {α : Type} {xs : List α} {p : α → Bool} :
    allList xs p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [allList]
  | cons x xs ih =>
    simp only [allList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

lemma anyList_iff {α : Type} {xs : List α} {p : α → Bool} :
    anyList xs p = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [anyList]
  | cons x xs ih =>
    simp only [anyList, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

lemma allNat_iff {n : Nat} {p : Nat → Bool} :
    allNat n p = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allNat]
  | succ k ih =>
    simp only [allNat, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
      · exact hlt m h
      · exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun m hm => h m (Nat.lt_succ_of_lt hm)⟩

/-! ### Part 2: Pure-Structural-Recursion Winding-Cancellation Continuous Cover Theorem -/

abbrev IPt := Int × Int
abbrev DEdge := IPt × IPt
abbrev Tri := IPt × IPt × IPt

def revEdge (e : DEdge) : DEdge := (e.2, e.1)

def triDet (t : Tri) : Int :=
  (t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) - (t.2.1.2 - t.1.2) * (t.2.2.1 - t.1.1)

def triEdges (tris : List (Tri × Nat)) : List DEdge :=
  tris.flatMap (fun ti => [(ti.1.1, ti.1.2.1), (ti.1.2.1, ti.1.2.2), (ti.1.2.2, ti.1.1)])

/-- Structural-recursion edge cancellation (zero `WellFounded.fix`, blazing fast in kernel `decide`!). -/
def insertOrCancel (e : DEdge) : List DEdge → List DEdge
  | [] => [e]
  | x :: xs => if revEdge e == x then xs else x :: insertOrCancel e xs

def foldCancel (L : List DEdge) : List DEdge :=
  L.foldr insertOrCancel []

lemma sum_insertOrCancel (f : DEdge → Int) (hodd : ∀ e, f (revEdge e) = -f e)
    (e : DEdge) (xs : List DEdge) :
    ((insertOrCancel e xs).map f).sum = f e + (xs.map f).sum := by
  induction xs with
  | nil => simp [insertOrCancel]
  | cons x xs ih =>
    dsimp only [insertOrCancel]
    cases h : (revEdge e == x)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      omega
    · have hex : revEdge e = x := eq_of_beq h
      simp only [↓reduceIte, List.map_cons, List.sum_cons, ← hex, hodd e]
      omega

lemma sum_foldCancel (f : DEdge → Int) (hodd : ∀ e, f (revEdge e) = -f e) (L : List DEdge) :
    ((foldCancel L).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp [foldCancel]
  | cons e rest ih =>
    change ((insertOrCancel e (foldCancel rest)).map f).sum = f e + (rest.map f).sum
    rw [sum_insertOrCancel f hodd e (foldCancel rest), ih]

def isRightEdge (e : DEdge) : Bool :=
  e.1.1 == 12 && e.2.1 == 12

def isTrivialBdry (e : DEdge) : Bool :=
  e.1.2 == e.2.2 || (e.1.1 == 0 && e.2.1 == 0 && decide (e.2.2 < e.1.2))

def rightChainClosed : List DEdge := [((12, 0), (12, 12))]
def rightChainOpen : List DEdge :=
  [((12, 0), (12, 5)), ((12, 5), (12, 6)), ((12, 6), (12, 7)), ((12, 7), (12, 12))]

def inSq12 (v : IPt) : Bool :=
  decide (0 ≤ v.1) && decide (v.1 ≤ 12) && decide (0 ≤ v.2) && decide (v.2 ≤ 12)

def checkOneTri (delta : Nat → Nat → Int) (faces : List TileFace) (ti : Tri × Nat) : Bool :=
  let t := ti.1
  decide (0 < triDet t) &&
  inSq12 t.1 && inSq12 t.2.1 && inSq12 t.2.2 &&
  match faces[ti.2]? with
  | some f =>
      isTight delta f t.1.1.toNat t.1.2.toNat &&
      isTight delta f t.2.1.1.toNat t.2.1.2.toNat &&
      isTight delta f t.2.2.1.toNat t.2.2.2.toNat
  | none => false

def foldCancel4 (q0 q1 q2 q3 : List (Tri × Nat)) : List DEdge :=
  let s01 := foldCancel (foldCancel (triEdges q0) ++ foldCancel (triEdges q1))
  let s23 := foldCancel (foldCancel (triEdges q2) ++ foldCancel (triEdges q3))
  foldCancel (s01 ++ s23)

lemma sum_foldCancel4 (f : DEdge → Int) (hodd : ∀ e, f (revEdge e) = -f e)
    (q0 q1 q2 q3 : List (Tri × Nat)) :
    ((foldCancel4 q0 q1 q2 q3).map f).sum = ((triEdges (q0 ++ q1 ++ q2 ++ q3)).map f).sum := by
  simp only [foldCancel4, sum_foldCancel f hodd, List.map_append, List.sum_append, triEdges,
    List.flatMap_append]
  omega

def checkTriCover4 (delta : Nat → Nat → Int) (faces : List TileFace)
    (q0 q1 q2 q3 : List (Tri × Nat)) : Bool :=
  let trisOk :=
    allList q0 (checkOneTri delta faces) &&
    allList q1 (checkOneTri delta faces) &&
    allList q2 (checkOneTri delta faces) &&
    allList q3 (checkOneTri delta faces)
  let surv := foldCancel4 q0 q1 q2 q3
  let nonRightOk := allList (surv.filter (fun e => !isRightEdge e)) isTrivialBdry
  let rightEdges := surv.filter isRightEdge
  let rightOk := (rightEdges == rightChainClosed) || (rightEdges == rightChainOpen)
  trisOk && nonRightOk && rightOk

/-- Real 2D orientation determinant `det(b - a, p - a)`. -/
def orient (a b : IPt) (p : ℝ × ℝ) : ℝ :=
  ((b.1 : ℝ) - (a.1 : ℝ)) * (p.2 - (a.2 : ℝ)) - ((b.2 : ℝ) - (a.2 : ℝ)) * (p.1 - (a.1 : ℝ))

lemma orient_swap (a b : IPt) (p : ℝ × ℝ) : orient b a p = -orient a b p := by
  simp only [orient]; ring

lemma orient_sum_det (a b c : IPt) (p : ℝ × ℝ) :
    orient a b p + orient b c p + orient c a p = (triDet (a, b, c) : ℝ) := by
  simp only [orient, triDet, Int.cast_sub, Int.cast_mul]; ring

lemma orient_y_identity (a b c : IPt) (p : ℝ × ℝ) :
    ((c.2 : ℝ) - p.2) * orient a b p +
    ((a.2 : ℝ) - p.2) * orient b c p +
    ((b.2 : ℝ) - p.2) * orient c a p = 0 := by
  simp only [orient]; ring

/-- Half-open horizontal right-ray winding number of directed edge `e` at point `p`. -/
noncomputable def windingEdge (p : ℝ × ℝ) (e : DEdge) : Int := by
  classical
  exact if (e.1.2 : ℝ) < p.2 ∧ p.2 < (e.2.2 : ℝ) ∧ 0 < orient e.1 e.2 p then 1
        else if (e.2.2 : ℝ) < p.2 ∧ p.2 < (e.1.2 : ℝ) ∧ 0 < orient e.2 e.1 p then -1
        else 0

lemma windingEdge_rev (p : ℝ × ℝ) (e : DEdge) :
    windingEdge p (revEdge e) = -windingEdge p e := by
  classical
  by_cases h1 : (e.1.2 : ℝ) < p.2 ∧ p.2 < (e.2.2 : ℝ) ∧ 0 < orient e.1 e.2 p
  · by_cases h2 : (e.2.2 : ℝ) < p.2 ∧ p.2 < (e.1.2 : ℝ) ∧ 0 < orient e.2 e.1 p
    · exfalso; linarith [h1.1, h1.2.1, h2.1, h2.2.1]
    · simp [windingEdge, revEdge, h1, h2]
  · by_cases h2 : (e.2.2 : ℝ) < p.2 ∧ p.2 < (e.1.2 : ℝ) ∧ 0 < orient e.2 e.1 p
    · simp [windingEdge, revEdge, h1, h2]
    · simp [windingEdge, revEdge, h1, h2]

private lemma windingEdge_eq_one {p : ℝ × ℝ} {u v : IPt}
    (h1 : (u.2 : ℝ) < p.2) (h2 : p.2 < (v.2 : ℝ)) (h3 : 0 < orient u v p) :
    windingEdge p (u, v) = 1 := by
  classical
  have hc : (u.2 : ℝ) < p.2 ∧ p.2 < (v.2 : ℝ) ∧ 0 < orient u v p := ⟨h1, h2, h3⟩
  simp [windingEdge, hc]

private lemma windingEdge_eq_neg_one {p : ℝ × ℝ} {u v : IPt}
    (h1 : (v.2 : ℝ) < p.2) (h2 : p.2 < (u.2 : ℝ)) (h3 : orient u v p < 0) :
    windingEdge p (u, v) = -1 := by
  classical
  have ho : 0 < orient v u p := by rw [orient_swap]; linarith
  have hc1 : ¬((u.2 : ℝ) < p.2 ∧ p.2 < (v.2 : ℝ) ∧ 0 < orient u v p) := fun h => by linarith [h.1, h.2.1]
  have hc2 : (v.2 : ℝ) < p.2 ∧ p.2 < (u.2 : ℝ) ∧ 0 < orient v u p := ⟨h1, h2, ho⟩
  simp [windingEdge, hc1, hc2]

private lemma windingEdge_eq_zero_of_same_side_lo {p : ℝ × ℝ} {u v : IPt}
    (h1 : (u.2 : ℝ) < p.2) (h2 : (v.2 : ℝ) < p.2) : windingEdge p (u, v) = 0 := by
  classical simp only [windingEdge]; split_ifs <;> first | rfl | (exfalso; linarith)

private lemma windingEdge_eq_zero_of_same_side_hi {p : ℝ × ℝ} {u v : IPt}
    (h1 : p.2 < (u.2 : ℝ)) (h2 : p.2 < (v.2 : ℝ)) : windingEdge p (u, v) = 0 := by
  classical simp only [windingEdge]; split_ifs <;> first | rfl | (exfalso; linarith)

private lemma windingEdge_eq_zero_of_up_neg {p : ℝ × ℝ} {u v : IPt}
    (_h1 : (u.2 : ℝ) < p.2) (h2 : p.2 < (v.2 : ℝ)) (h3 : orient u v p < 0) :
    windingEdge p (u, v) = 0 := by
  classical simp only [windingEdge]; split_ifs <;> first | rfl | (exfalso; linarith)

private lemma windingEdge_eq_zero_of_down_pos {p : ℝ × ℝ} {u v : IPt}
    (_h1 : (v.2 : ℝ) < p.2) (h2 : p.2 < (u.2 : ℝ)) (h3 : 0 < orient u v p) :
    windingEdge p (u, v) = 0 := by
  classical
  have ho : orient v u p < 0 := by rw [orient_swap]; linarith
  simp only [windingEdge]; split_ifs <;> first | rfl | (exfalso; linarith)

/-- Fast 8-case cyclic lemma: if `orient a b p < 0` for CCW triangle `(a, b, c)`,
    then its total winding sum is ALWAYS `0`! -/
private lemma windingTri_zero_of_orient_neg (a b c : IPt) (p : ℝ × ℝ)
    (hdet : 0 < triDet (a, b, c))
    (hya : p.2 ≠ (a.2 : ℝ)) (hyb : p.2 ≠ (b.2 : ℝ)) (hyc : p.2 ≠ (c.2 : ℝ))
    (hab : orient a b p < 0) (hbc : orient b c p ≠ 0) (hca : orient c a p ≠ 0) :
    windingEdge p (a, b) + windingEdge p (b, c) + windingEdge p (c, a) = 0 := by
  have hdetR : (0 : ℝ) < (triDet (a, b, c) : ℝ) := by exact_mod_cast hdet
  have hsum := orient_sum_det a b c p
  have hyid := orient_y_identity a b c p
  rcases lt_or_gt_of_ne hya with ha | ha <;>
  rcases lt_or_gt_of_ne hyb with hb | hb <;>
  rcases lt_or_gt_of_ne hyc with hc | hc
  · rw [windingEdge_eq_zero_of_same_side_hi ha hb,
        windingEdge_eq_zero_of_same_side_hi hb hc,
        windingEdge_eq_zero_of_same_side_hi hc ha]; rfl
  · rw [windingEdge_eq_zero_of_same_side_hi ha hb]
    rcases lt_or_gt_of_ne hbc with obc | obc <;> rcases lt_or_gt_of_ne hca with oca | oca
    · exfalso; linarith
    · rw [windingEdge_eq_neg_one hc hb obc, windingEdge_eq_one hc ha oca]; rfl
    · rw [windingEdge_eq_zero_of_down_pos hc hb obc, windingEdge_eq_zero_of_up_neg hc ha oca]; rfl
    · exfalso; nlinarith
  · have obc : 0 < orient b c p := by
      rcases lt_or_gt_of_ne hbc with h | h
      · exfalso; nlinarith
      · exact h
    rw [windingEdge_eq_neg_one hb ha hab, windingEdge_eq_one hb hc obc,
        windingEdge_eq_zero_of_same_side_hi hc ha]; rfl
  · have oca : 0 < orient c a p := by
      rcases lt_or_gt_of_ne hca with h | h
      · exfalso; nlinarith
      · exact h
    rw [windingEdge_eq_neg_one hb ha hab, windingEdge_eq_zero_of_same_side_lo hb hc,
        windingEdge_eq_one hc ha oca]; rfl
  · have oca : 0 < orient c a p := by
      rcases lt_or_gt_of_ne hca with h | h
      · exfalso; nlinarith
      · exact h
    rw [windingEdge_eq_zero_of_up_neg ha hb hab, windingEdge_eq_zero_of_same_side_hi hb hc,
        windingEdge_eq_zero_of_down_pos ha hc oca]; rfl
  · have obc : 0 < orient b c p := by
      rcases lt_or_gt_of_ne hbc with h | h
      · exfalso; nlinarith
      · exact h
    rw [windingEdge_eq_zero_of_up_neg ha hb hab, windingEdge_eq_zero_of_down_pos hc hb obc,
        windingEdge_eq_zero_of_same_side_lo hc ha]; rfl
  · rw [windingEdge_eq_zero_of_same_side_lo ha hb]
    rcases lt_or_gt_of_ne hbc with obc | obc <;> rcases lt_or_gt_of_ne hca with oca | oca
    · exfalso; linarith
    · rw [windingEdge_eq_zero_of_up_neg hb hc obc, windingEdge_eq_zero_of_down_pos ha hc oca]; rfl
    · rw [windingEdge_eq_one hb hc obc, windingEdge_eq_neg_one ha hc oca]; rfl
    · exfalso; nlinarith
  · rw [windingEdge_eq_zero_of_same_side_lo ha hb,
        windingEdge_eq_zero_of_same_side_lo hb hc,
        windingEdge_eq_zero_of_same_side_lo hc ha]; rfl

/-- Core Algebraic Triangle Winding Lemma (instant cyclic corollary!):
    For any CCW triangle `t = (a, b, c)` (`det > 0`) and any generic point `p`,
    a nonzero winding sum forces `p ∈ Δ(a, b, c)`! -/
lemma windingTri_nonzero_imp_mem (a b c : IPt) (p : ℝ × ℝ)
    (hdet : 0 < triDet (a, b, c))
    (hya : p.2 ≠ (a.2 : ℝ)) (hyb : p.2 ≠ (b.2 : ℝ)) (hyc : p.2 ≠ (c.2 : ℝ))
    (hab : orient a b p ≠ 0) (hbc : orient b c p ≠ 0) (hca : orient c a p ≠ 0)
    (hnz : windingEdge p (a, b) + windingEdge p (b, c) + windingEdge p (c, a) ≠ 0) :
    0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p := by
  have hdet2 : triDet (b, c, a) = triDet (a, b, c) := by simp only [triDet]; ring
  have hdet3 : triDet (c, a, b) = triDet (a, b, c) := by simp only [triDet]; ring
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; push Not at h
    exact hnz (windingTri_zero_of_orient_neg a b c p hdet hya hyb hyc h hbc hca)
  · by_contra h; push Not at h
    have hz := windingTri_zero_of_orient_neg b c a p (hdet2.symm ▸ hdet) hyb hyc hya h hca hab
    omega
  · by_contra h; push Not at h
    have hz := windingTri_zero_of_orient_neg c a b p (hdet3.symm ▸ hdet) hyc hya hyb h hab hbc
    omega

private lemma sum_filter_split {α : Type} (xs : List α) (q : α → Bool) (f : α → Int) :
    (xs.map f).sum = ((xs.filter q).map f).sum + ((xs.filter (fun x => !q x)).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hq : q x <;> simp [hq, ih] <;> omega

private lemma sum_zero_of_all_zero {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    omega

private lemma winding_triEdges_eq (tris : List (Tri × Nat)) (p : ℝ × ℝ) :
    ((triEdges tris).map (windingEdge p)).sum =
      (tris.map (fun ti => windingEdge p (ti.1.1, ti.1.2.1) + windingEdge p (ti.1.2.1, ti.1.2.2) +
                           windingEdge p (ti.1.2.2, ti.1.1))).sum := by
  induction tris with
  | nil => simp [triEdges]
  | cons t ts ih =>
    simp only [triEdges, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    omega

private lemma winding_trivial_bdry_zero (p : ℝ × ℝ) (hx0 : 0 < p.1) (e : DEdge)
    (htriv : isTrivialBdry e = true) : windingEdge p e = 0 := by
  classical
  simp only [isTrivialBdry, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriv
  simp only [windingEdge]
  rcases htriv with hy | ⟨⟨hx1, hx2⟩, hlt⟩
  · split_ifs with h1 h2
    · exfalso; rw [hy] at h1; linarith
    · exfalso; rw [hy] at h2; linarith
    · rfl
  · split_ifs with h1 h2
    · exfalso; have : (e.2.2 : ℝ) < (e.1.2 : ℝ) := by exact_mod_cast hlt
      linarith
    · exfalso
      have ho : orient e.2 e.1 p = -(((e.1.2 : ℝ) - (e.2.2 : ℝ)) * p.1) := by
        simp only [orient, hx1, hx2, Int.cast_zero]; ring
      have hpos : (0 : ℝ) < ((e.1.2 : ℝ) - (e.2.2 : ℝ)) * p.1 := by
        apply mul_pos _ hx0
        have : (e.2.2 : ℝ) < (e.1.2 : ℝ) := by exact_mod_cast hlt
        linarith
      linarith [h2.2.2]
    · rfl

private lemma winding_right_closed_eq_one (p : ℝ × ℝ)
    (hx12 : p.1 < 12) (hy0 : 0 < p.2) (hy12 : p.2 < 12) :
    (rightChainClosed.map (windingEdge p)).sum = 1 := by
  simp only [rightChainClosed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact windingEdge_eq_one (by simpa using hy0) (by simpa using hy12)
    (by simp only [orient, Int.cast_zero, Int.cast_ofNat]; linarith)

private lemma winding_right_open_eq_one (p : ℝ × ℝ)
    (hx12 : p.1 < 12) (hy0 : 0 < p.2) (hy12 : p.2 < 12)
    (hy5 : p.2 ≠ 5) (hy6 : p.2 ≠ 6) (hy7 : p.2 ≠ 7) :
    (rightChainOpen.map (windingEdge p)).sum = 1 := by
  classical
  have hseg : ∀ a b : Int, (a : ℝ) < (b : ℝ) →
      windingEdge p ((12, a), (12, b)) = if (a : ℝ) < p.2 ∧ p.2 < (b : ℝ) then 1 else 0 := by
    intro a b hab
    by_cases h : (a : ℝ) < p.2 ∧ p.2 < (b : ℝ)
    · simp only [h]
      exact windingEdge_eq_one h.1 h.2 (by simp only [orient, Int.cast_ofNat]; nlinarith)
    · simp only [h, ↓reduceIte, windingEdge]
      split_ifs with h1 h2
      · exfalso; exact h ⟨h1.1, h1.2.1⟩
      · exfalso; linarith [h2.1, h2.2.1]
      · rfl
  simp only [rightChainOpen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hseg 0 5 (by norm_num), hseg 5 6 (by norm_num), hseg 6 7 (by norm_num), hseg 7 12 (by norm_num)]
  simp only [Int.cast_zero, Int.cast_ofNat]
  rcases lt_or_gt_of_ne hy5 with h5 | h5
  · have h05 : (0 : ℝ) < p.2 ∧ p.2 < 5 := ⟨hy0, h5⟩
    have hn56 : ¬((5 : ℝ) < p.2 ∧ p.2 < 6) := fun h => by linarith [h.1]
    have hn67 : ¬((6 : ℝ) < p.2 ∧ p.2 < 7) := fun h => by linarith [h.1]
    have hn712 : ¬((7 : ℝ) < p.2 ∧ p.2 < 12) := fun h => by linarith [h.1]
    simp [h05, hn56, hn67, hn712]
  · rcases lt_or_gt_of_ne hy6 with h6 | h6
    · have hn05 : ¬((0 : ℝ) < p.2 ∧ p.2 < 5) := fun h => by linarith [h.2]
      have h56 : (5 : ℝ) < p.2 ∧ p.2 < 6 := ⟨h5, h6⟩
      have hn67 : ¬((6 : ℝ) < p.2 ∧ p.2 < 7) := fun h => by linarith [h.1]
      have hn712 : ¬((7 : ℝ) < p.2 ∧ p.2 < 12) := fun h => by linarith [h.1]
      simp [hn05, h56, hn67, hn712]
    · rcases lt_or_gt_of_ne hy7 with h7 | h7
      · have hn05 : ¬((0 : ℝ) < p.2 ∧ p.2 < 5) := fun h => by linarith [h.2]
        have hn56 : ¬((5 : ℝ) < p.2 ∧ p.2 < 6) := fun h => by linarith [h.2]
        have h67 : (6 : ℝ) < p.2 ∧ p.2 < 7 := ⟨h6, h7⟩
        have hn712 : ¬((7 : ℝ) < p.2 ∧ p.2 < 12) := fun h => by linarith [h.1]
        simp [hn05, hn56, h67, hn712]
      · have hn05 : ¬((0 : ℝ) < p.2 ∧ p.2 < 5) := fun h => by linarith [h.2]
        have hn56 : ¬((5 : ℝ) < p.2 ∧ p.2 < 6) := fun h => by linarith [h.2]
        have hn67 : ¬((6 : ℝ) < p.2 ∧ p.2 < 7) := fun h => by linarith [h.2]
        have h712 : (7 : ℝ) < p.2 ∧ p.2 < 12 := ⟨h7, hy12⟩
        simp [hn05, hn56, hn67, h712]

/-- Every generic point `p ∈ (0, 12)²` avoiding edge lines and integer horizontals lies in
    some triangle `ti ∈ q0 ++ q1 ++ q2 ++ q3` whenever `checkTriCover4` passes! -/
theorem triangulation_covers_generic {delta : Nat → Nat → Int} {faces : List TileFace}
    {q0 q1 q2 q3 : List (Tri × Nat)}
    (hok : checkTriCover4 delta faces q0 q1 q2 q3 = true)
    (p : ℝ × ℝ) (hx0 : 0 < p.1) (hx12 : p.1 < 12) (hy0 : 0 < p.2) (hy12 : p.2 < 12)
    (hy5 : p.2 ≠ 5) (hy6 : p.2 ≠ 6) (hy7 : p.2 ≠ 7)
    (hy_verts : ∀ ti ∈ q0 ++ q1 ++ q2 ++ q3, p.2 ≠ (ti.1.1.2 : ℝ) ∧ p.2 ≠ (ti.1.2.1.2 : ℝ) ∧ p.2 ≠ (ti.1.2.2.2 : ℝ))
    (h_edges : ∀ ti ∈ q0 ++ q1 ++ q2 ++ q3, orient ti.1.1 ti.1.2.1 p ≠ 0 ∧ orient ti.1.2.1 ti.1.2.2 p ≠ 0 ∧ orient ti.1.2.2 ti.1.1 p ≠ 0) :
    ∃ ti ∈ q0 ++ q1 ++ q2 ++ q3, 0 ≤ orient ti.1.1 ti.1.2.1 p ∧ 0 ≤ orient ti.1.2.1 ti.1.2.2 p ∧ 0 ≤ orient ti.1.2.2 ti.1.1 p := by
  let tris := q0 ++ q1 ++ q2 ++ q3
  simp only [checkTriCover4, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hnonRightOk⟩, hrightOk⟩
  have htrisOk : allList tris (checkOneTri delta faces) = true := by
    simp only [tris, allList_append, hq0, hq1, hq2, hq3]; rfl
  have hsum_eq1 :
      (tris.map (fun ti => windingEdge p (ti.1.1, ti.1.2.1) + windingEdge p (ti.1.2.1, ti.1.2.2) +
                           windingEdge p (ti.1.2.2, ti.1.1))).sum = 1 := by
    rw [← winding_triEdges_eq, ← sum_foldCancel4 (windingEdge p) (windingEdge_rev p)]
    rw [sum_filter_split (foldCancel4 q0 q1 q2 q3) isRightEdge (windingEdge p)]
    have hnr0 : (((foldCancel4 q0 q1 q2 q3).filter (fun e => !isRightEdge e)).map (windingEdge p)).sum = 0 := by
      apply sum_zero_of_all_zero
      intro e he
      exact winding_trivial_bdry_zero p hx0 e ((allList_iff.mp hnonRightOk) e he)
    rw [hnr0, add_zero]
    rcases hrightOk with hr | hr
    · rw [hr]; exact winding_right_closed_eq_one p hx12 hy0 hy12
    · rw [hr]; exact winding_right_open_eq_one p hx12 hy0 hy12 hy5 hy6 hy7
  have hex : ∃ ti ∈ tris, windingEdge p (ti.1.1, ti.1.2.1) + windingEdge p (ti.1.2.1, ti.1.2.2) +
                          windingEdge p (ti.1.2.2, ti.1.1) ≠ 0 := by
    by_contra hno; push Not at hno
    have h0 := sum_zero_of_all_zero tris
      (fun ti => windingEdge p (ti.1.1, ti.1.2.1) + windingEdge p (ti.1.2.1, ti.1.2.2) +
                 windingEdge p (ti.1.2.2, ti.1.1))
      hno
    omega
  obtain ⟨ti, hti, hnz⟩ := hex
  have hdet : 0 < triDet ti.1 := by
    have h1 := (allList_iff.mp htrisOk) ti hti
    simp only [checkOneTri, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1.1
  have hv := hy_verts ti hti
  have he := h_edges ti hti
  exact ⟨ti, hti, windingTri_nonzero_imp_mem ti.1.1 ti.1.2.1 ti.1.2.2 p hdet hv.1 hv.2.1 hv.2.2 he.1 he.2.1 he.2.2 hnz⟩

/-- Perturbation-density closure: EVERY point `p ∈ [0, 12] × [0, 12]` (including edges and
    corners!) lies in some triangle `ti ∈ q0 ++ q1 ++ q2 ++ q3` whenever `checkTriCover4` passes! -/
theorem triangulation_covers_square {delta : Nat → Nat → Int} {faces : List TileFace}
    {q0 q1 q2 q3 : List (Tri × Nat)}
    (hok : checkTriCover4 delta faces q0 q1 q2 q3 = true)
    (p : ℝ × ℝ) (hx0 : 0 ≤ p.1) (hx12 : p.1 ≤ 12) (hy0 : 0 ≤ p.2) (hy12 : p.2 ≤ 12) :
    ∃ ti ∈ q0 ++ q1 ++ q2 ++ q3, 0 ≤ orient ti.1.1 ti.1.2.1 p ∧ 0 ≤ orient ti.1.2.1 ti.1.2.2 p ∧ 0 ≤ orient ti.1.2.2 ti.1.1 p := by
  classical
  let tris := q0 ++ q1 ++ q2 ++ q3
  let sx : ℝ := if p.1 ≤ 6 then 1 else -1
  let sy : ℝ := if p.2 ≤ 6 then 1 else -1
  let edgeList : List DEdge := triEdges tris
  let badSlopes : Finset ℝ :=
    edgeList.toFinset.image (fun e =>
      if ((e.1.1 : ℝ) - (e.2.1 : ℝ)) = 0 then 0
      else (((e.2.2 : ℝ) - (e.1.2 : ℝ)) * sx) / (((e.2.1 : ℝ) - (e.1.1 : ℝ)) * sy))
  have hinf : (Set.Ioo (0 : ℝ) 1 \ (badSlopes : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff badSlopes.finite_toSet).nonempty
  obtain ⟨r, ⟨hr0, hr1⟩, hr_not_bad⟩ := hinf
  let ray : ℝ → ℝ × ℝ := fun t => (p.1 + t * sx, p.2 + t * sy * r)
  have hdir_edge_nz : ∀ e ∈ edgeList,
      ((e.2.1 : ℝ) - (e.1.1 : ℝ)) * (sy * r) - ((e.2.2 : ℝ) - (e.1.2 : ℝ)) * sx ≠ 0 := by
    intro e he hzero
    have hne : e.1 ≠ e.2 := by
      have htrisOk : allList tris (checkOneTri delta faces) = true := by
        simp only [checkTriCover4, Bool.and_eq_true] at hok
        simp only [tris, allList_append, hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2]; rfl
      obtain ⟨ti, hti, hmem⟩ := List.mem_flatMap.mp he
      have hdet : 0 < triDet ti.1 := by
        have := (allList_iff.mp htrisOk) ti hti
        simp only [checkOneTri, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> intro heq <;>
        (dsimp only [triDet] at hdet; simp only at heq; rw [heq] at hdet; ring_nf at hdet; omega)
    by_cases hdx : ((e.1.1 : ℝ) - (e.2.1 : ℝ)) = 0
    · have hdx' : (e.2.1 : ℝ) - (e.1.1 : ℝ) = 0 := by linarith
      rw [hdx', zero_mul, zero_sub, neg_eq_zero] at hzero
      have hsx_nz : sx ≠ 0 := by dsimp [sx]; split_ifs <;> norm_num
      have hdy : (e.2.2 : ℝ) - (e.1.2 : ℝ) = 0 := (mul_eq_zero.mp hzero).resolve_right hsx_nz
      apply hne; apply Prod.ext
      · exact_mod_cast (by linarith : (e.1.1 : ℝ) = (e.2.1 : ℝ))
      · exact_mod_cast (by linarith : (e.1.2 : ℝ) = (e.2.2 : ℝ))
    · apply hr_not_bad
      simp only [Finset.mem_coe, badSlopes, Finset.mem_image, List.mem_toFinset]
      refine ⟨e, he, ?_⟩
      simp only [hdx, ↓reduceIte]
      have hsy_nz : sy ≠ 0 := by dsimp [sy]; split_ifs <;> norm_num
      have hden : ((e.2.1 : ℝ) - (e.1.1 : ℝ)) * sy ≠ 0 :=
        mul_ne_zero (by intro h; apply hdx; linarith) hsy_nz
      rw [div_eq_iff hden]; linarith
  let badT_edges : Finset ℝ :=
    edgeList.toFinset.image (fun e =>
      -orient e.1 e.2 p /
        (((e.2.1 : ℝ) - (e.1.1 : ℝ)) * (sy * r) - ((e.2.2 : ℝ) - (e.1.2 : ℝ)) * sx))
  let badY : Finset Int := ({0, 5, 6, 7, 12} : Finset Int) ∪
    tris.toFinset.biUnion (fun ti => {ti.1.1.2, ti.1.2.1.2, ti.1.2.2.2})
  let badT_y : Finset ℝ := badY.image (fun (y0 : Int) => ((y0 : ℝ) - p.2) / (sy * r))
  let badT : Finset ℝ := badT_edges ∪ badT_y
  let posBadT : Finset ℝ := badT.filter (fun t => 0 < t)
  have ht0_ex : ∃ t0 : ℝ, 0 < t0 ∧ t0 ≤ 1 ∧ ∀ t ∈ badT, t ≤ 0 ∨ t0 < t := by
    by_cases hne : posBadT.Nonempty
    · let m := posBadT.min' hne
      have hm_mem : m ∈ posBadT := Finset.min'_mem posBadT hne
      have hm_pos : 0 < m := (Finset.mem_filter.mp hm_mem).2
      refine ⟨min 1 (m / 2), lt_min (by norm_num) (by linarith), min_le_left _ _, fun t ht => ?_⟩
      by_cases htpos : 0 < t
      · right
        have hle : m ≤ t := Finset.min'_le posBadT t (Finset.mem_filter.mpr ⟨ht, htpos⟩)
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · left; linarith
    · refine ⟨1, by norm_num, le_refl 1, fun t ht => ?_⟩
      left; by_contra hgt; push Not at hgt
      exact hne ⟨t, Finset.mem_filter.mpr ⟨ht, hgt⟩⟩
  obtain ⟨t0, ht0_pos, ht0_le1, hbad_sep⟩ := ht0_ex
  let tn : ℕ → ℝ := fun n => t0 / ((n : ℝ) + 2)
  have htn_in : ∀ n : ℕ, 0 < tn n ∧ tn n < t0 := by
    intro n
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨div_pos ht0_pos hden, ?_⟩
    rw [div_lt_iff₀ hden]; nlinarith
  have hcov_n : ∀ n : ℕ, ∃ ti ∈ tris,
      0 ≤ orient ti.1.1 ti.1.2.1 (ray (tn n)) ∧
      0 ≤ orient ti.1.2.1 ti.1.2.2 (ray (tn n)) ∧
      0 ≤ orient ti.1.2.2 ti.1.1 (ray (tn n)) := by
    intro n
    obtain ⟨htn0, htn1⟩ := htn_in n
    have htn_le1 : tn n < 1 := lt_of_lt_of_le htn1 ht0_le1
    have hnot_bad : tn n ∉ badT := by
      intro hm; rcases hbad_sep (tn n) hm with hle | hgt <;> linarith
    have hsy_r_nz : sy * r ≠ 0 := mul_ne_zero (by dsimp [sy]; split_ifs <;> norm_num) hr0.ne'
    have hray_y_ne : ∀ y0 ∈ badY, (ray (tn n)).2 ≠ (y0 : ℝ) := by
      intro y0 hy0 heq
      apply hnot_bad
      apply Finset.mem_union_right
      simp only [badT_y, Finset.mem_image]
      refine ⟨y0, hy0, ?_⟩
      dsimp only [ray] at heq
      rw [div_eq_iff hsy_r_nz]; linarith
    have hray_edge_ne : ∀ e ∈ edgeList, orient e.1 e.2 (ray (tn n)) ≠ 0 := by
      intro e he hzero
      apply hnot_bad
      apply Finset.mem_union_left
      simp only [badT_edges, Finset.mem_image, List.mem_toFinset]
      refine ⟨e, he, ?_⟩
      have hlin : orient e.1 e.2 (ray (tn n)) =
          orient e.1 e.2 p + tn n * (((e.2.1 : ℝ) - (e.1.1 : ℝ)) * (sy * r) -
                                     ((e.2.2 : ℝ) - (e.1.2 : ℝ)) * sx) := by
        simp only [orient, ray]; ring
      rw [hlin] at hzero
      rw [div_eq_iff (hdir_edge_nz e he)]; linarith
    have hx_in : 0 < (ray (tn n)).1 ∧ (ray (tn n)).1 < 12 := by
      dsimp only [ray, sx]; split_ifs <;> constructor <;> linarith
    have hy_in : 0 < (ray (tn n)).2 ∧ (ray (tn n)).2 < 12 := by
      dsimp only [ray, sy]; split_ifs <;> constructor <;> nlinarith
    apply triangulation_covers_generic hok (ray (tn n)) hx_in.1 hx_in.2 hy_in.1 hy_in.2
    · exact_mod_cast hray_y_ne 5 (Finset.mem_union_left _ (by decide))
    · exact_mod_cast hray_y_ne 6 (Finset.mem_union_left _ (by decide))
    · exact_mod_cast hray_y_ne 7 (Finset.mem_union_left _ (by decide))
    · intro ti hti
      have hmem := List.mem_toFinset.mpr hti
      refine ⟨hray_y_ne ti.1.1.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ti, hmem, by simp⟩)),
              hray_y_ne ti.1.2.1.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ti, hmem, by simp⟩)),
              hray_y_ne ti.1.2.2.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ti, hmem, by simp⟩))⟩
    · intro ti hti
      refine ⟨hray_edge_ne (ti.1.1, ti.1.2.1) (List.mem_flatMap.mpr ⟨ti, hti, by simp⟩),
              hray_edge_ne (ti.1.2.1, ti.1.2.2) (List.mem_flatMap.mpr ⟨ti, hti, by simp⟩),
              hray_edge_ne (ti.1.2.2, ti.1.1) (List.mem_flatMap.mpr ⟨ti, hti, by simp⟩)⟩
  let pick : ℕ → {ti : Tri × Nat // ti ∈ tris} := fun n =>
    ⟨Classical.choose (hcov_n n), (Classical.choose_spec (hcov_n n)).1⟩
  have : Finite {ti : Tri × Nat // ti ∈ tris} := Finite.of_fintype _
  obtain ⟨⟨tstar, htstar⟩, hinf_fiber⟩ := Finite.exists_infinite_fiber pick
  have hlim : ∀ A B : ℝ, (∀ n, pick n = ⟨tstar, htstar⟩ → 0 ≤ A + tn n * B) → 0 ≤ A := by
    intro A B hge
    by_contra hneg; push Not at hneg
    obtain ⟨N, hN⟩ := exists_nat_gt (t0 * |B| / (-A))
    have hfin_lt : ({n : ℕ | n < N} : Set ℕ).Finite := Set.finite_lt_nat N
    have hinf_set : (pick ⁻¹' {⟨tstar, htstar⟩}).Infinite := Set.infinite_coe_iff.mp hinf_fiber
    have hex_ge : (pick ⁻¹' {⟨tstar, htstar⟩} \ {n : ℕ | n < N}).Nonempty :=
      (hinf_set.sdiff hfin_lt).nonempty
    obtain ⟨n, hn_eq, hn_ge⟩ := hex_ge
    have hn_ge' : N ≤ n := by simp only [Set.mem_ofPred_eq, not_lt] at hn_ge; exact hn_ge
    have hA_pos : 0 < -A := by linarith
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : t0 * |B| < (-A) * ((n : ℝ) + 2) := by
      have hNr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge'
      have h2 : t0 * |B| / (-A) < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hA_pos] at h2
      linarith
    have h2 : tn n * |B| < -A := by
      dsimp only [tn]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith
    have h3 : tn n * B ≤ tn n * |B| :=
      mul_le_mul_of_nonneg_left (le_abs_self B) (htn_in n).1.le
    have h4 := hge n hn_eq
    linarith
  refine ⟨tstar, htstar, ?_, ?_, ?_⟩
  · apply hlim _ (((tstar.1.2.1.1 : ℝ) - (tstar.1.1.1 : ℝ)) * (sy * r) -
                  ((tstar.1.2.1.2 : ℝ) - (tstar.1.1.2 : ℝ)) * sx)
    intro n hn
    have hsp := (Classical.choose_spec (hcov_n n)).2
    have hpeq : Classical.choose (hcov_n n) = tstar := congrArg Subtype.val hn
    rw [hpeq] at hsp
    have hlin : orient tstar.1.1 tstar.1.2.1 (ray (tn n)) =
        orient tstar.1.1 tstar.1.2.1 p + tn n *
          (((tstar.1.2.1.1 : ℝ) - (tstar.1.1.1 : ℝ)) * (sy * r) -
           ((tstar.1.2.1.2 : ℝ) - (tstar.1.1.2 : ℝ)) * sx) := by simp only [orient, ray]; ring
    linarith [hsp.1]
  · apply hlim _ (((tstar.1.2.2.1 : ℝ) - (tstar.1.2.1.1 : ℝ)) * (sy * r) -
                  ((tstar.1.2.2.2 : ℝ) - (tstar.1.2.1.2 : ℝ)) * sx)
    intro n hn
    have hsp := (Classical.choose_spec (hcov_n n)).2
    have hpeq : Classical.choose (hcov_n n) = tstar := congrArg Subtype.val hn
    rw [hpeq] at hsp
    have hlin : orient tstar.1.2.1 tstar.1.2.2 (ray (tn n)) =
        orient tstar.1.2.1 tstar.1.2.2 p + tn n *
          (((tstar.1.2.2.1 : ℝ) - (tstar.1.2.1.1 : ℝ)) * (sy * r) -
           ((tstar.1.2.2.2 : ℝ) - (tstar.1.2.1.2 : ℝ)) * sx) := by simp only [orient, ray]; ring
    linarith [hsp.2.1]
  · apply hlim _ (((tstar.1.1.1 : ℝ) - (tstar.1.2.2.1 : ℝ)) * (sy * r) -
                  ((tstar.1.1.2 : ℝ) - (tstar.1.2.2.2 : ℝ)) * sx)
    intro n hn
    have hsp := (Classical.choose_spec (hcov_n n)).2
    have hpeq : Classical.choose (hcov_n n) = tstar := congrArg Subtype.val hn
    rw [hpeq] at hsp
    have hlin : orient tstar.1.2.2 tstar.1.1 (ray (tn n)) =
        orient tstar.1.2.2 tstar.1.1 p + tn n *
          (((tstar.1.1.1 : ℝ) - (tstar.1.2.2.1 : ℝ)) * (sy * r) -
           ((tstar.1.1.2 : ℝ) - (tstar.1.2.2.2 : ℝ)) * sx) := by simp only [orient, ray]; ring
    linarith [hsp.2.2]

/-- Exact barycentric coordinates for any point `p` inside CCW triangle `(a, b, c)`. -/
lemma tri_barycentric {a b c : IPt} {p : ℝ × ℝ} (hdet : 0 < triDet (a, b, c))
    (hab : 0 ≤ orient a b p) (hbc : 0 ≤ orient b c p) (hca : 0 ≤ orient c a p) :
    let d : ℝ := (triDet (a, b, c) : ℝ)
    let wa : ℝ := orient b c p / d
    let wb : ℝ := orient c a p / d
    let wc : ℝ := orient a b p / d
    0 ≤ wa ∧ 0 ≤ wb ∧ 0 ≤ wc ∧
    wa + wb + wc = 1 ∧
    wa * (a.1 : ℝ) + wb * (b.1 : ℝ) + wc * (c.1 : ℝ) = p.1 ∧
    wa * (a.2 : ℝ) + wb * (b.2 : ℝ) + wc * (c.2 : ℝ) = p.2 := by
  have hd : (0 : ℝ) < (triDet (a, b, c) : ℝ) := by exact_mod_cast hdet
  refine ⟨div_nonneg hbc hd.le, div_nonneg hca hd.le, div_nonneg hab hd.le, ?_, ?_, ?_⟩
  · field_simp [hd.ne']
    have := orient_sum_det a b c p; linarith
  · field_simp [hd.ne']
    simp only [orient, triDet, Int.cast_sub, Int.cast_mul]; ring
  · field_simp [hd.ne']
    simp only [orient, triDet, Int.cast_sub, Int.cast_mul]; ring

/-! ### Part 3: Pure-Kernel Continuous Triangulation Certificates for ALL 7 Tiles -/

def tris_BLANK_q0 : List (Tri × Nat) := [
  (((0, 0), (12, 0), (12, 12)), 0)
]

def tris_BLANK_q1 : List (Tri × Nat) := [
  (((0, 0), (12, 12), (0, 12)), 0)
]

def tris_BLANK_q2 : List (Tri × Nat) := [
  
]

def tris_BLANK_q3 : List (Tri × Nat) := [
  
]

def tris_BLANK : List (Tri × Nat) := tris_BLANK_q0 ++ tris_BLANK_q1 ++ tris_BLANK_q2 ++ tris_BLANK_q3

theorem tile_BLANK_tri_ok : checkTriCover4 delta_BLANK faces_BLANK tris_BLANK_q0 tris_BLANK_q1 tris_BLANK_q2 tris_BLANK_q3 = true := by decide

theorem tile_BLANK_allFaces_ok : checkTileFaces delta_BLANK faces_BLANK = true :=
  tile_BLANK_faces_0_ok

def tris_STRAIGHT_q0 : List (Tri × Nat) := [
  (((10, 7), (12, 7), (12, 12)), 13),
  (((11, 6), (12, 6), (12, 7)), 49),
  (((11, 6), (12, 5), (12, 6)), 46),
  (((10, 5), (12, 0), (12, 5)), 6),
  (((0, 0), (2, 5), (0, 5)), 0),
  (((0, 0), (4, 5), (2, 5)), 1),
  (((0, 0), (6, 5), (4, 5)), 2),
  (((0, 0), (12, 0), (6, 5)), 3),
  (((6, 5), (12, 0), (8, 5)), 4),
  (((8, 5), (12, 0), (10, 5)), 5),
  (((0, 7), (2, 7), (0, 12)), 7),
  (((0, 12), (2, 7), (4, 7)), 8),
  (((0, 12), (4, 7), (6, 7)), 9)
]

def tris_STRAIGHT_q1 : List (Tri × Nat) := [
  (((0, 12), (6, 7), (12, 12)), 10),
  (((6, 7), (8, 7), (12, 12)), 11),
  (((8, 7), (10, 7), (12, 12)), 12),
  (((0, 5), (1, 6), (0, 6)), 14),
  (((0, 5), (2, 5), (1, 6)), 15),
  (((1, 6), (2, 5), (2, 6)), 16),
  (((0, 6), (1, 6), (0, 7)), 17),
  (((0, 7), (1, 6), (2, 7)), 18),
  (((1, 6), (2, 6), (2, 7)), 19),
  (((2, 5), (3, 6), (2, 6)), 20),
  (((2, 5), (4, 5), (3, 6)), 21),
  (((3, 6), (4, 5), (4, 6)), 22),
  (((2, 6), (3, 6), (2, 7)), 23)
]

def tris_STRAIGHT_q2 : List (Tri × Nat) := [
  (((2, 7), (3, 6), (4, 7)), 24),
  (((3, 6), (4, 6), (4, 7)), 25),
  (((4, 5), (5, 6), (4, 6)), 26),
  (((4, 5), (6, 5), (5, 6)), 27),
  (((5, 6), (6, 5), (6, 6)), 28),
  (((4, 6), (5, 6), (4, 7)), 29),
  (((4, 7), (5, 6), (6, 7)), 30),
  (((5, 6), (6, 6), (6, 7)), 31),
  (((6, 5), (7, 6), (6, 6)), 32),
  (((6, 5), (8, 5), (7, 6)), 33),
  (((7, 6), (8, 5), (8, 6)), 34),
  (((6, 6), (7, 6), (6, 7)), 35),
  (((6, 7), (7, 6), (8, 7)), 36)
]

def tris_STRAIGHT_q3 : List (Tri × Nat) := [
  (((7, 6), (8, 6), (8, 7)), 37),
  (((8, 5), (9, 6), (8, 6)), 38),
  (((8, 5), (10, 5), (9, 6)), 39),
  (((9, 6), (10, 5), (10, 6)), 40),
  (((8, 6), (9, 6), (8, 7)), 41),
  (((8, 7), (9, 6), (10, 7)), 42),
  (((9, 6), (10, 6), (10, 7)), 43),
  (((10, 5), (11, 6), (10, 6)), 44),
  (((10, 5), (12, 5), (11, 6)), 45),
  (((10, 6), (11, 6), (10, 7)), 47),
  (((10, 7), (11, 6), (12, 7)), 48)
]

def tris_STRAIGHT : List (Tri × Nat) := tris_STRAIGHT_q0 ++ tris_STRAIGHT_q1 ++ tris_STRAIGHT_q2 ++ tris_STRAIGHT_q3

theorem tile_STRAIGHT_tri_ok : checkTriCover4 delta_STRAIGHT faces_STRAIGHT tris_STRAIGHT_q0 tris_STRAIGHT_q1 tris_STRAIGHT_q2 tris_STRAIGHT_q3 = true := by decide

private lemma faces_STRAIGHT_chunks_eq : faces_STRAIGHT = [⟨(-36000), (-96000), 480000, 10⟩, ⟨(-24000), (-100800), 480000, 10⟩, ⟨(-12000), (-110400), 480000, 10⟩, ⟨0, (-748800), 2880000, 60⟩, ⟨12000, (-110400), 336000, 10⟩, ⟨24000, (-100800), 192000, 10⟩, ⟨36000, (-96000), 48000, 10⟩, ⟨(-36000), 96000, (-672000), 10⟩, ⟨(-24000), 100800, (-729600), 10⟩, ⟨(-12000), 110400, (-844800), 10⟩, ⟨0, 748800, (-6105600), 60⟩, ⟨12000, 110400, (-988800), 10⟩, ⟨24000, 100800, (-1017600), 10⟩, ⟨36000, 96000, (-1104000), 10⟩, ⟨(-3840), (-240), 1200, 1⟩, ⟨(-7200), (-960), 4800, 2⟩] ++ ([⟨(-3240), (-120), (-120), 1⟩, ⟨(-3840), 240, (-1680), 1⟩, ⟨(-7200), 960, (-6720), 2⟩, ⟨(-3240), 120, (-1560), 1⟩, ⟨(-2640), (-120), (-1320), 1⟩, ⟨(-4800), (-720), (-1200), 2⟩, ⟨(-2160), (-120), (-2760), 1⟩, ⟨(-2640), 120, (-2760), 1⟩, ⟨(-4800), 720, (-9840), 2⟩, ⟨(-2160), 120, (-4200), 1⟩, ⟨(-1440), (-120), (-5640), 1⟩, ⟨(-2400), (-720), (-10800), 2⟩, ⟨(-960), (-120), (-8040), 1⟩, ⟨(-1440), 120, (-7080), 1⟩, ⟨(-2400), 720, (-19440), 2⟩, ⟨(-960), 120, (-9480), 1⟩] ++ ([⟨960, (-120), (-19560), 1⟩, ⟨2400, (-720), (-39600), 2⟩, ⟨1440, (-120), (-22920), 1⟩, ⟨960, 120, (-21000), 1⟩, ⟨2400, 720, (-48240), 2⟩, ⟨1440, 120, (-24360), 1⟩, ⟨2160, (-120), (-28680), 1⟩, ⟨4800, (-720), (-58800), 2⟩, ⟨2640, (-120), (-33000), 1⟩, ⟨2160, 120, (-30120), 1⟩, ⟨4800, 720, (-67440), 2⟩, ⟨2640, 120, (-34440), 1⟩, ⟨3240, (-120), (-39000), 1⟩, ⟨7200, (-960), (-81600), 2⟩, ⟨3840, (-240), (-44880), 1⟩, ⟨3240, 120, (-40440), 1⟩] ++ ([⟨7200, 960, (-93120), 2⟩, ⟨3840, 240, (-47760), 1⟩]))) := rfl

theorem tile_STRAIGHT_allFaces_ok : checkTileFaces delta_STRAIGHT faces_STRAIGHT = true := by
  rw [faces_STRAIGHT_chunks_eq]
  exact checkTileFaces_append_ok tile_STRAIGHT_faces_0_ok (checkTileFaces_append_ok tile_STRAIGHT_faces_1_ok (checkTileFaces_append_ok tile_STRAIGHT_faces_2_ok (tile_STRAIGHT_faces_3_ok)))

def tris_TURN_q0 : List (Tri × Nat) := [
  (((7, 5), (12, 0), (12, 12)), 8),
  (((0, 7), (3, 7), (0, 12)), 0),
  (((0, 12), (3, 7), (5, 7)), 1),
  (((0, 12), (5, 7), (5, 9)), 2),
  (((0, 12), (5, 9), (5, 12)), 3),
  (((0, 0), (2, 5), (0, 5)), 4),
  (((0, 0), (4, 5), (2, 5)), 5),
  (((0, 0), (6, 5), (4, 5)), 6),
  (((0, 0), (12, 0), (6, 5)), 7),
  (((6, 5), (12, 0), (7, 5)), 13),
  (((7, 5), (12, 12), (7, 6)), 9),
  (((7, 6), (12, 12), (7, 8)), 10),
  (((7, 8), (12, 12), (7, 10)), 11)
]

def tris_TURN_q1 : List (Tri × Nat) := [
  (((7, 10), (12, 12), (7, 12)), 12),
  (((0, 5), (1, 6), (0, 6)), 14),
  (((0, 5), (2, 5), (1, 6)), 15),
  (((1, 6), (2, 5), (2, 6)), 16),
  (((2, 5), (3, 6), (2, 6)), 17),
  (((2, 5), (4, 5), (3, 6)), 18),
  (((3, 6), (4, 5), (4, 6)), 19),
  (((4, 5), (5, 6), (4, 6)), 20),
  (((4, 5), (6, 5), (5, 6)), 21),
  (((5, 6), (6, 5), (6, 6)), 22),
  (((0, 6), (1, 6), (0, 7)), 23),
  (((0, 7), (1, 6), (3, 7)), 24),
  (((1, 6), (2, 6), (3, 7)), 25)
]

def tris_TURN_q2 : List (Tri × Nat) := [
  (((2, 6), (3, 6), (3, 7)), 26),
  (((3, 6), (4, 6), (3, 7)), 27),
  (((3, 7), (4, 6), (5, 7)), 28),
  (((4, 6), (5, 6), (5, 7)), 29),
  (((5, 6), (6, 6), (5, 7)), 30),
  (((5, 7), (6, 6), (6, 7)), 31),
  (((5, 7), (6, 7), (6, 8)), 32),
  (((5, 7), (6, 8), (5, 9)), 33),
  (((5, 9), (6, 8), (6, 9)), 34),
  (((5, 9), (6, 9), (6, 10)), 35),
  (((5, 9), (6, 10), (6, 11)), 36),
  (((5, 9), (6, 11), (5, 12)), 37),
  (((5, 12), (6, 11), (6, 12)), 38)
]

def tris_TURN_q3 : List (Tri × Nat) := [
  (((6, 5), (7, 5), (6, 6)), 39),
  (((6, 6), (7, 5), (7, 6)), 40),
  (((6, 6), (7, 6), (6, 7)), 41),
  (((6, 7), (7, 6), (7, 8)), 42),
  (((6, 7), (7, 8), (6, 8)), 43),
  (((6, 8), (7, 8), (6, 9)), 44),
  (((6, 9), (7, 8), (7, 10)), 45),
  (((6, 9), (7, 10), (6, 10)), 46),
  (((6, 10), (7, 10), (6, 11)), 47),
  (((6, 11), (7, 10), (7, 12)), 48),
  (((6, 11), (7, 12), (6, 12)), 49)
]

def tris_TURN : List (Tri × Nat) := tris_TURN_q0 ++ tris_TURN_q1 ++ tris_TURN_q2 ++ tris_TURN_q3

theorem tile_TURN_tri_ok : checkTriCover4 delta_TURN faces_TURN tris_TURN_q0 tris_TURN_q1 tris_TURN_q2 tris_TURN_q3 = true := by decide

private lemma faces_TURN_chunks_eq : faces_TURN = [⟨(-176400), 144000, (-1008000), 15⟩, ⟨(-105600), 103200, (-758400), 10⟩, ⟨(-103200), 105600, (-787200), 10⟩, ⟨(-144000), 176400, (-1396800), 15⟩, ⟨(-122400), (-96000), 480000, 10⟩, ⟨(-110400), (-100800), 480000, 10⟩, ⟨(-36000), (-160320), 480000, 10⟩, ⟨0, (-1221120), 2880000, 60⟩, ⟨1206720, 0, (-11600640), 60⟩, ⟨92160, 6000, (-937920), 5⟩, ⟨169920, 24000, (-1847040), 10⟩, ⟨100800, 110400, (-2054400), 10⟩, ⟨96000, 122400, (-2140800), 10⟩, ⟨6000, (-94560), 168000, 5⟩, ⟨(-12600), (-240), 1200, 1⟩, ⟨(-24480), (-1200), 6000, 2⟩] ++ ([⟨(-11520), 120, (-2040), 1⟩, ⟨(-11280), 120, (-2520), 1⟩, ⟨(-22080), (-240), (-3600), 2⟩, ⟨(-10800), 120, (-3960), 1⟩, ⟨(-10320), 120, (-5880), 1⟩, ⟨(-7200), (-13200), 1680, 2⟩, ⟨(-1440), (-4440), (-22920), 1⟩, ⟨(-12600), 240, (-1680), 1⟩, ⟨(-35280), 3240, (-22680), 3⟩, ⟨(-11520), 600, (-4920), 1⟩, ⟨(-11280), 360, (-3960), 1⟩, ⟨(-10800), 360, (-5400), 1⟩, ⟨(-21120), 1200, (-15600), 2⟩, ⟨(-10320), 360, (-7320), 1⟩, ⟨(-1440), 360, (-51720), 1⟩, ⟨(-360), 1440, (-64680), 1⟩] ++ ([⟨(-360), 10320, (-126840), 1⟩, ⟨(-1200), 21120, (-254640), 2⟩, ⟨(-360), 10800, (-130680), 1⟩, ⟨(-360), 11280, (-135000), 1⟩, ⟨(-600), 11520, (-135960), 1⟩, ⟨(-3240), 35280, (-407160), 3⟩, ⟨(-240), 12600, (-150000), 1⟩, ⟨1200, (-4440), (-38760), 1⟩, ⟨6840, 1200, (-106440), 1⟩, ⟨6840, 1440, (-107880), 1⟩, ⟨15600, 4800, (-240720), 2⟩, ⟨(-120), 10320, (-128280), 1⟩, ⟨(-120), 10800, (-132120), 1⟩, ⟨240, 22080, (-271440), 2⟩, ⟨(-120), 11280, (-136440), 1⟩, ⟨(-120), 11520, (-138840), 1⟩] ++ ([⟨1200, 24480, (-302160), 2⟩, ⟨240, 12600, (-152880), 1⟩]))) := rfl

theorem tile_TURN_allFaces_ok : checkTileFaces delta_TURN faces_TURN = true := by
  rw [faces_TURN_chunks_eq]
  exact checkTileFaces_append_ok tile_TURN_faces_0_ok (checkTileFaces_append_ok tile_TURN_faces_1_ok (checkTileFaces_append_ok tile_TURN_faces_2_ok (tile_TURN_faces_3_ok)))

def tris_CLAUSE_3_q0 : List (Tri × Nat) := [
  (((9, 7), (12, 7), (12, 12)), 4),
  (((11, 6), (12, 6), (12, 7)), 34),
  (((11, 6), (12, 5), (12, 6)), 27),
  (((9, 5), (12, 0), (12, 5)), 12),
  (((0, 7), (3, 7), (0, 12)), 0),
  (((0, 12), (3, 7), (5, 7)), 1),
  (((0, 12), (5, 7), (7, 7)), 2),
  (((0, 12), (7, 7), (12, 12)), 2),
  (((7, 7), (9, 7), (12, 12)), 3),
  (((0, 0), (3, 5), (0, 5)), 5),
  (((0, 0), (5, 5), (3, 5)), 6),
  (((0, 0), (5, 3), (5, 5)), 7),
  (((0, 0), (5, 0), (5, 3)), 8),
  (((7, 0), (12, 0), (7, 3)), 9),
  (((7, 3), (12, 0), (7, 5)), 10),
  (((7, 5), (12, 0), (9, 5)), 11)
]

def tris_CLAUSE_3_q1 : List (Tri × Nat) := [
  (((0, 5), (1, 6), (0, 6)), 13),
  (((0, 5), (3, 5), (1, 6)), 14),
  (((1, 6), (3, 5), (2, 6)), 15),
  (((2, 6), (3, 5), (3, 6)), 16),
  (((3, 5), (4, 6), (3, 6)), 17),
  (((3, 5), (5, 5), (4, 6)), 18),
  (((4, 6), (5, 5), (5, 6)), 19),
  (((0, 6), (1, 6), (0, 7)), 20),
  (((0, 7), (1, 6), (3, 7)), 21),
  (((1, 6), (2, 6), (3, 7)), 22),
  (((2, 6), (3, 6), (3, 7)), 23),
  (((3, 6), (4, 6), (3, 7)), 24),
  (((3, 7), (4, 6), (5, 7)), 25),
  (((4, 6), (5, 6), (5, 7)), 26),
  (((9, 5), (12, 5), (11, 6)), 28),
  (((9, 5), (11, 6), (10, 6)), 29)
]

def tris_CLAUSE_3_q2 : List (Tri × Nat) := [
  (((9, 5), (10, 6), (9, 6)), 30),
  (((8, 6), (9, 5), (9, 6)), 31),
  (((7, 5), (9, 5), (8, 6)), 32),
  (((7, 5), (8, 6), (7, 6)), 33),
  (((9, 7), (11, 6), (12, 7)), 35),
  (((9, 7), (10, 6), (11, 6)), 36),
  (((9, 6), (10, 6), (9, 7)), 37),
  (((8, 6), (9, 6), (9, 7)), 38),
  (((7, 7), (8, 6), (9, 7)), 39),
  (((7, 6), (8, 6), (7, 7)), 40),
  (((5, 0), (6, 0), (6, 1)), 41),
  (((5, 0), (6, 1), (5, 3)), 42),
  (((5, 3), (6, 1), (6, 2)), 43),
  (((5, 3), (6, 2), (6, 3)), 44),
  (((5, 3), (6, 3), (6, 4)), 45),
  (((5, 3), (6, 4), (5, 5)), 46)
]

def tris_CLAUSE_3_q3 : List (Tri × Nat) := [
  (((5, 5), (6, 4), (6, 5)), 47),
  (((6, 0), (7, 0), (6, 1)), 48),
  (((6, 1), (7, 0), (7, 3)), 49),
  (((6, 1), (7, 3), (6, 2)), 50),
  (((6, 2), (7, 3), (6, 3)), 51),
  (((6, 3), (7, 3), (6, 4)), 52),
  (((6, 4), (7, 3), (7, 5)), 53),
  (((6, 4), (7, 5), (6, 5)), 54),
  (((5, 6), (6, 6), (5, 7)), 55),
  (((5, 7), (6, 6), (7, 7)), 56),
  (((6, 6), (7, 6), (7, 7)), 57),
  (((6, 6), (7, 5), (7, 6)), 58),
  (((6, 5), (7, 5), (6, 6)), 59),
  (((5, 5), (6, 5), (6, 6)), 60),
  (((5, 5), (6, 6), (5, 6)), 61)
]

def tris_CLAUSE_3 : List (Tri × Nat) := tris_CLAUSE_3_q0 ++ tris_CLAUSE_3_q1 ++ tris_CLAUSE_3_q2 ++ tris_CLAUSE_3_q3

theorem tile_CLAUSE_3_tri_ok : checkTriCover4 delta_CLAUSE_3 faces_CLAUSE_3 tris_CLAUSE_3_q0 tris_CLAUSE_3_q1 tris_CLAUSE_3_q2 tris_CLAUSE_3_q3 = true := by decide

private lemma faces_CLAUSE_3_chunks_eq : faces_CLAUSE_3 = [⟨(-172800), 144000, (-1008000), 15⟩, ⟨(-8400), 160080, (-1440960), 10⟩, ⟨0, 168480, (-1541760), 10⟩, ⟨8400, 160080, (-1541760), 10⟩, ⟨172800, 144000, (-3081600), 15⟩, ⟨(-176400), (-144000), 720000, 15⟩, ⟨(-105600), (-103200), 480000, 10⟩, ⟨(-103200), (-105600), 480000, 10⟩, ⟨(-144000), (-176400), 720000, 15⟩, ⟨144000, (-176400), (-1008000), 15⟩, ⟨103200, (-105600), (-758400), 10⟩, ⟨105600, (-103200), (-787200), 10⟩, ⟨176400, (-144000), (-1396800), 15⟩, ⟨(-12480), (-240), 1200, 1⟩, ⟨(-35280), (-2880), 14400, 3⟩, ⟨(-11280), 0, (-1440), 1⟩] ++ ([⟨(-11040), 240, (-3360), 1⟩, ⟨(-10800), 240, (-4080), 1⟩, ⟨(-21120), 0, (-7200), 2⟩, ⟨(-600), 9960, (-103200), 1⟩, ⟨(-12480), 240, (-1680), 1⟩, ⟨(-34560), 3600, (-25200), 3⟩, ⟨(-11280), 720, (-5760), 1⟩, ⟨(-11040), 480, (-4800), 1⟩, ⟨(-10800), 480, (-5520), 1⟩, ⟨(-1680), 20880, (-210240), 2⟩, ⟨(-600), 10200, (-104640), 1⟩, ⟨12480, (-240), (-148560), 1⟩, ⟨35280, (-2880), (-408960), 3⟩, ⟨11280, 0, (-136800), 1⟩, ⟨11040, 240, (-135840), 1⟩, ⟨10800, 240, (-133680), 1⟩] ++ ([⟨21120, 0, (-260640), 2⟩, ⟨600, 9960, (-110400), 1⟩, ⟨12480, 240, (-151440), 1⟩, ⟨34560, 3600, (-439920), 3⟩, ⟨11280, 720, (-141120), 1⟩, ⟨11040, 480, (-137280), 1⟩, ⟨10800, 480, (-135120), 1⟩, ⟨1680, 20880, (-230400), 2⟩, ⟨600, 10200, (-111840), 1⟩, ⟨(-240), (-12360), 1200, 1⟩, ⟨(-2520), (-35280), 12600, 3⟩, ⟨(-360), (-11520), 1080, 1⟩, ⟨(-120), (-11280), (-840), 1⟩, ⟨(-120), (-10800), (-2280), 1⟩, ⟨(-720), (-21120), (-3600), 2⟩, ⟨(-120), (-10320), (-4200), 1⟩] ++ ([⟨240, (-12360), (-1680), 1⟩, ⟨2520, (-35280), (-17640), 3⟩, ⟨360, (-11520), (-3240), 1⟩, ⟨120, (-11280), (-2280), 1⟩, ⟨120, (-10800), (-3720), 1⟩, ⟨720, (-21120), (-12240), 2⟩, ⟨120, (-10320), (-5640), 1⟩, ⟨(-360), 10200, (-105840), 1⟩, ⟨0, 21120, (-220320), 2⟩, ⟨360, 10200, (-110160), 1⟩, ⟨360, 9960, (-108720), 1⟩, ⟨120, 9720, (-105840), 1⟩, ⟨(-120), 9720, (-104400), 1⟩, ⟨(-360), 9960, (-104400), 1⟩]))) := rfl

theorem tile_CLAUSE_3_allFaces_ok : checkTileFaces delta_CLAUSE_3 faces_CLAUSE_3 = true := by
  rw [faces_CLAUSE_3_chunks_eq]
  exact checkTileFaces_append_ok tile_CLAUSE_3_faces_0_ok (checkTileFaces_append_ok tile_CLAUSE_3_faces_1_ok (checkTileFaces_append_ok tile_CLAUSE_3_faces_2_ok (tile_CLAUSE_3_faces_3_ok)))

def tris_CLAUSE_2_OPP_q0 : List (Tri × Nat) := [
  (((9, 7), (12, 7), (12, 12)), 4),
  (((11, 6), (12, 6), (12, 7)), 31),
  (((11, 6), (12, 5), (12, 6)), 24),
  (((9, 5), (12, 0), (12, 5)), 9),
  (((0, 7), (3, 7), (0, 12)), 0),
  (((0, 12), (3, 7), (5, 7)), 1),
  (((0, 12), (5, 7), (7, 7)), 2),
  (((0, 12), (7, 7), (12, 12)), 2),
  (((7, 7), (9, 7), (12, 12)), 3),
  (((0, 0), (3, 5), (0, 5)), 5),
  (((0, 0), (5, 5), (3, 5)), 6),
  (((0, 0), (12, 0), (7, 5)), 7)
]

def tris_CLAUSE_2_OPP_q1 : List (Tri × Nat) := [
  (((0, 0), (7, 5), (5, 5)), 7),
  (((7, 5), (12, 0), (9, 5)), 8),
  (((0, 5), (1, 6), (0, 6)), 10),
  (((0, 5), (3, 5), (1, 6)), 11),
  (((1, 6), (3, 5), (2, 6)), 12),
  (((2, 6), (3, 5), (3, 6)), 13),
  (((3, 5), (4, 6), (3, 6)), 14),
  (((3, 5), (5, 5), (4, 6)), 15),
  (((4, 6), (5, 5), (5, 6)), 16),
  (((0, 6), (1, 6), (0, 7)), 17),
  (((0, 7), (1, 6), (3, 7)), 18),
  (((1, 6), (2, 6), (3, 7)), 19)
]

def tris_CLAUSE_2_OPP_q2 : List (Tri × Nat) := [
  (((2, 6), (3, 6), (3, 7)), 20),
  (((3, 6), (4, 6), (3, 7)), 21),
  (((3, 7), (4, 6), (5, 7)), 22),
  (((4, 6), (5, 6), (5, 7)), 23),
  (((9, 5), (12, 5), (11, 6)), 25),
  (((9, 5), (11, 6), (10, 6)), 26),
  (((9, 5), (10, 6), (9, 6)), 27),
  (((8, 6), (9, 5), (9, 6)), 28),
  (((7, 5), (9, 5), (8, 6)), 29),
  (((7, 5), (8, 6), (7, 6)), 30),
  (((9, 7), (11, 6), (12, 7)), 32),
  (((9, 7), (10, 6), (11, 6)), 33)
]

def tris_CLAUSE_2_OPP_q3 : List (Tri × Nat) := [
  (((9, 6), (10, 6), (9, 7)), 34),
  (((8, 6), (9, 6), (9, 7)), 35),
  (((7, 7), (8, 6), (9, 7)), 36),
  (((7, 6), (8, 6), (7, 7)), 37),
  (((5, 6), (6, 6), (5, 7)), 38),
  (((5, 7), (6, 6), (7, 7)), 39),
  (((6, 6), (7, 6), (7, 7)), 40),
  (((6, 6), (7, 5), (7, 6)), 41),
  (((5, 5), (7, 5), (6, 6)), 42),
  (((5, 5), (6, 6), (5, 6)), 43)
]

def tris_CLAUSE_2_OPP : List (Tri × Nat) := tris_CLAUSE_2_OPP_q0 ++ tris_CLAUSE_2_OPP_q1 ++ tris_CLAUSE_2_OPP_q2 ++ tris_CLAUSE_2_OPP_q3

theorem tile_CLAUSE_2_OPP_tri_ok : checkTriCover4 delta_CLAUSE_2_OPP faces_CLAUSE_2_OPP tris_CLAUSE_2_OPP_q0 tris_CLAUSE_2_OPP_q1 tris_CLAUSE_2_OPP_q2 tris_CLAUSE_2_OPP_q3 = true := by decide

private lemma faces_CLAUSE_2_OPP_chunks_eq : faces_CLAUSE_2_OPP = [⟨(-28800), 144000, (-1008000), 15⟩, ⟨(-7200), 103200, (-758400), 10⟩, ⟨0, 110400, (-844800), 10⟩, ⟨7200, 103200, (-844800), 10⟩, ⟨28800, 144000, (-1353600), 15⟩, ⟨(-28800), (-144000), 720000, 15⟩, ⟨(-7200), (-103200), 480000, 10⟩, ⟨0, (-662400), 2880000, 60⟩, ⟨7200, (-103200), 393600, 10⟩, ⟨28800, (-144000), 374400, 15⟩, ⟨(-2520), (-240), 1200, 1⟩, ⟨(-5760), (-2520), 12600, 3⟩, ⟨(-1680), (-360), 1080, 1⟩, ⟨(-1440), (-120), (-840), 1⟩, ⟨(-960), (-120), (-2280), 1⟩, ⟨(-1440), (-720), (-3600), 2⟩] ++ ([⟨(-480), (-120), (-4200), 1⟩, ⟨(-2520), 240, (-1680), 1⟩, ⟨(-5760), 2520, (-17640), 3⟩, ⟨(-1680), 360, (-3240), 1⟩, ⟨(-1440), 120, (-2280), 1⟩, ⟨(-960), 120, (-3720), 1⟩, ⟨(-1440), 720, (-12240), 2⟩, ⟨(-480), 120, (-5640), 1⟩, ⟨2520, (-240), (-29040), 1⟩, ⟨5760, (-2520), (-56520), 3⟩, ⟨1680, (-360), (-19080), 1⟩, ⟨1440, (-120), (-18120), 1⟩, ⟨960, (-120), (-13800), 1⟩, ⟨1440, (-720), (-20880), 2⟩, ⟨480, (-120), (-9960), 1⟩, ⟨2520, 240, (-31920), 1⟩] ++ ([⟨5760, 2520, (-86760), 3⟩, ⟨1680, 360, (-23400), 1⟩, ⟨1440, 120, (-19560), 1⟩, ⟨960, 120, (-15240), 1⟩, ⟨1440, 720, (-29520), 2⟩, ⟨480, 120, (-11400), 1⟩, ⟨(-240), 120, (-6840), 1⟩, ⟨0, 720, (-19440), 2⟩, ⟨240, 120, (-9720), 1⟩, ⟨240, (-120), (-8280), 1⟩, ⟨0, (-720), (-10800), 2⟩, ⟨(-240), (-120), (-5400), 1⟩])) := rfl

theorem tile_CLAUSE_2_OPP_allFaces_ok : checkTileFaces delta_CLAUSE_2_OPP faces_CLAUSE_2_OPP = true := by
  rw [faces_CLAUSE_2_OPP_chunks_eq]
  exact checkTileFaces_append_ok tile_CLAUSE_2_OPP_faces_0_ok (checkTileFaces_append_ok tile_CLAUSE_2_OPP_faces_1_ok (tile_CLAUSE_2_OPP_faces_2_ok))

def tris_VARIABLE_A_q0 : List (Tri × Nat) := [
  (((10, 6), (12, 0), (12, 12)), 15),
  (((6, 6), (7, 5), (8, 6)), 0),
  (((6, 6), (8, 6), (7, 7)), 0),
  (((5, 6), (6, 6), (6, 7)), 20),
  (((6, 7), (7, 7), (7, 8)), 21),
  (((7, 7), (8, 7), (7, 8)), 22),
  (((8, 6), (9, 6), (8, 7)), 23),
  (((8, 5), (9, 6), (8, 6)), 24),
  (((7, 4), (8, 5), (7, 5)), 25),
  (((6, 5), (7, 4), (7, 5)), 26),
  (((5, 6), (6, 5), (6, 6)), 27),
  (((6, 6), (7, 7), (6, 7)), 28),
  (((7, 7), (8, 6), (8, 7)), 29),
  (((7, 5), (8, 5), (8, 6)), 30),
  (((6, 5), (7, 5), (6, 6)), 31),
  (((4, 6), (5, 6), (6, 7)), 32),
  (((7, 8), (8, 7), (7, 9)), 33),
  (((7, 3), (8, 5), (7, 4)), 34),
  (((0, 5), (1, 6), (0, 6)), 35),
  (((0, 5), (2, 5), (1, 6)), 36),
  (((1, 6), (2, 5), (2, 6)), 37),
  (((2, 5), (3, 6), (2, 6)), 38),
  (((2, 5), (4, 5), (3, 6)), 39),
  (((3, 6), (4, 5), (4, 6)), 40),
  (((0, 6), (1, 6), (0, 7)), 41)
]

def tris_VARIABLE_A_q1 : List (Tri × Nat) := [
  (((0, 7), (1, 6), (2, 7)), 42),
  (((1, 6), (2, 6), (2, 7)), 43),
  (((2, 6), (3, 6), (2, 7)), 44),
  (((2, 7), (3, 6), (4, 7)), 45),
  (((3, 6), (4, 6), (4, 7)), 46),
  (((5, 9), (6, 9), (6, 10)), 47),
  (((5, 9), (6, 10), (6, 11)), 48),
  (((5, 9), (6, 11), (5, 12)), 49),
  (((5, 12), (6, 11), (6, 12)), 50),
  (((6, 9), (7, 9), (7, 10)), 51),
  (((6, 9), (7, 10), (6, 10)), 52),
  (((6, 10), (7, 10), (6, 11)), 53),
  (((6, 11), (7, 10), (7, 12)), 54),
  (((6, 11), (7, 12), (6, 12)), 55),
  (((5, 0), (6, 0), (6, 1)), 56),
  (((5, 0), (6, 1), (5, 3)), 57),
  (((5, 3), (6, 1), (6, 2)), 58),
  (((5, 3), (6, 2), (6, 3)), 59),
  (((6, 3), (7, 2), (7, 3)), 60),
  (((6, 2), (7, 2), (6, 3)), 61),
  (((6, 1), (7, 2), (6, 2)), 62),
  (((6, 1), (7, 0), (7, 2)), 63),
  (((6, 0), (7, 0), (6, 1)), 64),
  (((0, 7), (2, 7), (0, 12)), 1),
  (((0, 12), (2, 7), (5, 9)), 2)
]

def tris_VARIABLE_A_q2 : List (Tri × Nat) := [
  (((0, 12), (5, 9), (5, 12)), 3),
  (((2, 7), (4, 7), (5, 9)), 4),
  (((4, 7), (5, 7), (6, 8)), 5),
  (((4, 7), (6, 8), (5, 9)), 5),
  (((4, 6), (5, 7), (4, 7)), 65),
  (((4, 6), (6, 7), (5, 7)), 66),
  (((5, 7), (6, 7), (6, 8)), 67),
  (((6, 7), (7, 8), (6, 8)), 68),
  (((6, 8), (7, 8), (7, 9)), 69),
  (((6, 8), (7, 9), (6, 9)), 70),
  (((5, 9), (6, 8), (6, 9)), 71),
  (((0, 0), (2, 5), (0, 5)), 6),
  (((0, 0), (5, 3), (2, 5)), 7),
  (((0, 0), (5, 0), (5, 3)), 8),
  (((2, 5), (5, 3), (4, 5)), 9),
  (((4, 5), (5, 3), (6, 4)), 10),
  (((4, 5), (6, 4), (5, 5)), 10),
  (((4, 5), (5, 5), (4, 6)), 72),
  (((4, 6), (5, 5), (5, 6)), 73),
  (((5, 5), (6, 5), (5, 6)), 74),
  (((5, 5), (6, 4), (6, 5)), 75),
  (((6, 4), (7, 4), (6, 5)), 76),
  (((6, 4), (7, 3), (7, 4)), 77),
  (((6, 3), (7, 3), (6, 4)), 78),
  (((5, 3), (6, 3), (6, 4)), 79)
]

def tris_VARIABLE_A_q3 : List (Tri × Nat) := [
  (((7, 9), (8, 7), (8, 8)), 80),
  (((7, 9), (8, 8), (8, 9)), 81),
  (((7, 9), (8, 9), (7, 10)), 82),
  (((8, 7), (9, 6), (9, 7)), 83),
  (((8, 7), (9, 7), (8, 8)), 84),
  (((9, 6), (10, 6), (9, 7)), 85),
  (((9, 5), (10, 6), (9, 6)), 86),
  (((8, 5), (9, 5), (9, 6)), 87),
  (((8, 4), (9, 5), (8, 5)), 88),
  (((7, 3), (8, 4), (8, 5)), 89),
  (((7, 3), (8, 3), (8, 4)), 90),
  (((7, 2), (8, 3), (7, 3)), 91),
  (((7, 10), (12, 12), (7, 12)), 11),
  (((7, 10), (8, 9), (12, 12)), 12),
  (((8, 8), (12, 12), (8, 9)), 92),
  (((8, 8), (9, 7), (12, 12)), 13),
  (((9, 7), (10, 6), (12, 12)), 14),
  (((9, 5), (12, 0), (10, 6)), 16),
  (((8, 4), (12, 0), (9, 5)), 17),
  (((8, 3), (12, 0), (8, 4)), 93),
  (((7, 2), (12, 0), (8, 3)), 18),
  (((7, 0), (12, 0), (7, 2)), 19)
]

def tris_VARIABLE_A : List (Tri × Nat) := tris_VARIABLE_A_q0 ++ tris_VARIABLE_A_q1 ++ tris_VARIABLE_A_q2 ++ tris_VARIABLE_A_q3

theorem tile_VARIABLE_A_tri_ok : checkTriCover4 delta_VARIABLE_A faces_VARIABLE_A tris_VARIABLE_A_q0 tris_VARIABLE_A_q1 tris_VARIABLE_A_q2 tris_VARIABLE_A_q3 = true := by decide

private lemma faces_VARIABLE_A_chunks_eq : faces_VARIABLE_A = [⟨19280, (-480), (-174240), 2⟩, ⟨(-115200), 96000, (-672000), 10⟩, ⟨(-196080), 191520, (-1386240), 19⟩, ⟨(-144000), 169200, (-1310400), 15⟩, ⟨(-38880), 36720, (-271440), 4⟩, ⟨5760, 1440, (-75600), 1⟩, ⟨(-115200), (-96000), 480000, 10⟩, ⟨(-196080), (-191520), 912000, 19⟩, ⟨(-144000), (-169200), 720000, 15⟩, ⟨(-39360), (-37440), 173760, 4⟩, ⟨18000, (-4320), (-178560), 3⟩, ⟨96000, 80200, (-1634400), 10⟩, ⟨80920, 21840, (-897120), 7⟩, ⟨100160, 15360, (-1002240), 8⟩, ⟨113760, 7200, (-1067520), 8⟩, ⟨406080, 0, (-3720960), 24⟩] ++ ([⟨110400, (-8320), (-940800), 8⟩, ⟨100800, (-14080), (-825600), 8⟩, ⟨81480, (-20720), (-641760), 7⟩, ⟨96000, (-80600), (-672000), 10⟩, ⟨6720, 0, (-71040), 1⟩, ⟨9400, 960, (-93840), 1⟩, ⟨9880, 960, (-97200), 1⟩, ⟨12040, 0, (-107760), 1⟩, ⟨12040, (-480), (-104880), 1⟩, ⟨9880, (-720), (-86400), 1⟩, ⟨9400, (-720), (-83040), 1⟩, ⟨6720, (-480), (-68160), 1⟩, ⟨9400, 0, (-87120), 1⟩, ⟨9880, 0, (-90480), 1⟩, ⟨9880, (-480), (-87600), 1⟩, ⟨9400, (-480), (-84240), 1⟩] ++ ([⟨6240, 480, (-71520), 1⟩, ⟨10360, 1440, (-104400), 1⟩, ⟨10440, (-1280), (-88080), 1⟩, ⟨(-11760), (-240), 1200, 1⟩, ⟨(-23040), (-960), 4800, 2⟩, ⟨(-11220), (-180), 300, 1⟩, ⟨(-10980), (-180), (-180), 1⟩, ⟨(-19680), (-2640), 6480, 2⟩, ⟨(-9480), (-960), 0, 1⟩, ⟨(-11760), 240, (-1680), 1⟩, ⟨(-23040), 960, (-6720), 2⟩, ⟨(-11220), 180, (-1860), 1⟩, ⟨(-10980), 180, (-2340), 1⟩, ⟨(-19440), 2880, (-27360), 2⟩, ⟨(-9480), 1200, (-12960), 1⟩, ⟨6000, 5560, (-113880), 1⟩] ++ ([⟨3780, 7780, (-122760), 1⟩, ⟨(-9660), 33840, (-357780), 3⟩, ⟨(-240), 14260, (-169920), 1⟩, ⟨8920, 2880, (-107280), 1⟩, ⟨6240, 5560, (-115320), 1⟩, ⟨6240, 7780, (-137520), 1⟩, ⟨12960, 16040, (-283200), 2⟩, ⟨240, 14260, (-172800), 1⟩, ⟨(-240), (-14540), 1200, 1⟩, ⟨(-10500), (-33840), 52500, 3⟩, ⟨3420, (-7820), (-27480), 1⟩, ⟨6240, (-5000), (-50040), 1⟩, ⟨8760, (-2720), (-72000), 1⟩, ⟨6480, (-5000), (-51480), 1⟩, ⟨6480, (-7820), (-45840), 1⟩, ⟨13440, (-16120), (-94080), 2⟩] ++ ([⟨240, (-14540), (-1680), 1⟩, ⟨5760, 1200, (-73920), 1⟩, ⟨6000, 960, (-73440), 1⟩, ⟨6000, 1200, (-75120), 1⟩, ⟨9160, 1200, (-94080), 1⟩, ⟨9160, 1440, (-96000), 1⟩, ⟨8920, 1680, (-96480), 1⟩, ⟨6000, 1680, (-78960), 1⟩, ⟨6000, (-960), (-61920), 1⟩, ⟨6240, (-720), (-64320), 1⟩, ⟨6480, (-720), (-65520), 1⟩, ⟨6480, (-960), (-64320), 1⟩, ⟨9160, (-960), (-80400), 1⟩, ⟨9160, (-1280), (-79120), 1⟩, ⟨8760, (-1680), (-75120), 1⟩, ⟨6240, (-1680), (-60000), 1⟩] ++ ([⟨10840, 1680, (-109920), 1⟩, ⟨11320, 2160, (-117600), 1⟩, ⟨11320, 2880, (-124080), 1⟩, ⟨12280, 240, (-111360), 1⟩, ⟨12280, 1680, (-121440), 1⟩, ⟨13560, 240, (-122880), 1⟩, ⟨13560, (-800), (-116640), 1⟩, ⟨12360, (-800), (-105840), 1⟩, ⟨12360, (-1520), (-102240), 1⟩, ⟨10920, (-1520), (-90720), 1⟩, ⟨11400, (-2000), (-92640), 1⟩, ⟨11400, (-2720), (-90480), 1⟩, ⟨49120, 8640, (-501120), 4⟩, ⟨49440, (-8000), (-401280), 4⟩]))))) := rfl

theorem tile_VARIABLE_A_allFaces_ok : checkTileFaces delta_VARIABLE_A faces_VARIABLE_A = true := by
  rw [faces_VARIABLE_A_chunks_eq]
  exact checkTileFaces_append_ok tile_VARIABLE_A_faces_0_ok (checkTileFaces_append_ok tile_VARIABLE_A_faces_1_ok (checkTileFaces_append_ok tile_VARIABLE_A_faces_2_ok (checkTileFaces_append_ok tile_VARIABLE_A_faces_3_ok (checkTileFaces_append_ok tile_VARIABLE_A_faces_4_ok (tile_VARIABLE_A_faces_5_ok)))))

def tris_VARIABLE_B_q0 : List (Tri × Nat) := [
  (((10, 6), (12, 0), (12, 12)), 15),
  (((6, 6), (7, 5), (8, 6)), 0),
  (((6, 6), (8, 6), (7, 7)), 0),
  (((5, 6), (6, 6), (6, 7)), 20),
  (((6, 7), (7, 7), (7, 8)), 21),
  (((7, 7), (8, 7), (7, 8)), 22),
  (((8, 6), (9, 6), (8, 7)), 23),
  (((8, 5), (9, 6), (8, 6)), 24),
  (((7, 4), (8, 5), (7, 5)), 25),
  (((6, 5), (7, 4), (7, 5)), 26),
  (((5, 6), (6, 5), (6, 6)), 27),
  (((6, 6), (7, 7), (6, 7)), 28),
  (((7, 7), (8, 6), (8, 7)), 29),
  (((7, 5), (8, 5), (8, 6)), 30),
  (((6, 5), (7, 5), (6, 6)), 31),
  (((4, 6), (6, 5), (5, 6)), 32),
  (((7, 8), (8, 7), (7, 9)), 33),
  (((6, 5), (7, 3), (7, 4)), 34),
  (((0, 5), (1, 6), (0, 6)), 35),
  (((0, 5), (2, 5), (1, 6)), 36),
  (((1, 6), (2, 5), (2, 6)), 37),
  (((2, 5), (3, 6), (2, 6)), 38),
  (((2, 5), (4, 5), (3, 6)), 39),
  (((3, 6), (4, 5), (4, 6)), 40),
  (((0, 6), (1, 6), (0, 7)), 41)
]

def tris_VARIABLE_B_q1 : List (Tri × Nat) := [
  (((0, 7), (1, 6), (2, 7)), 42),
  (((1, 6), (2, 6), (2, 7)), 43),
  (((2, 6), (3, 6), (2, 7)), 44),
  (((2, 7), (3, 6), (4, 7)), 45),
  (((3, 6), (4, 6), (4, 7)), 46),
  (((5, 9), (6, 9), (6, 10)), 47),
  (((5, 9), (6, 10), (6, 11)), 48),
  (((5, 9), (6, 11), (5, 12)), 49),
  (((5, 12), (6, 11), (6, 12)), 50),
  (((6, 9), (7, 9), (7, 10)), 51),
  (((6, 9), (7, 10), (6, 10)), 52),
  (((6, 10), (7, 10), (6, 11)), 53),
  (((6, 11), (7, 10), (7, 12)), 54),
  (((6, 11), (7, 12), (6, 12)), 55),
  (((5, 0), (6, 0), (6, 1)), 56),
  (((5, 0), (6, 1), (5, 3)), 57),
  (((5, 3), (6, 1), (6, 2)), 58),
  (((5, 3), (6, 2), (6, 3)), 59),
  (((6, 3), (7, 2), (7, 3)), 60),
  (((6, 2), (7, 2), (6, 3)), 61),
  (((6, 1), (7, 2), (6, 2)), 62),
  (((6, 1), (7, 0), (7, 2)), 63),
  (((6, 0), (7, 0), (6, 1)), 64),
  (((0, 7), (2, 7), (0, 12)), 1),
  (((0, 12), (2, 7), (5, 9)), 2)
]

def tris_VARIABLE_B_q2 : List (Tri × Nat) := [
  (((0, 12), (5, 9), (5, 12)), 3),
  (((2, 7), (4, 7), (5, 9)), 4),
  (((4, 7), (5, 7), (6, 8)), 5),
  (((4, 7), (6, 8), (5, 9)), 5),
  (((4, 6), (5, 7), (4, 7)), 65),
  (((4, 6), (5, 6), (5, 7)), 66),
  (((5, 6), (6, 7), (5, 7)), 67),
  (((5, 7), (6, 7), (6, 8)), 68),
  (((6, 7), (7, 8), (6, 8)), 69),
  (((6, 8), (7, 8), (7, 9)), 70),
  (((6, 8), (7, 9), (6, 9)), 71),
  (((5, 9), (6, 8), (6, 9)), 72),
  (((0, 0), (2, 5), (0, 5)), 6),
  (((0, 0), (5, 3), (2, 5)), 7),
  (((0, 0), (5, 0), (5, 3)), 8),
  (((2, 5), (5, 3), (4, 5)), 9),
  (((4, 5), (5, 3), (6, 4)), 10),
  (((4, 5), (6, 4), (5, 5)), 10),
  (((4, 5), (5, 5), (4, 6)), 73),
  (((4, 6), (5, 5), (6, 5)), 74),
  (((5, 5), (6, 4), (6, 5)), 75),
  (((6, 4), (7, 3), (6, 5)), 76),
  (((6, 3), (7, 3), (6, 4)), 77),
  (((5, 3), (6, 3), (6, 4)), 78),
  (((7, 9), (8, 7), (8, 8)), 79)
]

def tris_VARIABLE_B_q3 : List (Tri × Nat) := [
  (((7, 9), (8, 8), (8, 9)), 80),
  (((7, 9), (8, 9), (7, 10)), 81),
  (((8, 7), (9, 6), (9, 7)), 82),
  (((8, 7), (9, 7), (8, 8)), 83),
  (((9, 6), (10, 6), (9, 7)), 84),
  (((9, 5), (10, 6), (9, 6)), 85),
  (((8, 5), (9, 5), (9, 6)), 86),
  (((8, 4), (9, 5), (8, 5)), 87),
  (((7, 4), (8, 4), (8, 5)), 88),
  (((7, 3), (8, 4), (7, 4)), 89),
  (((7, 3), (8, 3), (8, 4)), 90),
  (((7, 2), (8, 3), (7, 3)), 91),
  (((7, 10), (12, 12), (7, 12)), 11),
  (((7, 10), (8, 9), (12, 12)), 12),
  (((8, 8), (12, 12), (8, 9)), 92),
  (((8, 8), (9, 7), (12, 12)), 13),
  (((9, 7), (10, 6), (12, 12)), 14),
  (((9, 5), (12, 0), (10, 6)), 16),
  (((8, 4), (12, 0), (9, 5)), 17),
  (((8, 3), (12, 0), (8, 4)), 93),
  (((7, 2), (12, 0), (8, 3)), 18),
  (((7, 0), (12, 0), (7, 2)), 19)
]

def tris_VARIABLE_B : List (Tri × Nat) := tris_VARIABLE_B_q0 ++ tris_VARIABLE_B_q1 ++ tris_VARIABLE_B_q2 ++ tris_VARIABLE_B_q3

theorem tile_VARIABLE_B_tri_ok : checkTriCover4 delta_VARIABLE_B faces_VARIABLE_B tris_VARIABLE_B_q0 tris_VARIABLE_B_q1 tris_VARIABLE_B_q2 tris_VARIABLE_B_q3 = true := by decide

private lemma faces_VARIABLE_B_chunks_eq : faces_VARIABLE_B = [⟨19280, 480, (-180000), 2⟩, ⟨(-115200), 96000, (-672000), 10⟩, ⟨(-196080), 191520, (-1386240), 19⟩, ⟨(-144000), 169200, (-1310400), 15⟩, ⟨(-39360), 37440, (-275520), 4⟩, ⟨6000, 1440, (-76800), 1⟩, ⟨(-115200), (-96000), 480000, 10⟩, ⟨(-196080), (-191520), 912000, 19⟩, ⟨(-144000), (-169200), 720000, 15⟩, ⟨(-38880), (-36720), 169200, 4⟩, ⟨17280, (-4320), (-174960), 3⟩, ⟨96000, 80950, (-1643400), 10⟩, ⟨81550, 20790, (-892080), 7⟩, ⟨100880, 14160, (-996480), 8⟩, ⟨111680, 7680, (-1048320), 8⟩, ⟨404160, 0, (-3697920), 24⟩] ++ ([⟨114560, (-6720), (-990720), 8⟩, ⟨104960, (-12480), (-875520), 8⟩, ⟨78400, (-28280), (-604800), 7⟩, ⟨96000, (-80400), (-672000), 10⟩, ⟨6720, 480, (-73920), 1⟩, ⟨9400, 720, (-91680), 1⟩, ⟨9880, 720, (-95040), 1⟩, ⟨12040, 480, (-110640), 1⟩, ⟨12040, 0, (-107760), 1⟩, ⟨9880, (-480), (-88080), 1⟩, ⟨9400, (-480), (-84720), 1⟩, ⟨6720, 0, (-71040), 1⟩, ⟨9400, 480, (-90000), 1⟩, ⟨9880, 480, (-93360), 1⟩, ⟨9880, 0, (-90480), 1⟩, ⟨9400, 0, (-87120), 1⟩] ++ ([⟨6240, (-480), (-65760), 1⟩, ⟨10360, 1200, (-102240), 1⟩, ⟨8920, (-960), (-79440), 1⟩, ⟨(-11760), (-240), 1200, 1⟩, ⟨(-23040), (-960), 4800, 2⟩, ⟨(-11220), (-180), 300, 1⟩, ⟨(-10980), (-180), (-180), 1⟩, ⟨(-19440), (-2880), 7200, 2⟩, ⟨(-9480), (-1200), 1440, 1⟩, ⟨(-11760), 240, (-1680), 1⟩, ⟨(-23040), 960, (-6720), 2⟩, ⟨(-11220), 180, (-1860), 1⟩, ⟨(-10980), 180, (-2340), 1⟩, ⟨(-19680), 2640, (-25200), 2⟩, ⟨(-9480), 960, (-11520), 1⟩, ⟨6240, 4930, (-109410), 1⟩] ++ ([⟨3315, 7855, (-121110), 1⟩, ⟨(-10605), 33840, (-353055), 3⟩, ⟨(-240), 14575, (-173700), 1⟩, ⟨8680, 2730, (-104250), 1⟩, ⟨6480, 4930, (-110850), 1⟩, ⟨6480, 7855, (-140100), 1⟩, ⟨13440, 16190, (-288360), 2⟩, ⟨240, 14575, (-176580), 1⟩, ⟨(-240), (-14280), 1200, 1⟩, ⟨(-9720), (-33840), 48600, 3⟩, ⟨3720, (-7800), (-29040), 1⟩, ⟨6000, (-5520), (-47280), 1⟩, ⟨7960, (-3800), (-64200), 1⟩, ⟨6240, (-5520), (-48720), 1⟩, ⟨6240, (-7800), (-44160), 1⟩, ⟨12960, (-16080), (-90720), 2⟩] ++ ([⟨240, (-14280), (-1680), 1⟩, ⟨6000, 960, (-73440), 1⟩, ⟨6240, 720, (-72960), 1⟩, ⟨6480, 720, (-74160), 1⟩, ⟨6480, 960, (-75840), 1⟩, ⟨9160, 960, (-91920), 1⟩, ⟨9160, 1200, (-93840), 1⟩, ⟨8680, 1680, (-94800), 1⟩, ⟨6240, 1680, (-80160), 1⟩, ⟨5760, (-1200), (-59520), 1⟩, ⟨6000, (-960), (-61920), 1⟩, ⟨6000, (-1200), (-60720), 1⟩, ⟨8440, (-1200), (-75360), 1⟩, ⟨7960, (-1680), (-70560), 1⟩, ⟨6000, (-1680), (-58800), 1⟩, ⟨10840, 1440, (-107760), 1⟩] ++ ([⟨11410, 2010, (-116880), 1⟩, ⟨11410, 2730, (-123360), 1⟩, ⟨12280, 720, (-114240), 1⟩, ⟨12280, 1440, (-119280), 1⟩, ⟨13720, 720, (-127200), 1⟩, ⟨13720, (-240), (-121440), 1⟩, ⟨12280, (-240), (-108480), 1⟩, ⟨12280, (-720), (-106080), 1⟩, ⟨10120, (-720), (-88800), 1⟩, ⟨10120, (-960), (-87840), 1⟩, ⟨10960, (-1800), (-91200), 1⟩, ⟨10960, (-3800), (-85200), 1⟩, ⟨49480, 8040, (-498240), 4⟩, ⟨51520, (-7200), (-426240), 4⟩]))))) := rfl

theorem tile_VARIABLE_B_allFaces_ok : checkTileFaces delta_VARIABLE_B faces_VARIABLE_B = true := by
  rw [faces_VARIABLE_B_chunks_eq]
  exact checkTileFaces_append_ok tile_VARIABLE_B_faces_0_ok (checkTileFaces_append_ok tile_VARIABLE_B_faces_1_ok (checkTileFaces_append_ok tile_VARIABLE_B_faces_2_ok (checkTileFaces_append_ok tile_VARIABLE_B_faces_3_ok (checkTileFaces_append_ok tile_VARIABLE_B_faces_4_ok (tile_VARIABLE_B_faces_5_ok)))))

/-! ### Part 4: Unified Tile Library (`TileKind`) & All 8 Dihedral Symmetries (`Sym8`) -/

inductive TileKind where
  | BLANK | STRAIGHT | TURN | CLAUSE_3 | CLAUSE_2_OPP | VARIABLE_A | VARIABLE_B
  deriving DecidableEq

def tileDelta : TileKind → Nat → Nat → Int
  | .BLANK => delta_BLANK
  | .STRAIGHT => delta_STRAIGHT
  | .TURN => delta_TURN
  | .CLAUSE_3 => delta_CLAUSE_3
  | .CLAUSE_2_OPP => delta_CLAUSE_2_OPP
  | .VARIABLE_A => delta_VARIABLE_A
  | .VARIABLE_B => delta_VARIABLE_B

def tileFaces : TileKind → List TileFace
  | .BLANK => faces_BLANK
  | .STRAIGHT => faces_STRAIGHT
  | .TURN => faces_TURN
  | .CLAUSE_3 => faces_CLAUSE_3
  | .CLAUSE_2_OPP => faces_CLAUSE_2_OPP
  | .VARIABLE_A => faces_VARIABLE_A
  | .VARIABLE_B => faces_VARIABLE_B

def tileTris : TileKind → List (Tri × Nat)
  | .BLANK => tris_BLANK
  | .STRAIGHT => tris_STRAIGHT
  | .TURN => tris_TURN
  | .CLAUSE_3 => tris_CLAUSE_3
  | .CLAUSE_2_OPP => tris_CLAUSE_2_OPP
  | .VARIABLE_A => tris_VARIABLE_A
  | .VARIABLE_B => tris_VARIABLE_B

def tileOpenFlags : TileKind → Bool × Bool × Bool × Bool
  | .BLANK => (false, false, false, false)
  | .STRAIGHT => (true, true, false, false)
  | .TURN => (true, false, false, true)
  | .CLAUSE_3 => (true, true, true, false)
  | .CLAUSE_2_OPP => (true, true, false, false)
  | .VARIABLE_A => (true, false, true, true)
  | .VARIABLE_B => (true, false, true, true)

theorem tileKind_grid_ok (k : TileKind) :
    let fl := tileOpenFlags k
    checkTileGrid (tileDelta k) fl.1 fl.2.1 fl.2.2.1 fl.2.2.2 (tileFaces k) = true := by
  cases k with
  | BLANK => exact tile_BLANK_grid_ok
  | STRAIGHT => exact tile_STRAIGHT_grid_ok
  | TURN => exact tile_TURN_grid_ok
  | CLAUSE_3 => exact tile_CLAUSE_3_grid_ok
  | CLAUSE_2_OPP => exact tile_CLAUSE_2_OPP_grid_ok
  | VARIABLE_A => exact tile_VARIABLE_A_grid_ok
  | VARIABLE_B => exact tile_VARIABLE_B_grid_ok

theorem tileKind_allFaces_ok (k : TileKind) :
    checkTileFaces (tileDelta k) (tileFaces k) = true := by
  cases k with
  | BLANK => exact tile_BLANK_allFaces_ok
  | STRAIGHT => exact tile_STRAIGHT_allFaces_ok
  | TURN => exact tile_TURN_allFaces_ok
  | CLAUSE_3 => exact tile_CLAUSE_3_allFaces_ok
  | CLAUSE_2_OPP => exact tile_CLAUSE_2_OPP_allFaces_ok
  | VARIABLE_A => exact tile_VARIABLE_A_allFaces_ok
  | VARIABLE_B => exact tile_VARIABLE_B_allFaces_ok

def tileTrisQ (k : TileKind) :
    List (Tri × Nat) × List (Tri × Nat) × List (Tri × Nat) × List (Tri × Nat) :=
  match k with
  | .BLANK => (tris_BLANK_q0, tris_BLANK_q1, tris_BLANK_q2, tris_BLANK_q3)
  | .STRAIGHT => (tris_STRAIGHT_q0, tris_STRAIGHT_q1, tris_STRAIGHT_q2, tris_STRAIGHT_q3)
  | .TURN => (tris_TURN_q0, tris_TURN_q1, tris_TURN_q2, tris_TURN_q3)
  | .CLAUSE_3 => (tris_CLAUSE_3_q0, tris_CLAUSE_3_q1, tris_CLAUSE_3_q2, tris_CLAUSE_3_q3)
  | .CLAUSE_2_OPP => (tris_CLAUSE_2_OPP_q0, tris_CLAUSE_2_OPP_q1, tris_CLAUSE_2_OPP_q2, tris_CLAUSE_2_OPP_q3)
  | .VARIABLE_A => (tris_VARIABLE_A_q0, tris_VARIABLE_A_q1, tris_VARIABLE_A_q2, tris_VARIABLE_A_q3)
  | .VARIABLE_B => (tris_VARIABLE_B_q0, tris_VARIABLE_B_q1, tris_VARIABLE_B_q2, tris_VARIABLE_B_q3)

theorem tileKind_tri_ok (k : TileKind) :
    let q := tileTrisQ k
    checkTriCover4 (tileDelta k) (tileFaces k) q.1 q.2.1 q.2.2.1 q.2.2.2 = true := by
  cases k with
  | BLANK => exact tile_BLANK_tri_ok
  | STRAIGHT => exact tile_STRAIGHT_tri_ok
  | TURN => exact tile_TURN_tri_ok
  | CLAUSE_3 => exact tile_CLAUSE_3_tri_ok
  | CLAUSE_2_OPP => exact tile_CLAUSE_2_OPP_tri_ok
  | VARIABLE_A => exact tile_VARIABLE_A_tri_ok
  | VARIABLE_B => exact tile_VARIABLE_B_tri_ok

/-- All 8 dihedral symmetries of the `12 × 12` square `[0, 12]²`. -/
inductive Sym8 where
  | id | r90 | r180 | r270 | fx | fy | d1 | d2
  deriving DecidableEq

def symApply (s : Sym8) (u v : Nat) : Nat × Nat :=
  match s with
  | .id => (u, v)
  | .r90 => (v, 12 - u)
  | .r180 => (12 - u, 12 - v)
  | .r270 => (12 - v, u)
  | .fx => (12 - u, v)
  | .fy => (u, 12 - v)
  | .d1 => (v, u)
  | .d2 => (12 - v, 12 - u)

def symInv : Sym8 → Sym8
  | .id => .id | .r90 => .r270 | .r180 => .r180 | .r270 => .r90
  | .fx => .fx | .fy => .fy | .d1 => .d1 | .d2 => .d2

def symApplyReal (s : Sym8) (p : ℝ × ℝ) : ℝ × ℝ :=
  match s with
  | .id => (p.1, p.2)
  | .r90 => (p.2, 12 - p.1)
  | .r180 => (12 - p.1, 12 - p.2)
  | .r270 => (12 - p.2, p.1)
  | .fx => (12 - p.1, p.2)
  | .fy => (p.1, 12 - p.2)
  | .d1 => (p.2, p.1)
  | .d2 => (12 - p.2, 12 - p.1)

def symFace (s : Sym8) (f : TileFace) : TileFace :=
  match s with
  | .id => f
  | .r90 => ⟨-f.sy, f.sx, f.c + 12 * f.sy, f.det⟩
  | .r180 => ⟨-f.sx, -f.sy, f.c + 12 * f.sx + 12 * f.sy, f.det⟩
  | .r270 => ⟨f.sy, -f.sx, f.c + 12 * f.sx, f.det⟩
  | .fx => ⟨-f.sx, f.sy, f.c + 12 * f.sx, f.det⟩
  | .fy => ⟨f.sx, -f.sy, f.c + 12 * f.sy, f.det⟩
  | .d1 => ⟨f.sy, f.sx, f.c, f.det⟩
  | .d2 => ⟨-f.sy, -f.sx, f.c + 12 * f.sx + 12 * f.sy, f.det⟩

lemma symApply_bounds (s : Sym8) {u v : Nat} (hu : u ≤ 12) (hv : v ≤ 12) :
    (symApply s u v).1 ≤ 12 ∧ (symApply s u v).2 ≤ 12 := by
  cases s <;> simp [symApply] <;> omega

lemma symApply_inv (s : Sym8) {u v : Nat} (hu : u ≤ 12) (hv : v ≤ 12) :
    let q := symApply s u v
    symApply (symInv s) q.1 q.2 = (u, v) := by
  cases s <;> simp [symApply, symInv] <;> omega

lemma symApplyReal_bounds (s : Sym8) {p : ℝ × ℝ}
    (hx0 : 0 ≤ p.1) (hx12 : p.1 ≤ 12) (hy0 : 0 ≤ p.2) (hy12 : p.2 ≤ 12) :
    0 ≤ (symApplyReal s p).1 ∧ (symApplyReal s p).1 ≤ 12 ∧
    0 ≤ (symApplyReal s p).2 ∧ (symApplyReal s p).2 ≤ 12 := by
  cases s <;> simp only [symApplyReal] <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma symFace_eval (s : Sym8) (f : TileFace) {u v : Nat} (hu : u ≤ 12) (hv : v ≤ 12) :
    let sf := symFace s f
    let q := symApply s u v
    sf.sx * Int.ofNat u + sf.sy * Int.ofNat v + sf.c =
      f.sx * Int.ofNat q.1 + f.sy * Int.ofNat q.2 + f.c := by
  cases s <;> simp only [symFace, symApply, Int.ofNat_eq_natCast] <;>
    have hu' : ((12 - u : Nat) : Int) = 12 - (u : Int) := by omega
  all_goals
    try (have hv' : ((12 - v : Nat) : Int) = 12 - (v : Int) := by omega)
    try rw [hu']
    try rw [hv']
    ring

lemma symInv_inv (s : Sym8) : symInv (symInv s) = s := by
  cases s <;> rfl

lemma symApplyReal_inv_combo (s : Sym8) (wa wb wc : ℝ) (a b c q : ℝ × ℝ)
    (hw : wa + wb + wc = 1)
    (hx : wa * a.1 + wb * b.1 + wc * c.1 = (symApplyReal s q).1)
    (hy : wa * a.2 + wb * b.2 + wc * c.2 = (symApplyReal s q).2) :
    wa * (symApplyReal (symInv s) a).1 + wb * (symApplyReal (symInv s) b).1 + wc * (symApplyReal (symInv s) c).1 = q.1 ∧
    wa * (symApplyReal (symInv s) a).2 + wb * (symApplyReal (symInv s) b).2 + wc * (symApplyReal (symInv s) c).2 = q.2 := by
  cases s <;> simp only [symInv, symApplyReal] at hx hy ⊢ <;> constructor <;> linarith

lemma symApply_cast_real (s : Sym8) {v : IPt} (hv1 : 0 ≤ v.1 ∧ v.1 ≤ 12) (hv2 : 0 ≤ v.2 ∧ v.2 ≤ 12) :
    (((symApply s v.1.toNat v.2.toNat).1 : Nat) : ℝ) = (symApplyReal s ((v.1 : ℝ), (v.2 : ℝ))).1 ∧
    (((symApply s v.1.toNat v.2.toNat).2 : Nat) : ℝ) = (symApplyReal s ((v.1 : ℝ), (v.2 : ℝ))).2 := by
  have h1 : (v.1.toNat : ℝ) = (v.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hv1.1
  have h2 : (v.2.toNat : ℝ) = (v.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hv2.1
  cases s <;> simp only [symApply, symApplyReal]
  all_goals
    constructor
    all_goals
      try (rw [Nat.cast_sub (by omega : v.1.toNat ≤ 12)])
      try (rw [Nat.cast_sub (by omega : v.2.toNat ≤ 12)])
      simp only [Nat.cast_ofNat, h1, h2]

lemma symFace_det (s : Sym8) (f : TileFace) : (symFace s f).det = f.det := by
  cases s <;> rfl

lemma symFace_l1_slope (s : Sym8) (f : TileFace) :
    (symFace s f).sx.natAbs + (symFace s f).sy.natAbs = f.sx.natAbs + f.sy.natAbs := by
  cases s <;> simp [symFace, Int.natAbs_neg, Nat.add_comm]

/-! ### Part 5: Arbitrary `W × H` Tile Assembly → `RegularSubdiv` & All Fixed Dimensions `d ≥ 3`! -/

structure TileGrid (W H : ℕ) where
  hW : 1 ≤ W
  hH : 1 ≤ H
  cell : Fin W → Fin H → TileKind × Sym8

def TileGrid.cellDelta {W H : ℕ} (G : TileGrid W H) (gx : Fin W) (gy : Fin H) (u v : Nat) : Int :=
  let (k, s) := G.cell gx gy
  let q := symApply s u v
  tileDelta k q.1 q.2

def TileGrid.Matching {W H : ℕ} (G : TileGrid W H) : Prop :=
  (∀ (gx : Nat) (hx : gx + 1 < W) (gy : Fin H) (t : Nat), t ≤ 12 →
    G.cellDelta ⟨gx, by omega⟩ gy 12 t = G.cellDelta ⟨gx + 1, hx⟩ gy 0 t) ∧
  (∀ (gx : Fin W) (gy : Nat) (hy : gy + 1 < H) (t : Nat), t ≤ 12 →
    G.cellDelta gx ⟨gy, by omega⟩ t 12 = G.cellDelta gx ⟨gy + 1, hy⟩ t 0)

def TileGrid.globalDelta {W H : ℕ} (G : TileGrid W H) (w : GridPt) : Int :=
  let gx : Nat := min (W - 1) (w.1.toNat / 12)
  let gy : Nat := min (H - 1) (w.2.toNat / 12)
  let u : Nat := w.1.toNat - 12 * gx
  let v : Nat := w.2.toNat - 12 * gy
  if hx : gx < W then
    if hy : gy < H then
      if u ≤ 12 ∧ v ≤ 12 then G.cellDelta ⟨gx, hx⟩ ⟨gy, hy⟩ u v else DELTA_MAX
    else DELTA_MAX
  else DELTA_MAX

def TileGrid.globalPhi {W H : ℕ} (G : TileGrid W H) (w : GridPt) : Int :=
  C_CONST * (coarse1D 12 w.1 + coarse1D 12 w.2) + G.globalDelta w

lemma TileGrid.globalDelta_bounds {W H : ℕ} (G : TileGrid W H) (w : GridPt) :
    DELTA_MIN ≤ G.globalDelta w ∧ G.globalDelta w ≤ DELTA_MAX := by
  dsimp only [TileGrid.globalDelta]
  split_ifs with hx hy h12
  · dsimp only [TileGrid.cellDelta]
    set cs := G.cell ⟨min (W - 1) (w.1.toNat / 12), hx⟩ ⟨min (H - 1) (w.2.toNat / 12), hy⟩
    have hq := symApply_bounds cs.2 h12.1 h12.2
    have hg := tileKind_grid_ok cs.1
    simp only [checkTileGrid, Bool.and_eq_true] at hg
    have h1 := allNat_iff.mp
      (allNat_iff.mp hg.1.1 (symApply cs.2 (w.1.toNat - 12 * min (W - 1) (w.1.toNat / 12))
                                          (w.2.toNat - 12 * min (H - 1) (w.2.toNat / 12))).1 (by omega))
      (symApply cs.2 (w.1.toNat - 12 * min (W - 1) (w.1.toNat / 12))
                     (w.2.toNat - 12 * min (H - 1) (w.2.toNat / 12))).2 (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1
  · exact ⟨by decide, le_refl _⟩
  · exact ⟨by decide, le_refl _⟩
  · exact ⟨by decide, le_refl _⟩

lemma TileGrid.globalDelta_eq_cellDelta {W H : ℕ} (G : TileGrid W H) (hm : G.Matching)
    (gx : Fin W) (gy : Fin H) {x y : Int}
    (hx0 : (gx.val : Int) * 12 ≤ x) (hx1 : x ≤ ((gx.val : Int) + 1) * 12)
    (hy0 : (gy.val : Int) * 12 ≤ y) (hy1 : y ≤ ((gy.val : Int) + 1) * 12) :
    G.globalDelta (x, y) = G.cellDelta gx gy (x - (gx.val : Int) * 12).toNat (y - (gy.val : Int) * 12).toNat := by
  have hW := G.hW; have hH := G.hH
  let gx' : Nat := min (W - 1) (x.toNat / 12)
  let gy' : Nat := min (H - 1) (y.toNat / 12)
  have hgx'_lt : gx' < W := by dsimp [gx']; omega
  have hgy'_lt : gy' < H := by dsimp [gy']; omega
  have huv_le : x.toNat - 12 * gx' ≤ 12 ∧ y.toNat - 12 * gy' ≤ 12 := by
    dsimp [gx', gy']; constructor <;> omega
  have hgd : G.globalDelta (x, y) = G.cellDelta ⟨gx', hgx'_lt⟩ ⟨gy', hgy'_lt⟩ (x.toNat - 12 * gx') (y.toNat - 12 * gy') := by
    dsimp only [TileGrid.globalDelta]
    split_ifs with h1
    · rfl
    · exact absurd hgx'_lt h1
  rw [hgd]
  have hstepX : ∀ (gy0 : Fin H) (v : Nat), v ≤ 12 →
      G.cellDelta ⟨gx', hgx'_lt⟩ gy0 (x.toNat - 12 * gx') v =
      G.cellDelta gx gy0 (x - (gx.val : Int) * 12).toNat v := by
    intro gy0 v hv
    by_cases hright : x = ((gx.val : Int) + 1) * 12 ∧ gx.val + 1 < W
    · have hgx'_eq : gx' = gx.val + 1 := by dsimp [gx']; omega
      have hu0 : x.toNat - 12 * gx' = 0 := by omega
      have hu12 : (x - (gx.val : Int) * 12).toNat = 12 := by omega
      rw [hu0, hu12]
      have hfin : (⟨gx', hgx'_lt⟩ : Fin W) = ⟨gx.val + 1, hright.2⟩ := Fin.ext hgx'_eq
      rw [hfin, ← hm.1 gx.val hright.2 gy0 v hv]
    · have hgx'_eq : gx' = gx.val := by dsimp [gx']; omega
      have hueq : x.toNat - 12 * gx' = (x - (gx.val : Int) * 12).toNat := by omega
      have hfin : (⟨gx', hgx'_lt⟩ : Fin W) = gx := Fin.ext hgx'_eq
      rw [hfin, hueq]
  have hv_le : y.toNat - 12 * gy' ≤ 12 := by dsimp [gy']; omega
  rw [hstepX ⟨gy', hgy'_lt⟩ (y.toNat - 12 * gy') hv_le]
  by_cases htop : y = ((gy.val : Int) + 1) * 12 ∧ gy.val + 1 < H
  · have hgy'_eq : gy' = gy.val + 1 := by dsimp [gy']; omega
    have hv0 : y.toNat - 12 * gy' = 0 := by omega
    have hv12 : (y - (gy.val : Int) * 12).toNat = 12 := by omega
    rw [hv0, hv12]
    have hfin : (⟨gy', hgy'_lt⟩ : Fin H) = ⟨gy.val + 1, htop.2⟩ := Fin.ext hgy'_eq
    rw [hfin, ← hm.2 gx gy.val htop.2 _ (by omega)]
  · have hgy'_eq : gy' = gy.val := by dsimp [gy']; omega
    have hveq : y.toNat - 12 * gy' = (y - (gy.val : Int) * 12).toNat := by omega
    have hfin : (⟨gy', hgy'_lt⟩ : Fin H) = gy := Fin.ext hgy'_eq
    rw [hfin, hveq]

def TileGrid.liftFace {W H : ℕ} (G : TileGrid W H) (gx : Fin W) (gy : Fin H) (f : TileFace) : SubdivFace :=
  let (k, s) := G.cell gx gy
  let sf := symFace s f
  let sx_loc : ℚ := (sf.sx : ℚ) / (sf.det : ℚ)
  let sy_loc : ℚ := (sf.sy : ℚ) / (sf.det : ℚ)
  let c_loc  : ℚ := (sf.c : ℚ) / (sf.det : ℚ)
  let sx_glob : ℚ := (C_CONST : ℚ) * (gx.val : ℚ) + sx_loc
  let sy_glob : ℚ := (C_CONST : ℚ) * (gy.val : ℚ) + sy_loc
  let c_glob : ℚ :=
    (C_CONST : ℚ) * (-(6 : ℚ) * (gx.val : ℚ) * ((gx.val : ℚ) + 1) -
                     (6 : ℚ) * (gy.val : ℚ) * ((gy.val : ℚ) + 1)) -
    sx_loc * (12 * (gx.val : ℚ)) - sy_loc * (12 * (gy.val : ℚ)) + c_loc
  let localPts : Finset GridPt :=
    ((Finset.range 13) ×ˢ (Finset.range 13)).filter
      (fun uv => isTight (tileDelta k) f (symApply s uv.1 uv.2).1 (symApply s uv.1 uv.2).2 = true)
    |>.image (fun uv => (((12 * gx.val + uv.1 : Nat) : Int), ((12 * gy.val + uv.2 : Nat) : Int)))
  { pts := localPts, sx := sx_glob, sy := sy_glob, c := c_glob }

noncomputable def TileGrid.allGlobalFaces {W H : ℕ} (G : TileGrid W H) : Finset SubdivFace := by
  classical
  exact ((Finset.univ : Finset (Fin W)) ×ˢ (Finset.univ : Finset (Fin H))).biUnion (fun cellIdx =>
    let (k, _) := G.cell cellIdx.1 cellIdx.2
    (tileFaces k).toFinset.image (fun f => G.liftFace cellIdx.1 cellIdx.2 f))

private lemma liftFace_eval_eq {W H : ℕ} (G : TileGrid W H) (gx : Fin W) (gy : Fin H)
    (f : TileFace) (x y : Int) :
    let (_, s) := G.cell gx gy
    let sf := symFace s f
    let sx_loc : ℝ := (sf.sx : ℝ) / (sf.det : ℝ)
    let sy_loc : ℝ := (sf.sy : ℝ) / (sf.det : ℝ)
    let c_loc : ℝ := (sf.c : ℝ) / (sf.det : ℝ)
    (G.liftFace gx gy f).evalReal (x : ℝ) (y : ℝ) =
      (C_CONST : ℝ) * ((((gx.val : Int) : ℝ) * (x : ℝ) - (12 : ℝ) * ((gx.val : Int) : ℝ) * (((gx.val : Int) : ℝ) + 1) / 2) +
                       (((gy.val : Int) : ℝ) * (y : ℝ) - (12 : ℝ) * ((gy.val : Int) : ℝ) * (((gy.val : Int) : ℝ) + 1) / 2)) +
      (sx_loc * ((x - (gx.val : Int) * 12 : Int) : ℝ) +
       sy_loc * ((y - (gy.val : Int) * 12 : Int) : ℝ) + c_loc) := by
  simp only [TileGrid.liftFace, SubdivFace.evalReal, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  ring

private lemma cell_face_local_props {W H : ℕ} (G : TileGrid W H) (gx : Fin W) (gy : Fin H)
    {f : TileFace} (hf : f ∈ tileFaces (G.cell gx gy).1) :
    let (k, s) := G.cell gx gy
    let sf := symFace s f
    (0 < sf.det) ∧
    (|(sf.sx : ℝ) / (sf.det : ℝ)| + |(sf.sy : ℝ) / (sf.det : ℝ)| ≤ (S_MAX : ℝ)) ∧
    (∀ u v : Nat, u ≤ 12 → v ≤ 12 →
      let q := symApply s u v
      if isTight (tileDelta k) f q.1 q.2 = true then
        (sf.sx : ℝ) / (sf.det : ℝ) * (u : ℝ) + (sf.sy : ℝ) / (sf.det : ℝ) * (v : ℝ) +
          (sf.c : ℝ) / (sf.det : ℝ) = (G.cellDelta gx gy u v : ℝ)
      else
        (sf.sx : ℝ) / (sf.det : ℝ) * (u : ℝ) + (sf.sy : ℝ) / (sf.det : ℝ) * (v : ℝ) +
          (sf.c : ℝ) / (sf.det : ℝ) + (G_MIN : ℝ) ≤ (G.cellDelta gx gy u v : ℝ)) := by
  set cs := G.cell gx gy
  have hcheck := allList_iff.mp (tileKind_allFaces_ok cs.1) f hf
  simp only [checkOneFace, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨hdet, hslope⟩, hpts⟩
  have hdet_sf : 0 < (symFace cs.2 f).det := by rw [symFace_det]; exact hdet
  have hdetR : (0 : ℝ) < ((symFace cs.2 f).det : ℝ) := by exact_mod_cast hdet_sf
  refine ⟨hdet_sf, ?_, ?_⟩
  · rw [abs_div, abs_div, abs_of_pos hdetR, ← add_div, div_le_iff₀ hdetR]
    have hsl : (((symFace cs.2 f).sx.natAbs + (symFace cs.2 f).sy.natAbs : Nat) : Int) ≤ S_MAX * (symFace cs.2 f).det := by
      rw [symFace_l1_slope, symFace_det]; exact hslope
    have hsl' : ((symFace cs.2 f).sx.natAbs : Int) + ((symFace cs.2 f).sy.natAbs : Int) ≤
        S_MAX * (symFace cs.2 f).det := by omega
    have h1 : |((symFace cs.2 f).sx : ℝ)| = ((symFace cs.2 f).sx.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h2 : |((symFace cs.2 f).sy : ℝ)| = ((symFace cs.2 f).sy.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1, h2]
    have hslR : ((((symFace cs.2 f).sx.natAbs : Int) + ((symFace cs.2 f).sy.natAbs : Int) : Int) : ℝ) ≤
        ((S_MAX * (symFace cs.2 f).det : Int) : ℝ) := Int.cast_le.mpr hsl'
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_mul] using hslR
  · intro u v hu hv
    have hq := symApply_bounds cs.2 hu hv
    have hp := allNat_iff.mp (allNat_iff.mp hpts (symApply cs.2 u v).1 (by omega)) (symApply cs.2 u v).2 (by omega)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    have hev := symFace_eval cs.2 f hu hv
    have hdet_eq : (symFace cs.2 f).det = f.det := symFace_det cs.2 f
    have hcd : G.cellDelta gx gy u v = tileDelta cs.1 (symApply cs.2 u v).1 (symApply cs.2 u v).2 := rfl
    dsimp only
    change if isTight (tileDelta cs.1) f (symApply cs.2 u v).1 (symApply cs.2 u v).2 = true then
      ((symFace cs.2 f).sx : ℝ) / ((symFace cs.2 f).det : ℝ) * (u : ℝ) +
        ((symFace cs.2 f).sy : ℝ) / ((symFace cs.2 f).det : ℝ) * (v : ℝ) +
        ((symFace cs.2 f).c : ℝ) / ((symFace cs.2 f).det : ℝ) = (G.cellDelta gx gy u v : ℝ)
      else
      ((symFace cs.2 f).sx : ℝ) / ((symFace cs.2 f).det : ℝ) * (u : ℝ) +
        ((symFace cs.2 f).sy : ℝ) / ((symFace cs.2 f).det : ℝ) * (v : ℝ) +
        ((symFace cs.2 f).c : ℝ) / ((symFace cs.2 f).det : ℝ) + (G_MIN : ℝ) ≤ (G.cellDelta gx gy u v : ℝ)
    rw [hcd]
    split_ifs with ht
    · simp only [isTight, beq_iff_eq] at ht
      have heqZ : (symFace cs.2 f).sx * Int.ofNat u + (symFace cs.2 f).sy * Int.ofNat v + (symFace cs.2 f).c =
          tileDelta cs.1 (symApply cs.2 u v).1 (symApply cs.2 u v).2 * (symFace cs.2 f).det := by
        rw [hev, hdet_eq, ← ht]
      have heqR : ((symFace cs.2 f).sx : ℝ) * (u : ℝ) + ((symFace cs.2 f).sy : ℝ) * (v : ℝ) +
          ((symFace cs.2 f).c : ℝ) =
          (tileDelta cs.1 (symApply cs.2 u v).1 (symApply cs.2 u v).2 : ℝ) * ((symFace cs.2 f).det : ℝ) := by
        exact_mod_cast heqZ
      have hrew : ((symFace cs.2 f).sx : ℝ) / ((symFace cs.2 f).det : ℝ) * (u : ℝ) +
          ((symFace cs.2 f).sy : ℝ) / ((symFace cs.2 f).det : ℝ) * (v : ℝ) +
          ((symFace cs.2 f).c : ℝ) / ((symFace cs.2 f).det : ℝ) =
          (((symFace cs.2 f).sx : ℝ) * (u : ℝ) + ((symFace cs.2 f).sy : ℝ) * (v : ℝ) +
           ((symFace cs.2 f).c : ℝ)) / ((symFace cs.2 f).det : ℝ) := by ring
      rw [hrew, div_eq_iff hdetR.ne']
      exact heqR
    · rcases hp with hzero | hgap
      · exfalso; apply ht; simp only [isTight, beq_iff_eq]; omega
      · have hgapZ : (symFace cs.2 f).sx * Int.ofNat u + (symFace cs.2 f).sy * Int.ofNat v +
            (symFace cs.2 f).c + G_MIN * (symFace cs.2 f).det ≤
            tileDelta cs.1 (symApply cs.2 u v).1 (symApply cs.2 u v).2 * (symFace cs.2 f).det := by
          rw [hev, hdet_eq]; omega
        have hgapR : ((symFace cs.2 f).sx : ℝ) * (u : ℝ) + ((symFace cs.2 f).sy : ℝ) * (v : ℝ) +
            ((symFace cs.2 f).c : ℝ) + (G_MIN : ℝ) * ((symFace cs.2 f).det : ℝ) ≤
            (tileDelta cs.1 (symApply cs.2 u v).1 (symApply cs.2 u v).2 : ℝ) * ((symFace cs.2 f).det : ℝ) := by
          exact_mod_cast hgapZ
        have hrew : ((symFace cs.2 f).sx : ℝ) / ((symFace cs.2 f).det : ℝ) * (u : ℝ) +
            ((symFace cs.2 f).sy : ℝ) / ((symFace cs.2 f).det : ℝ) * (v : ℝ) +
            ((symFace cs.2 f).c : ℝ) / ((symFace cs.2 f).det : ℝ) + (G_MIN : ℝ) =
            (((symFace cs.2 f).sx : ℝ) * (u : ℝ) + ((symFace cs.2 f).sy : ℝ) * (v : ℝ) +
             ((symFace cs.2 f).c : ℝ) + (G_MIN : ℝ) * ((symFace cs.2 f).det : ℝ)) /
            ((symFace cs.2 f).det : ℝ) := by field_simp [hdetR.ne']
        rw [hrew, div_le_iff₀ hdetR]; linarith

private lemma mem_allGlobalFaces {W H : ℕ} (G : TileGrid W H) {F : SubdivFace} :
    F ∈ G.allGlobalFaces ↔
      ∃ (gx : Fin W) (gy : Fin H) (f : TileFace), f ∈ tileFaces (G.cell gx gy).1 ∧ G.liftFace gx gy f = F := by
  classical
  simp only [TileGrid.allGlobalFaces, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ,
    true_and, Finset.mem_image, List.mem_toFinset, Prod.exists]

/-- Master Bridge Theorem 1 (`assembledRegularSubdiv`):
    ANY boundary-matching `W × H` grid of our 7 certified concrete tiles from `Tiles.lean`
    produces a complete `RegularSubdiv (rectGrid (12 * W) (12 * H)) (G.globalPhi) 240`,
    including the continuous real convex-hull centroid covering axiom `cover_hull`! -/
noncomputable def TileGrid.assembledRegularSubdiv {W H : ℕ} (G : TileGrid W H) (hm : G.Matching) :
    RegularSubdiv (rectGrid (12 * W) (12 * H)) G.globalPhi 240 where
  faces := G.allGlobalFaces
  nonempty := by
    have h0W : 0 < W := G.hW
    have h0H : 0 < H := G.hH
    have hgrid := tileKind_grid_ok (G.cell ⟨0, h0W⟩ ⟨0, h0H⟩).1
    simp only [checkTileGrid, Bool.and_eq_true] at hgrid
    obtain ⟨f, hf, _⟩ := anyList_iff.mp (allNat_iff.mp (allNat_iff.mp hgrid.2 0 (by omega)) 0 (by omega))
    exact ⟨G.liftFace ⟨0, h0W⟩ ⟨0, h0H⟩ f, (mem_allGlobalFaces G).mpr ⟨⟨0, h0W⟩, ⟨0, h0H⟩, f, hf, rfl⟩⟩
  sub_D := by
    intro F hF w hw
    obtain ⟨gx, gy, f, _, rfl⟩ := (mem_allGlobalFaces G).mp hF
    simp only [TileGrid.liftFace, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hw
    obtain ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, _⟩, rfl⟩ := hw
    rw [mem_rectGrid_iff]
    refine ⟨by omega, by have := gx.isLt; omega, by omega, by have := gy.isLt; omega⟩
  tight := by
    intro F hF w hw
    obtain ⟨gx, gy, f, hf, rfl⟩ := (mem_allGlobalFaces G).mp hF
    simp only [TileGrid.liftFace, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hw
    obtain ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, htight⟩, rfl⟩ := hw
    have hprops := (cell_face_local_props G gx gy hf).2.2 u v (by omega) (by omega)
    simp only [htight, ↓reduceIte] at hprops
    rw [liftFace_eval_eq]
    have hx_ex := coarse1D_exact_on_tile (K := 12) (by omega) (gx.val : Int)
      (t := ((12 * gx.val + u : Nat) : Int)) (by omega) (by omega)
    have hy_ex := coarse1D_exact_on_tile (K := 12) (by omega) (gy.val : Int)
      (t := ((12 * gy.val + v : Nat) : Int)) (by omega) (by omega)
    have hxR : (coarse1D 12 ((12 * gx.val + u : Nat) : Int) : ℝ) =
        ((gx.val : Int) : ℝ) * (((12 * gx.val + u : Nat) : Int) : ℝ) -
        (12 : ℝ) * ((gx.val : Int) : ℝ) * (((gx.val : Int) : ℝ) + 1) / 2 := by
      have : (2 : ℝ) * (coarse1D 12 ((12 * gx.val + u : Nat) : Int) : ℝ) =
          2 * ((gx.val : Int) : ℝ) * (((12 * gx.val + u : Nat) : Int) : ℝ) -
          (12 : ℝ) * ((gx.val : Int) : ℝ) * (((gx.val : Int) : ℝ) + 1) := by exact_mod_cast hx_ex
      linarith
    have hyR : (coarse1D 12 ((12 * gy.val + v : Nat) : Int) : ℝ) =
        ((gy.val : Int) : ℝ) * (((12 * gy.val + v : Nat) : Int) : ℝ) -
        (12 : ℝ) * ((gy.val : Int) : ℝ) * (((gy.val : Int) : ℝ) + 1) / 2 := by
      have : (2 : ℝ) * (coarse1D 12 ((12 * gy.val + v : Nat) : Int) : ℝ) =
          2 * ((gy.val : Int) : ℝ) * (((12 * gy.val + v : Nat) : Int) : ℝ) -
          (12 : ℝ) * ((gy.val : Int) : ℝ) * (((gy.val : Int) : ℝ) + 1) := by exact_mod_cast hy_ex
      linarith
    have hgd := G.globalDelta_eq_cellDelta hm gx gy (x := ((12 * gx.val + u : Nat) : Int))
      (y := ((12 * gy.val + v : Nat) : Int)) (by omega) (by omega) (by omega) (by omega)
    have hu_eq : (((12 * gx.val + u : Nat) : Int) - (gx.val : Int) * 12) = (u : Int) := by omega
    have hv_eq : (((12 * gy.val + v : Nat) : Int) - (gy.val : Int) * 12) = (v : Int) := by omega
    have hu_nat : (((12 * gx.val + u : Nat) : Int) - (gx.val : Int) * 12).toNat = u := by omega
    have hv_nat : (((12 * gy.val + v : Nat) : Int) - (gy.val : Int) * 12).toNat = v := by omega
    rw [hu_nat, hv_nat] at hgd
    simp only [TileGrid.globalPhi, Int.cast_add, Int.cast_mul, hgd, hxR, hyR, hu_eq, hv_eq,
      Int.cast_natCast]
    linarith
  gap := by
    intro F hF w _ hnot
    obtain ⟨gx, gy, f, hf, rfl⟩ := (mem_allGlobalFaces G).mp hF
    obtain ⟨_, hslope, hloc⟩ := cell_face_local_props G gx gy hf
    rw [liftFace_eval_eq]
    by_cases hin : (gx.val : Int) * 12 ≤ w.1 ∧ w.1 ≤ ((gx.val : Int) + 1) * 12 ∧
                   (gy.val : Int) * 12 ≤ w.2 ∧ w.2 ≤ ((gy.val : Int) + 1) * 12
    · set u : Nat := (w.1 - (gx.val : Int) * 12).toNat
      set v : Nat := (w.2 - (gy.val : Int) * 12).toNat
      have hu12 : u ≤ 12 := by omega
      have hv12 : v ≤ 12 := by omega
      have hnt : isTight (tileDelta (G.cell gx gy).1) f
          (symApply (G.cell gx gy).2 u v).1 (symApply (G.cell gx gy).2 u v).2 = false := by
        by_contra htrue
        have ht : isTight (tileDelta (G.cell gx gy).1) f
            (symApply (G.cell gx gy).2 u v).1 (symApply (G.cell gx gy).2 u v).2 = true := by
          cases h : isTight (tileDelta (G.cell gx gy).1) f
            (symApply (G.cell gx gy).2 u v).1 (symApply (G.cell gx gy).2 u v).2
          · exact absurd h htrue
          · rfl
        apply hnot
        simp only [TileGrid.liftFace, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range]
        refine ⟨(u, v), ⟨⟨by omega, by omega⟩, ht⟩, ?_⟩
        apply Prod.ext <;> dsimp [u, v] <;> omega
      have hgap := hloc u v hu12 hv12
      simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hgap
      have hx_ex := coarse1D_exact_on_tile (K := 12) (by omega) (gx.val : Int) hin.1 hin.2.1
      have hy_ex := coarse1D_exact_on_tile (K := 12) (by omega) (gy.val : Int) hin.2.2.1 hin.2.2.2
      have hxR : (coarse1D 12 w.1 : ℝ) =
          ((gx.val : Int) : ℝ) * (w.1 : ℝ) -
          (12 : ℝ) * ((gx.val : Int) : ℝ) * (((gx.val : Int) : ℝ) + 1) / 2 := by
        have : (2 : ℝ) * (coarse1D 12 w.1 : ℝ) =
            2 * ((gx.val : Int) : ℝ) * (w.1 : ℝ) -
            (12 : ℝ) * ((gx.val : Int) : ℝ) * (((gx.val : Int) : ℝ) + 1) := by exact_mod_cast hx_ex
        linarith
      have hyR : (coarse1D 12 w.2 : ℝ) =
          ((gy.val : Int) : ℝ) * (w.2 : ℝ) -
          (12 : ℝ) * ((gy.val : Int) : ℝ) * (((gy.val : Int) : ℝ) + 1) / 2 := by
        have : (2 : ℝ) * (coarse1D 12 w.2 : ℝ) =
            2 * ((gy.val : Int) : ℝ) * (w.2 : ℝ) -
            (12 : ℝ) * ((gy.val : Int) : ℝ) * (((gy.val : Int) : ℝ) + 1) := by exact_mod_cast hy_ex
        linarith
      have hgd := G.globalDelta_eq_cellDelta hm gx gy hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
      have hu_eq : (w.1 - (gx.val : Int) * 12) = (u : Int) := by dsimp [u]; omega
      have hv_eq : (w.2 - (gy.val : Int) * 12) = (v : Int) := by dsimp [v]; omega
      simp only [TileGrid.globalPhi, Int.cast_add, Int.cast_mul, hgd, hxR, hyR, hu_eq, hv_eq,
        Int.toNat_natCast, Int.cast_natCast]
      have hG : (G_MIN : ℝ) = 240 := by norm_num [G_MIN]
      linarith
    · have hDmax : ∀ p q : GridPt, (G.globalDelta p : ℝ) - (G.globalDelta q : ℝ) ≤
          ((DELTA_MAX - DELTA_MIN : Int) : ℝ) := by
        intro p q
        have hp := G.globalDelta_bounds p
        have hq := G.globalDelta_bounds q
        have h1 : (DELTA_MIN : ℝ) ≤ (G.globalDelta q : ℝ) := by exact_mod_cast hq.1
        have h2 : (G.globalDelta p : ℝ) ≤ (DELTA_MAX : ℝ) := by exact_mod_cast hp.2
        simp only [Int.cast_sub]; linarith
      have hC_bound : ((DELTA_MAX - DELTA_MIN : Int) : ℝ) + (S_MAX : ℝ) + (240 : ℝ) ≤ (C_CONST : ℝ) := by
        have h1 := universal_constant_bound
        have h2 : (((DELTA_MAX - DELTA_MIN) + S_MAX + G_MIN : Int) : ℝ) ≤ (C_CONST : ℝ) := by
          exact_mod_cast h1
        simp only [G_MIN, Int.cast_add, Int.cast_ofNat] at h2
        exact h2
      have hloc_le : ∀ x y : Int, (gx.val : Int) * 12 ≤ x → x ≤ ((gx.val : Int) + 1) * 12 →
          (gy.val : Int) * 12 ≤ y → y ≤ ((gy.val : Int) + 1) * 12 →
          ((symFace (G.cell gx gy).2 f).sx : ℝ) / ((symFace (G.cell gx gy).2 f).det : ℝ) *
            ((x - (gx.val : Int) * 12 : Int) : ℝ) +
          ((symFace (G.cell gx gy).2 f).sy : ℝ) / ((symFace (G.cell gx gy).2 f).det : ℝ) *
            ((y - (gy.val : Int) * 12 : Int) : ℝ) +
          ((symFace (G.cell gx gy).2 f).c : ℝ) / ((symFace (G.cell gx gy).2 f).det : ℝ) ≤
          (G.globalDelta (x, y) : ℝ) := by
        intro x y hx0 hx1 hy0 hy1
        set u : Nat := (x - (gx.val : Int) * 12).toNat
        set v : Nat := (y - (gy.val : Int) * 12).toNat
        have hgd := G.globalDelta_eq_cellDelta hm gx gy hx0 hx1 hy0 hy1
        have hp := hloc u v (by omega) (by omega)
        have hu_eq : (x - (gx.val : Int) * 12) = (u : Int) := by dsimp [u]; omega
        have hv_eq : (y - (gy.val : Int) * 12) = (v : Int) := by dsimp [v]; omega
        rw [hgd, hu_eq, hv_eq]; simp only [Int.toNat_natCast, Int.cast_natCast]
        dsimp only at hp
        split_ifs at hp
        · linarith
        · have hG : (G_MIN : ℝ) = 240 := by norm_num [G_MIN]
          linarith
      have hglob := global_tile_assembly_gap (K := 12) (by omega) (C := C_CONST) (δ := G.globalDelta)
        (g := 240) (Smax := (S_MAX : ℝ)) (Dmax := ((DELTA_MAX - DELTA_MIN : Int) : ℝ))
        hDmax hC_bound (by norm_num) (by norm_num [S_MAX]) (by norm_num [DELTA_MAX, DELTA_MIN])
        (gx.val : Int) (gy.val : Int)
        (((symFace (G.cell gx gy).2 f).sx : ℝ) / ((symFace (G.cell gx gy).2 f).det : ℝ))
        (((symFace (G.cell gx gy).2 f).sy : ℝ) / ((symFace (G.cell gx gy).2 f).det : ℝ))
        (((symFace (G.cell gx gy).2 f).c : ℝ) / ((symFace (G.cell gx gy).2 f).det : ℝ))
        hslope hloc_le w.1 w.2 hin
      simpa only [TileGrid.globalPhi, Int.cast_add, Int.cast_mul, Nat.cast_ofNat] using hglob
  cover_hull := by
    intro S' hSD hSne
    have hcard_pos : (0 : ℝ) < (S'.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    let px : ℝ := (∑ w ∈ S', (w.1 : ℝ)) / (S'.card : ℝ)
    let py : ℝ := (∑ w ∈ S', (w.2 : ℝ)) / (S'.card : ℝ)
    have hpx_bounds : 0 ≤ px ∧ px ≤ (12 * W : ℝ) := by
      dsimp only [px]
      constructor
      · apply div_nonneg _ hcard_pos.le
        apply Finset.sum_nonneg; intro w hw
        have := (mem_rectGrid_iff.mp (hSD hw)).1; exact_mod_cast this
      · rw [div_le_iff₀ hcard_pos]
        calc ∑ w ∈ S', (w.1 : ℝ) ≤ ∑ _w ∈ S', ((12 * W : ℕ) : ℝ) := by
              apply Finset.sum_le_sum; intro w hw
              have := (mem_rectGrid_iff.mp (hSD hw)).2.1; exact_mod_cast this
          _ = (S'.card : ℝ) * (12 * W : ℝ) := by simp [Nat.cast_mul]
          _ = (12 * W : ℝ) * (S'.card : ℝ) := by ring
    have hpy_bounds : 0 ≤ py ∧ py ≤ (12 * H : ℝ) := by
      dsimp only [py]
      constructor
      · apply div_nonneg _ hcard_pos.le
        apply Finset.sum_nonneg; intro w hw
        have := (mem_rectGrid_iff.mp (hSD hw)).2.2.1; exact_mod_cast this
      · rw [div_le_iff₀ hcard_pos]
        calc ∑ w ∈ S', (w.2 : ℝ) ≤ ∑ _w ∈ S', ((12 * H : ℕ) : ℝ) := by
              apply Finset.sum_le_sum; intro w hw
              have := (mem_rectGrid_iff.mp (hSD hw)).2.2.2; exact_mod_cast this
          _ = (S'.card : ℝ) * (12 * H : ℝ) := by simp [Nat.cast_mul]
          _ = (12 * H : ℝ) * (S'.card : ℝ) := by ring
    let gxNat : Nat := min (W - 1) (Nat.floor (px / 12))
    let gyNat : Nat := min (H - 1) (Nat.floor (py / 12))
    have hgx_lt : gxNat < W := by have := G.hW; dsimp [gxNat]; omega
    have hgy_lt : gyNat < H := by have := G.hH; dsimp [gyNat]; omega
    let gx : Fin W := ⟨gxNat, hgx_lt⟩
    let gy : Fin H := ⟨gyNat, hgy_lt⟩
    let lx : ℝ := px - 12 * (gx.val : ℝ)
    let ly : ℝ := py - 12 * (gy.val : ℝ)
    have hlx : 0 ≤ lx ∧ lx ≤ 12 := by
      dsimp only [lx, gx, gxNat]
      have hfl_le : (Nat.floor (px / 12) : ℝ) ≤ px / 12 := Nat.floor_le (by linarith)
      have hlt_fl : px / 12 < (Nat.floor (px / 12) : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor
      · have hmin_le : ((min (W - 1) (Nat.floor (px / 12)) : Nat) : ℝ) ≤ (Nat.floor (px / 12) : ℝ) := by
          exact_mod_cast Nat.min_le_right _ _
        linarith
      · by_cases hm : Nat.floor (px / 12) ≤ W - 1
        · rw [min_eq_right hm]; linarith
        · have hge : W - 1 ≤ Nat.floor (px / 12) := by omega
          rw [min_eq_left hge]
          have hW1 : ((W - 1 : Nat) : ℝ) + 1 = (W : ℝ) := by
            have := G.hW; exact_mod_cast Nat.sub_add_cancel this
          linarith
    have hly : 0 ≤ ly ∧ ly ≤ 12 := by
      dsimp only [ly, gy, gyNat]
      have hfl_le : (Nat.floor (py / 12) : ℝ) ≤ py / 12 := Nat.floor_le (by linarith)
      have hlt_fl : py / 12 < (Nat.floor (py / 12) : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor
      · have hmin_le : ((min (H - 1) (Nat.floor (py / 12)) : Nat) : ℝ) ≤ (Nat.floor (py / 12) : ℝ) := by
          exact_mod_cast Nat.min_le_right _ _
        linarith
      · by_cases hm : Nat.floor (py / 12) ≤ H - 1
        · rw [min_eq_right hm]; linarith
        · have hge : H - 1 ≤ Nat.floor (py / 12) := by omega
          rw [min_eq_left hge]
          have hH1 : ((H - 1 : Nat) : ℝ) + 1 = (H : ℝ) := by
            have := G.hH; exact_mod_cast Nat.sub_add_cancel this
          linarith
    set cs := G.cell gx gy
    let qR : ℝ × ℝ := symApplyReal cs.2 (lx, ly)
    have hqR := symApplyReal_bounds cs.2 (p := (lx, ly)) hlx.1 hlx.2 hly.1 hly.2
    obtain ⟨ti, hti_mem, ho1, ho2, ho3⟩ :=
      triangulation_covers_square (tileKind_tri_ok cs.1) qR hqR.1 hqR.2.1 hqR.2.2.1 hqR.2.2.2
    have hti_ok : checkOneTri (tileDelta cs.1) (tileFaces cs.1) ti = true := by
      have hall4 : allList ((tileTrisQ cs.1).1 ++ (tileTrisQ cs.1).2.1 ++ (tileTrisQ cs.1).2.2.1 ++ (tileTrisQ cs.1).2.2.2)
          (checkOneTri (tileDelta cs.1) (tileFaces cs.1)) = true := by
        have h := tileKind_tri_ok cs.1
        simp only [checkTriCover4, Bool.and_eq_true] at h
        simp only [allList_append, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2]; rfl
      exact (allList_iff.mp hall4) ti hti_mem
    simp only [checkOneTri, Bool.and_eq_true, decide_eq_true_eq, inSq12] at hti_ok
    rcases hti_ok with ⟨⟨⟨⟨hdet, ha_sq⟩, hb_sq⟩, hc_sq⟩, hf_match⟩
    cases hget : (tileFaces cs.1)[ti.2]? with
    | none => simp [hget] at hf_match
    | some f =>
      simp only [hget, Bool.and_eq_true] at hf_match
      have hf_mem : f ∈ tileFaces cs.1 := List.mem_of_getElem? hget
      let d : ℝ := (triDet (ti.1.1, ti.1.2.1, ti.1.2.2) : ℝ)
      let wa : ℝ := orient ti.1.2.1 ti.1.2.2 qR / d
      let wb : ℝ := orient ti.1.2.2 ti.1.1 qR / d
      let wc : ℝ := orient ti.1.1 ti.1.2.1 qR / d
      have ⟨hwa0, hwb0, hwc0, hwsum, hwx, hwy⟩ :=
        tri_barycentric hdet ho1 ho2 ho3
      let toGlob : IPt → GridPt := fun v =>
        let uv := symApply (symInv cs.2) v.1.toNat v.2.toNat
        (((12 * gx.val + uv.1 : Nat) : Int), ((12 * gy.val + uv.2 : Nat) : Int))
      let A := toGlob ti.1.1
      let B := toGlob ti.1.2.1
      let C := toGlob ti.1.2.2
      have hmem_pt : ∀ v : IPt,
          (0 ≤ v.1 ∧ v.1 ≤ 12) → (0 ≤ v.2 ∧ v.2 ≤ 12) →
          isTight (tileDelta cs.1) f v.1.toNat v.2.toNat = true →
          toGlob v ∈ (G.liftFace gx gy f).pts := by
        intro v hv1 hv2 ht_v
        have huv := symApply_bounds (symInv cs.2) (u := v.1.toNat) (v := v.2.toNat) (by omega) (by omega)
        have hinv := symApply_inv (symInv cs.2) (u := v.1.toNat) (v := v.2.toNat) (by omega) (by omega)
        rw [symInv_inv] at hinv
        simp only [TileGrid.liftFace, toGlob, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]
        refine ⟨symApply (symInv cs.2) v.1.toNat v.2.toNat, ⟨⟨by omega, by omega⟩, ?_⟩, rfl⟩
        rw [hinv]; exact ht_v
      have hA_mem : A ∈ (G.liftFace gx gy f).pts := hmem_pt ti.1.1 ⟨ha_sq.1.1.1, ha_sq.1.1.2⟩ ⟨ha_sq.1.2, ha_sq.2⟩ hf_match.1.1
      have hB_mem : B ∈ (G.liftFace gx gy f).pts := hmem_pt ti.1.2.1 ⟨hb_sq.1.1.1, hb_sq.1.1.2⟩ ⟨hb_sq.1.2, hb_sq.2⟩ hf_match.1.2
      have hC_mem : C ∈ (G.liftFace gx gy f).pts := hmem_pt ti.1.2.2 ⟨hc_sq.1.1.1, hc_sq.1.1.2⟩ ⟨hc_sq.1.2, hc_sq.2⟩ hf_match.2
      let α : GridPt → ℝ := fun u =>
        (if u = A then wa else 0) + (if u = B then wb else 0) + (if u = C then wc else 0)
      refine ⟨G.liftFace gx gy f, (mem_allGlobalFaces G).mpr ⟨gx, gy, f, hf_mem, rfl⟩, α, ?_, ?_, ?_, ?_⟩
      · intro u _; dsimp only [α]; split_ifs <;> linarith
      · simp only [α, Finset.sum_add_distrib, Finset.sum_ite_eq', hA_mem, hB_mem, hC_mem, ↓reduceIte]
        exact hwsum
      · have hsum_x : ∑ u ∈ (G.liftFace gx gy f).pts, α u * (u.1 : ℝ) =
            wa * (A.1 : ℝ) + wb * (B.1 : ℝ) + wc * (C.1 : ℝ) := by
          have hrew : ∀ u : GridPt, α u * (u.1 : ℝ) =
              (if u = A then wa * (A.1 : ℝ) else 0) +
              (if u = B then wb * (B.1 : ℝ) else 0) +
              (if u = C then wc * (C.1 : ℝ) else 0) := by
            intro u
            have hi : ∀ (P : GridPt) (w : ℝ),
                (if u = P then w else 0) * (u.1 : ℝ) = if u = P then w * (P.1 : ℝ) else 0 := by
              intro P w; split_ifs with h
              · rw [h]
              · ring
            dsimp only [α]; rw [add_mul, add_mul, hi A wa, hi B wb, hi C wc]
          simp_rw [hrew]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hA_mem, hB_mem, hC_mem, ↓reduceIte]
        rw [hsum_x]
        have hcoord : ∀ v : IPt, (0 ≤ v.1 ∧ v.1 ≤ 12) → (0 ≤ v.2 ∧ v.2 ≤ 12) →
            ((toGlob v).1 : ℝ) = 12 * (gx.val : ℝ) + (symApplyReal (symInv cs.2) ((v.1 : ℝ), (v.2 : ℝ))).1 := by
          intro v hv1 hv2
          have hc := (symApply_cast_real (symInv cs.2) hv1 hv2).1
          dsimp only [toGlob]; push_cast; rw [hc]
        rw [hcoord ti.1.1 ⟨ha_sq.1.1.1, ha_sq.1.1.2⟩ ⟨ha_sq.1.2, ha_sq.2⟩,
            hcoord ti.1.2.1 ⟨hb_sq.1.1.1, hb_sq.1.1.2⟩ ⟨hb_sq.1.2, hb_sq.2⟩,
            hcoord ti.1.2.2 ⟨hc_sq.1.1.1, hc_sq.1.1.2⟩ ⟨hc_sq.1.2, hc_sq.2⟩]
        have hw1 : wa + wb + wc = 1 := hwsum
        have hcomb := (symApplyReal_inv_combo cs.2 wa wb wc
          ((ti.1.1.1 : ℝ), (ti.1.1.2 : ℝ)) ((ti.1.2.1.1 : ℝ), (ti.1.2.1.2 : ℝ))
          ((ti.1.2.2.1 : ℝ), (ti.1.2.2.2 : ℝ)) (lx, ly) hw1 hwx hwy).1
        calc wa * (12 * (gx.val : ℝ) + (symApplyReal (symInv cs.2) ((ti.1.1.1 : ℝ), (ti.1.1.2 : ℝ))).1) +
             wb * (12 * (gx.val : ℝ) + (symApplyReal (symInv cs.2) ((ti.1.2.1.1 : ℝ), (ti.1.2.1.2 : ℝ))).1) +
             wc * (12 * (gx.val : ℝ) + (symApplyReal (symInv cs.2) ((ti.1.2.2.1 : ℝ), (ti.1.2.2.2 : ℝ))).1)
            = (wa + wb + wc) * (12 * (gx.val : ℝ)) +
              (wa * (symApplyReal (symInv cs.2) ((ti.1.1.1 : ℝ), (ti.1.1.2 : ℝ))).1 +
               wb * (symApplyReal (symInv cs.2) ((ti.1.2.1.1 : ℝ), (ti.1.2.1.2 : ℝ))).1 +
               wc * (symApplyReal (symInv cs.2) ((ti.1.2.2.1 : ℝ), (ti.1.2.2.2 : ℝ))).1) := by ring
          _ = (∑ w ∈ S', (w.1 : ℝ)) / (S'.card : ℝ) := by
              rw [hw1, one_mul, hcomb]; dsimp only [lx, px]; ring
      · have hsum_y : ∑ u ∈ (G.liftFace gx gy f).pts, α u * (u.2 : ℝ) =
            wa * (A.2 : ℝ) + wb * (B.2 : ℝ) + wc * (C.2 : ℝ) := by
          have hrew : ∀ u : GridPt, α u * (u.2 : ℝ) =
              (if u = A then wa * (A.2 : ℝ) else 0) +
              (if u = B then wb * (B.2 : ℝ) else 0) +
              (if u = C then wc * (C.2 : ℝ) else 0) := by
            intro u
            have hi : ∀ (P : GridPt) (w : ℝ),
                (if u = P then w else 0) * (u.2 : ℝ) = if u = P then w * (P.2 : ℝ) else 0 := by
              intro P w; split_ifs with h
              · rw [h]
              · ring
            dsimp only [α]; rw [add_mul, add_mul, hi A wa, hi B wb, hi C wc]
          simp_rw [hrew]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hA_mem, hB_mem, hC_mem, ↓reduceIte]
        rw [hsum_y]
        have hcoord : ∀ v : IPt, (0 ≤ v.1 ∧ v.1 ≤ 12) → (0 ≤ v.2 ∧ v.2 ≤ 12) →
            ((toGlob v).2 : ℝ) = 12 * (gy.val : ℝ) + (symApplyReal (symInv cs.2) ((v.1 : ℝ), (v.2 : ℝ))).2 := by
          intro v hv1 hv2
          have hc := (symApply_cast_real (symInv cs.2) hv1 hv2).2
          dsimp only [toGlob]; push_cast; rw [hc]
        rw [hcoord ti.1.1 ⟨ha_sq.1.1.1, ha_sq.1.1.2⟩ ⟨ha_sq.1.2, ha_sq.2⟩,
            hcoord ti.1.2.1 ⟨hb_sq.1.1.1, hb_sq.1.1.2⟩ ⟨hb_sq.1.2, hb_sq.2⟩,
            hcoord ti.1.2.2 ⟨hc_sq.1.1.1, hc_sq.1.1.2⟩ ⟨hc_sq.1.2, hc_sq.2⟩]
        have hw1 : wa + wb + wc = 1 := hwsum
        have hcomb := (symApplyReal_inv_combo cs.2 wa wb wc
          ((ti.1.1.1 : ℝ), (ti.1.1.2 : ℝ)) ((ti.1.2.1.1 : ℝ), (ti.1.2.1.2 : ℝ))
          ((ti.1.2.2.1 : ℝ), (ti.1.2.2.2 : ℝ)) (lx, ly) hw1 hwx hwy).2
        calc wa * (12 * (gy.val : ℝ) + (symApplyReal (symInv cs.2) ((ti.1.1.1 : ℝ), (ti.1.1.2 : ℝ))).2) +
             wb * (12 * (gy.val : ℝ) + (symApplyReal (symInv cs.2) ((ti.1.2.1.1 : ℝ), (ti.1.2.1.2 : ℝ))).2) +
             wc * (12 * (gy.val : ℝ) + (symApplyReal (symInv cs.2) ((ti.1.2.2.1 : ℝ), (ti.1.2.2.2 : ℝ))).2)
            = (wa + wb + wc) * (12 * (gy.val : ℝ)) +
              (wa * (symApplyReal (symInv cs.2) ((ti.1.1.1 : ℝ), (ti.1.1.2 : ℝ))).2 +
               wb * (symApplyReal (symInv cs.2) ((ti.1.2.1.1 : ℝ), (ti.1.2.1.2 : ℝ))).2 +
               wc * (symApplyReal (symInv cs.2) ((ti.1.2.2.1 : ℝ), (ti.1.2.2.2 : ℝ))).2) := by ring
          _ = (∑ w ∈ S', (w.2 : ℝ)) / (S'.card : ℝ) := by
              rw [hw1, one_mul, hcomb]; dsimp only [ly, py]; ring

/-- Every grid point of `rectGrid (12*W) (12*H)` belongs to at least one face of `assembledRegularSubdiv`. -/
lemma TileGrid.assembled_covers_grid {W H : ℕ} (G : TileGrid W H) (hm : G.Matching)
    (w : GridPt) (hw : w ∈ rectGrid (12 * W) (12 * H)) :
    ∃ F ∈ (G.assembledRegularSubdiv hm).faces, w ∈ F.pts := by
  have ⟨hx0, hx1, hy0, hy1⟩ := mem_rectGrid_iff.mp hw
  let gxNat : Nat := min (W - 1) (w.1.toNat / 12)
  let gyNat : Nat := min (H - 1) (w.2.toNat / 12)
  have hgx_lt : gxNat < W := by have := G.hW; dsimp [gxNat]; omega
  have hgy_lt : gyNat < H := by have := G.hH; dsimp [gyNat]; omega
  let gx : Fin W := ⟨gxNat, hgx_lt⟩
  let gy : Fin H := ⟨gyNat, hgy_lt⟩
  set u : Nat := w.1.toNat - 12 * gxNat
  set v : Nat := w.2.toNat - 12 * gyNat
  have hu12 : u ≤ 12 := by dsimp [u, gxNat]; omega
  have hv12 : v ≤ 12 := by dsimp [v, gyNat]; omega
  set cs := G.cell gx gy
  have hq := symApply_bounds cs.2 hu12 hv12
  have hgrid := tileKind_grid_ok cs.1
  simp only [checkTileGrid, Bool.and_eq_true] at hgrid
  obtain ⟨f, hf, htight⟩ := anyList_iff.mp
    (allNat_iff.mp (allNat_iff.mp hgrid.2 (symApply cs.2 u v).1 (by omega)) (symApply cs.2 u v).2 (by omega))
  refine ⟨G.liftFace gx gy f, (mem_allGlobalFaces G).mpr ⟨gx, gy, f, hf, rfl⟩, ?_⟩
  simp only [TileGrid.liftFace, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  refine ⟨(u, v), ⟨⟨by omega, by omega⟩, htight⟩, ?_⟩
  apply Prod.ext <;> dsimp [u, v, gx, gy, gxNat, gyNat] <;> omega

/-- **END-TO-END CROWN BRIDGE THEOREM (ALL 7 CONCRETE TILES × ALL FIXED DIMENSIONS `d = 3 + k ≥ 3`)**:
    For ANY boundary-matching `W × H` grid `G` built from our 7 concrete certified tiles in
    `Tiles`, and ANY fixed dimension `d = 3 + k ≥ 3`:
      1. EVERY real polyhedral relaxation `H'` (even irrational!) of the `(3 + k)`-dimensional
         prism `IterPrism (XPhi (12*W) (12*H) G.globalPhi N) S k` induces a face cover `C`
         of `rectInterior (12*W) (12*H)` with **`5 + 2*k + C.card ≤ H'.length`**.
      2. EVERY face cover `C` covering `rectGrid (12*W) (12*H)` yields an explicit **rational**
         relaxation `H'` of the same `(3 + k)`-dimensional prism with **`H'.length = 5 + 2*k + C.card`**. -/
theorem assembled_tiles_rc_exact_all_dims {W H : ℕ} (G : TileGrid W H) (hm : G.Matching)
    {φmin φmax N : Int}
    (hφmin : ∀ w ∈ rectGrid (12 * W) (12 * H), φmin ≤ G.globalPhi w)
    (hφmax : ∀ w ∈ rectGrid (12 * W) (12 * H), G.globalPhi w ≤ φmax)
    (hN : 2 * φmax - φmin + 4 ≤ N) (k : ℕ) :
    let P := G.assembledRegularSubdiv hm
    let S := max (max (12 * W) (12 * H)) (N - φmin + 1).toNat
    let Xd := IterPrism (XPhi (12 * W) (12 * H) G.globalPhi N) S k
    (∀ H' : List (Halfspace (3 + k)), IsRelaxation Xd H' →
      ∃ C : Finset SubdivFace, IsFaceCover P C ∧ 5 + 2 * k + C.card ≤ H'.length) ∧
    (∀ C : Finset SubdivFace, C ⊆ P.faces →
      (∀ w ∈ rectGrid (12 * W) (12 * H), ∃ F ∈ C, w ∈ F.pts) →
      ∃ H' : List (RatHalfspace (3 + k)), IsRatRelaxation Xd H' ∧ H'.length = 5 + 2 * k + C.card) := by
  intro P S Xd
  have hL1 : 2 ≤ 12 * W := by have := G.hW; omega
  have hL2 : 2 ≤ 12 * H := by have := G.hH; omega
  refine ⟨?_, ?_⟩
  · intro H' hrel'
    exact rc_lower_bound_all_dims hL1 hL2 hφmin hφmax hN P (by norm_num)
      (G.assembled_covers_grid hm) k hrel'
  · intro C hCsub hC_all
    exact rcQ_upper_bound_all_dims P (by norm_num) hCsub hC_all S k

/-! ### Axiom Verification -/
#print axioms triangulation_covers_square
#print axioms tile_BLANK_tri_ok
#print axioms tile_STRAIGHT_tri_ok
#print axioms tile_TURN_tri_ok
#print axioms tile_CLAUSE_3_tri_ok
#print axioms tile_CLAUSE_2_OPP_tri_ok
#print axioms tile_VARIABLE_A_tri_ok
#print axioms tile_VARIABLE_B_tri_ok
#print axioms assembled_tiles_rc_exact_all_dims

end AHSQ19.Bridge
