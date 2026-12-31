/-
  Prop9.lean
  Averkov-Hojny-Schymura (Math. Program. 2023) Proposition 9 (100% Unconditional in Lean 4.35!):
  1. Integer affine maps, unimodular invariance (`UnimodMap3`), and sublattice separation monotonicity
  2. Kernel-certified finite 4-facet certificates for all 4 sets of AHS Lemma 8 (`Delta_3, S_2, S_3, S_4`)
  3. Cramer's rule max-volume simplex containment in `T_3` + witness-certified enumeration of all 43 subsets
  4. Unconditional AHS Proposition 9: `FullDim3 X → ∃ Y, (∀ y ∈ Y, y ∉ X) ∧ ∀ k < 4, ∀ P, ¬ Separates3 X Y P`
-/
module

public import Defs

@[expose] public section


namespace AHSC10

/-! ### Section 1: Affine Integer Maps, Unimodular Invariance, and Sublattice Monotonicity -/

def sub3Z (a b : Z3) : Z3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

structure AffMap3 where
  t : Z3
  c1 : Z3
  c2 : Z3
  c3 : Z3

def AffMap3.apply (φ : AffMap3) (z : Z3) : Z3 :=
  (φ.t.1 + z.1 * φ.c1.1 + z.2.1 * φ.c2.1 + z.2.2 * φ.c3.1,
   φ.t.2.1 + z.1 * φ.c1.2.1 + z.2.1 * φ.c2.2.1 + z.2.2 * φ.c3.2.1,
   φ.t.2.2 + z.1 * φ.c1.2.2 + z.2.1 * φ.c2.2.2 + z.2.2 * φ.c3.2.2)

def Halfspace3.pullback (φ : AffMap3) (h : Halfspace3) : Halfspace3 :=
  ⟨(dot3 h.a (ofZ3 φ.c1), dot3 h.a (ofZ3 φ.c2), dot3 h.a (ofZ3 φ.c3)),
   h.b - dot3 h.a (ofZ3 φ.t)⟩

lemma Halfspace3.pullback_sat (φ : AffMap3) (h : Halfspace3) (z : Z3) :
    (h.pullback φ).sat (ofZ3 z) ↔ h.sat (ofZ3 (φ.apply z)) := by
  simp only [Halfspace3.pullback, Halfspace3.sat, dot3, ofZ3, AffMap3.apply]
  push_cast
  constructor <;> intro hs <;> linarith

lemma inPoly3_pullback {k : ℕ} (φ : AffMap3) (P : Fin k → Halfspace3) (z : Z3) :
    InPoly3 (fun i => (P i).pullback φ) (ofZ3 z) ↔ InPoly3 P (ofZ3 (φ.apply z)) := by
  simp only [InPoly3, Halfspace3.pullback_sat]

lemma separates3_sublattice {X X' Y' : Finset Z3} {k : ℕ} {P : Fin k → Halfspace3}
    (φ : AffMap3)
    (hX' : ∀ z ∈ X', φ.apply z ∈ X)
    (hY' : ∀ y ∈ Y', y ∉ X' → φ.apply y ∉ X)
    (hsep : Separates3 X (Y'.image φ.apply) P) :
    Separates3 X' Y' (fun i => (P i).pullback φ) := by
  constructor
  · intro x hx
    rw [inPoly3_pullback]
    exact hsep.1 (φ.apply x) (hX' x hx)
  · intro y hy hyX' hP
    rw [inPoly3_pullback] at hP
    exact hsep.2 (φ.apply y) (Finset.mem_image_of_mem φ.apply hy) (hY' y hy hyX') hP

structure UnimodMap3 extends AffMap3 where
  hdet : det3Z c1 c2 c3 = 1 ∨ det3Z c1 c2 c3 = -1

def UnimodMap3.inv (U : UnimodMap3) : UnimodMap3 :=
  let d := det3Z U.c1 U.c2 U.c3
  let r1 : Z3 := (d * (U.c2.2.1 * U.c3.2.2 - U.c2.2.2 * U.c3.2.1),
                  d * (U.c2.2.2 * U.c3.1 - U.c2.1 * U.c3.2.2),
                  d * (U.c2.1 * U.c3.2.1 - U.c2.2.1 * U.c3.1))
  let r2 : Z3 := (d * (U.c3.2.1 * U.c1.2.2 - U.c3.2.2 * U.c1.2.1),
                  d * (U.c3.2.2 * U.c1.1 - U.c3.1 * U.c1.2.2),
                  d * (U.c3.1 * U.c1.2.1 - U.c3.2.1 * U.c1.1))
  let r3 : Z3 := (d * (U.c1.2.1 * U.c2.2.2 - U.c1.2.2 * U.c2.2.1),
                  d * (U.c1.2.2 * U.c2.1 - U.c1.1 * U.c2.2.2),
                  d * (U.c1.1 * U.c2.2.1 - U.c1.2.1 * U.c2.1))
  let ic1 : Z3 := (r1.1, r2.1, r3.1)
  let ic2 : Z3 := (r1.2.1, r2.2.1, r3.2.1)
  let ic3 : Z3 := (r1.2.2, r2.2.2, r3.2.2)
  let it : Z3 := (-(U.t.1 * ic1.1 + U.t.2.1 * ic2.1 + U.t.2.2 * ic3.1),
                  -(U.t.1 * ic1.2.1 + U.t.2.1 * ic2.2.1 + U.t.2.2 * ic3.2.1),
                  -(U.t.1 * ic1.2.2 + U.t.2.1 * ic2.2.2 + U.t.2.2 * ic3.2.2))
  { t := it, c1 := ic1, c2 := ic2, c3 := ic3,
    hdet := by
      rcases U.hdet with h | h
      · left
        have hcalc : det3Z ic1 ic2 ic3 = (det3Z U.c1 U.c2 U.c3) ^ 5 := by
          dsimp [det3Z, ic1, ic2, ic3, r1, r2, r3, d]; ring
        rw [hcalc, h]; norm_num
      · right
        have hcalc : det3Z ic1 ic2 ic3 = (det3Z U.c1 U.c2 U.c3) ^ 5 := by
          dsimp [det3Z, ic1, ic2, ic3, r1, r2, r3, d]; ring
        rw [hcalc, h]; norm_num }

lemma UnimodMap3.inv_apply (U : UnimodMap3) (z : Z3) :
    U.inv.apply (U.apply z) = z := by
  have hd2 : det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3 = 1 := by
    rcases U.hdet with h | h <;> rw [h] <;> norm_num
  have h1 : (U.inv.apply (U.apply z)).1 =
      (det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * z.1 := by
    dsimp [UnimodMap3.inv, AffMap3.apply, det3Z]; ring
  have h2 : (U.inv.apply (U.apply z)).2.1 =
      (det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * z.2.1 := by
    dsimp [UnimodMap3.inv, AffMap3.apply, det3Z]; ring
  have h3 : (U.inv.apply (U.apply z)).2.2 =
      (det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * z.2.2 := by
    dsimp [UnimodMap3.inv, AffMap3.apply, det3Z]; ring
  rw [hd2, one_mul] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

lemma UnimodMap3.apply_inv (U : UnimodMap3) (z : Z3) :
    U.apply (U.inv.apply z) = z := by
  have hd2 : det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3 = 1 := by
    rcases U.hdet with h | h <;> rw [h] <;> norm_num
  have h1 : (U.apply (U.inv.apply z)).1 =
      (det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * z.1 +
      (1 - det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * U.t.1 := by
    dsimp [UnimodMap3.inv, AffMap3.apply, det3Z]; ring
  have h2 : (U.apply (U.inv.apply z)).2.1 =
      (det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * z.2.1 +
      (1 - det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * U.t.2.1 := by
    dsimp [UnimodMap3.inv, AffMap3.apply, det3Z]; ring
  have h3 : (U.apply (U.inv.apply z)).2.2 =
      (det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * z.2.2 +
      (1 - det3Z U.c1 U.c2 U.c3 * det3Z U.c1 U.c2 U.c3) * U.t.2.2 := by
    dsimp [UnimodMap3.inv, AffMap3.apply, det3Z]; ring
  rw [hd2] at h1 h2 h3
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

lemma UnimodMap3.apply_inj (U : UnimodMap3) {x y : Z3} (h : U.apply x = U.apply y) : x = y := by
  have := congrArg U.inv.apply h
  simpa [U.inv_apply] using this

lemma isRelaxation3_unimodular (U : UnimodMap3) (X : Finset Z3) {k : ℕ} (P : Fin k → Halfspace3)
    (hP : IsRelaxation3 X P) :
    IsRelaxation3 (X.image U.apply) (fun i => (P i).pullback U.inv.toAffMap3) := by
  intro z
  rw [inPoly3_pullback, hP]
  constructor
  · intro hz
    have : U.apply (U.inv.apply z) ∈ X.image U.apply := Finset.mem_image_of_mem U.apply hz
    simpa [U.apply_inv] using this
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    simpa [U.inv_apply] using hx

lemma rc3_unimodular (U : UnimodMap3) (X : Finset Z3) :
    rc3 (X.image U.apply) = rc3 X := by
  unfold rc3
  congr 1; ext k; constructor
  · rintro ⟨P, hP⟩
    refine ⟨fun i => (P i).pullback U.toAffMap3, fun z => ?_⟩
    rw [inPoly3_pullback, hP]
    constructor
    · intro hz; rcases Finset.mem_image.mp hz with ⟨x, hx, hux⟩
      exact (U.apply_inj hux) ▸ hx
    · intro hz; exact Finset.mem_image_of_mem U.apply hz
  · rintro ⟨P, hP⟩
    exact ⟨fun i => (P i).pullback U.inv.toAffMap3, isRelaxation3_unimodular U X P hP⟩

lemma rcOn3_unimodular (U : UnimodMap3) (X Y : Finset Z3) :
    rcOn3 (X.image U.apply) (Y.image U.apply) = rcOn3 X Y := by
  unfold rcOn3
  congr 1; ext k; constructor
  · rintro ⟨P, hP⟩
    refine ⟨fun i => (P i).pullback U.toAffMap3, ?_⟩
    exact separates3_sublattice U.toAffMap3 (fun x hx => Finset.mem_image_of_mem U.apply hx)
      (fun y _ hyX hmem => by
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hux⟩
        exact hyX ((U.apply_inj hux) ▸ hx)) hP
  · rintro ⟨P, hP⟩
    refine ⟨fun i => (P i).pullback U.inv.toAffMap3, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      rw [inPoly3_pullback, U.inv_apply]
      exact hP.1 z hz
    · intro y hy hyX hIn
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      rw [inPoly3_pullback, U.inv_apply] at hIn
      exact hP.2 z hz (fun hzX => hyX (Finset.mem_image_of_mem U.apply hzX)) hIn

lemma conj10_of_unimodular (U : UnimodMap3) (X : Finset Z3)
    (h : ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = rc3 X) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X.image U.apply) ∧ rcOn3 (X.image U.apply) Y = rc3 (X.image U.apply) := by
  rcases h with ⟨Y, hYdisj, hrc⟩
  refine ⟨Y.image U.apply, ?_, ?_⟩
  · intro y hy hmem
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hux⟩
    exact hYdisj z hz ((U.apply_inj hux) ▸ hx)
  · rw [rcOn3_unimodular, rc3_unimodular, hrc]

/-! ### Section 2: Kernel-Certified 4-Facet Certificates for AHS Lemma 8 Sets `S2, S3, S4` -/

def s2List : List Z3 := [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 1)]
def s2YList : List Z3 := [(-2, 0, 1), (-2, 0, 2), (-2, 1, 1), (-1, 0, 0), (-1, 0, 2), (-1, 1, 0), (-1, 1, 1), (0, -1, 1), (0, 1, -1), (0, 1, 1), (1, 0, -1), (1, 0, 1), (1, 1, -1), (1, 1, 0), (2, 0, -1), (2, 0, 0), (2, 1, -1)]
def s2Witnesses : List (Nat × Nat × Nat × Nat × List Nat) := [
  (0, 11, 3, 2, [0, 0, 0, 3, 0]),
  (0, 13, 3, 2, [0, 0, 2, 1, 0]),
  (0, 14, 2, 1, [2, 0, 0, 0, 0]),
  (0, 15, 2, 1, [1, 0, 0, 1, 0]),
  (0, 16, 2, 1, [1, 0, 1, 0, 0]),
  (1, 10, 3, 1, [0, 0, 0, 0, 3]),
  (1, 12, 3, 2, [1, 0, 2, 0, 0]),
  (1, 14, 2, 1, [1, 0, 0, 1, 0]),
  (1, 15, 2, 1, [0, 0, 0, 2, 0]),
  (1, 16, 2, 1, [0, 0, 1, 1, 0]),
  (2, 7, 2, 1, [0, 0, 0, 0, 2]),
  (2, 14, 2, 1, [1, 0, 1, 0, 0]),
  (2, 15, 2, 1, [0, 0, 1, 1, 0]),
  (2, 16, 2, 1, [0, 0, 2, 0, 0]),
  (3, 4, 2, 1, [0, 0, 0, 0, 2]),
  (3, 9, 2, 1, [0, 0, 1, 0, 1]),
  (3, 11, 3, 2, [0, 1, 0, 2, 0]),
  (3, 13, 3, 2, [0, 1, 2, 0, 0]),
  (3, 15, 3, 1, [3, 0, 0, 0, 0]),
  (4, 8, 2, 1, [0, 0, 1, 0, 1]),
  (4, 10, 3, 1, [0, 0, 0, 2, 1]),
  (4, 12, 3, 2, [0, 1, 2, 0, 0]),
  (4, 14, 3, 1, [0, 0, 0, 3, 0]),
  (5, 7, 2, 1, [1, 0, 0, 0, 1]),
  (5, 11, 3, 1, [0, 0, 2, 0, 1]),
  (5, 13, 2, 1, [0, 0, 2, 0, 0]),
  (5, 15, 2, 1, [0, 1, 1, 0, 0]),
  (6, 7, 2, 1, [0, 0, 0, 1, 1]),
  (6, 10, 2, 1, [1, 0, 1, 0, 0]),
  (6, 12, 2, 1, [0, 0, 2, 0, 0]),
  (6, 14, 2, 1, [0, 1, 1, 0, 0]),
  (7, 8, 2, 1, [2, 0, 0, 0, 0]),
  (7, 9, 2, 1, [0, 0, 0, 2, 0]),
  (7, 12, 2, 1, [1, 1, 0, 0, 0]),
  (7, 13, 2, 1, [0, 1, 0, 1, 0]),
  (7, 16, 2, 1, [0, 2, 0, 0, 0]),
  (8, 9, 2, 1, [0, 0, 2, 0, 0]),
  (8, 11, 2, 1, [0, 1, 1, 0, 0]),
  (9, 10, 2, 1, [0, 1, 1, 0, 0]),
  (10, 11, 2, 1, [0, 2, 0, 0, 0])
]
def s2Edges : List (Nat × Nat) := s2Witnesses.map fun e => (e.1, e.2.1)
def s2Tree : RefuteTree := (.force 16 2 2 7 (.split 0 (.force 13 2 0 7 (.force 5 0 7 13 (.split 15 (.edge 15 0 5) (.force 1 0 15 16 (.force 3 0 15 13 (.force 9 2 3 7 (.force 8 0 7 9 (.force 10 1 1 9 (.force 4 2 8 10 (.leaf 12 1 7 4))))))) (.split 1 (.force 12 2 1 7 (.force 6 0 7 12 (.split 14 (.edge 14 0 6) (.force 4 0 14 12 (.force 3 1 4 15 (.force 8 2 4 7 (.leaf 11 5 3 8)))) (.split 3 (.force 4 1 3 14 (.force 9 2 3 7 (.leaf 10 6 4 9))) (.force 4 0 3 14 (.force 8 2 4 7 (.leaf 11 5 3 8))) (.edge 3 2 15))))) (.force 14 2 2 1 (.force 6 0 7 14 (.force 10 2 6 1 (.force 9 0 7 10 (.force 3 1 9 15 (.leaf 11 5 3 10)))))) (.edge 1 2 16))))) (.force 14 2 2 0 (.force 6 0 7 14 (.force 12 2 6 7 (.force 15 2 2 0 (.force 5 0 7 15 (.force 11 2 5 0 (.force 8 0 7 11 (.force 4 1 8 14 (.leaf 10 6 4 11))))))))) (.edge 0 2 16)))

lemma s2_cert_check :
    s2List.Nodup ∧
    (s2YList.all fun y => decide (y ∉ s2List)) = true ∧
    (s2Witnesses.all fun e => e.1 < s2YList.length && e.2.1 < s2YList.length &&
      checkEdgeWitness s2List s2YList e) = true ∧
    hasEdge s2Edges 2 7 = true ∧
    checkRefute s2YList.length s2Edges [(2, 0), (7, 1)] s2Tree = true := by
  decide

theorem s2_no_3facet_sep (P : Fin 3 → Halfspace3) :
    ¬ Separates3 s2List.toFinset s2YList.toFinset P := by
  intro hsep
  have hchk := s2_cert_check
  have hV_in : ∀ i : Fin s2YList.length,
      s2YList.get i ∈ s2YList.toFinset ∧ s2YList.get i ∉ s2List.toFinset := by
    intro i
    have hmem : s2YList.get i ∈ s2YList := List.get_mem _ _
    refine ⟨List.mem_toFinset.mpr hmem, ?_⟩
    have hall := List.all_eq_true.mp hchk.2.1 (s2YList.get i) hmem
    simp only [decide_eq_true_eq] at hall
    simpa [List.mem_toFinset] using hall
  have hE_lt : ∀ e ∈ s2Edges, e.1 < s2YList.length ∧ e.2 < s2YList.length := by
    intro e he
    rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
    have hok := List.all_eq_true.mp hchk.2.2.1 w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1, hok.1.2⟩
  have hE_hiding : ∀ e ∈ s2Edges, ∀ (hi : e.1 < s2YList.length) (hj : e.2 < s2YList.length),
      HidingEdge3 s2List.toFinset (s2YList.get ⟨e.1, hi⟩) (s2YList.get ⟨e.2, hj⟩) := by
    intro e he hi hj
    rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
    have hok := List.all_eq_true.mp hchk.2.2.1 w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact checkEdgeWitness_sound hchk.1 hok.2 hi hj
  exact not_three_colorable_of_refute 2 7 s2Tree hE_lt hchk.2.2.2.1 hchk.2.2.2.2
    (separates_induces_coloring (fun i => s2YList.get i) s2Edges hsep hV_in hE_hiding)


def s3List : List Z3 := [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 1), (-1, 1, 0)]
def s3YList : List Z3 := [(-2, 0, 1), (-2, 1, 0), (-2, 1, 1), (-1, 0, 0), (0, -1, 1), (0, 1, -1), (0, 1, 1), (1, 0, 1), (1, 1, 0), (2, -1, 1), (2, 0, 0), (2, 1, -1)]
def s3Witnesses : List (Nat × Nat × Nat × Nat × List Nat) := [
  (0, 7, 3, 2, [0, 0, 0, 3, 0, 0]),
  (0, 8, 2, 1, [0, 0, 0, 1, 0, 1]),
  (0, 10, 2, 1, [1, 0, 0, 1, 0, 0]),
  (0, 11, 5, 2, [2, 0, 0, 1, 0, 2]),
  (1, 7, 2, 1, [0, 0, 1, 0, 1, 0]),
  (1, 8, 3, 2, [0, 0, 3, 0, 0, 0]),
  (1, 9, 2, 1, [0, 1, 0, 0, 1, 0]),
  (1, 10, 2, 1, [1, 0, 1, 0, 0, 0]),
  (2, 4, 2, 1, [0, 0, 0, 0, 2, 0]),
  (2, 5, 2, 1, [0, 0, 0, 0, 0, 2]),
  (2, 9, 2, 1, [0, 0, 0, 2, 0, 0]),
  (2, 10, 2, 1, [0, 0, 1, 1, 0, 0]),
  (2, 11, 2, 1, [0, 0, 2, 0, 0, 0]),
  (3, 6, 5, 2, [0, 1, 0, 0, 2, 2]),
  (3, 7, 3, 2, [0, 1, 0, 2, 0, 0]),
  (3, 8, 3, 2, [0, 1, 2, 0, 0, 0]),
  (3, 10, 3, 1, [3, 0, 0, 0, 0, 0]),
  (4, 5, 2, 1, [2, 0, 0, 0, 0, 0]),
  (4, 6, 2, 1, [0, 0, 0, 2, 0, 0]),
  (4, 8, 2, 1, [0, 1, 0, 1, 0, 0]),
  (4, 11, 2, 1, [0, 2, 0, 0, 0, 0]),
  (5, 6, 2, 1, [0, 0, 2, 0, 0, 0]),
  (5, 7, 2, 1, [0, 1, 1, 0, 0, 0]),
  (5, 9, 2, 1, [0, 2, 0, 0, 0, 0])
]
def s3Edges : List (Nat × Nat) := s3Witnesses.map fun e => (e.1, e.2.1)
def s3Tree : RefuteTree := (.force 5 2 2 4 (.force 6 0 4 5 (.force 9 1 2 5 (.force 11 2 2 4 (.split 0 (.force 7 1 0 5 (.force 3 2 6 7 (.leaf 8 0 4 3))) (.force 7 0 0 5 (.force 1 2 7 9 (.leaf 10 2 0 1))) (.edge 0 2 11))))))

lemma s3_cert_check :
    s3List.Nodup ∧
    (s3YList.all fun y => decide (y ∉ s3List)) = true ∧
    (s3Witnesses.all fun e => e.1 < s3YList.length && e.2.1 < s3YList.length &&
      checkEdgeWitness s3List s3YList e) = true ∧
    hasEdge s3Edges 2 4 = true ∧
    checkRefute s3YList.length s3Edges [(2, 0), (4, 1)] s3Tree = true := by
  decide

theorem s3_no_3facet_sep (P : Fin 3 → Halfspace3) :
    ¬ Separates3 s3List.toFinset s3YList.toFinset P := by
  intro hsep
  have hchk := s3_cert_check
  have hV_in : ∀ i : Fin s3YList.length,
      s3YList.get i ∈ s3YList.toFinset ∧ s3YList.get i ∉ s3List.toFinset := by
    intro i
    have hmem : s3YList.get i ∈ s3YList := List.get_mem _ _
    refine ⟨List.mem_toFinset.mpr hmem, ?_⟩
    have hall := List.all_eq_true.mp hchk.2.1 (s3YList.get i) hmem
    simp only [decide_eq_true_eq] at hall
    simpa [List.mem_toFinset] using hall
  have hE_lt : ∀ e ∈ s3Edges, e.1 < s3YList.length ∧ e.2 < s3YList.length := by
    intro e he
    rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
    have hok := List.all_eq_true.mp hchk.2.2.1 w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1, hok.1.2⟩
  have hE_hiding : ∀ e ∈ s3Edges, ∀ (hi : e.1 < s3YList.length) (hj : e.2 < s3YList.length),
      HidingEdge3 s3List.toFinset (s3YList.get ⟨e.1, hi⟩) (s3YList.get ⟨e.2, hj⟩) := by
    intro e he hi hj
    rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
    have hok := List.all_eq_true.mp hchk.2.2.1 w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact checkEdgeWitness_sound hchk.1 hok.2 hi hj
  exact not_three_colorable_of_refute 2 4 s3Tree hE_lt hchk.2.2.2.1 hchk.2.2.2.2
    (separates_induces_coloring (fun i => s3YList.get i) s3Edges hsep hV_in hE_hiding)


def s4List : List Z3 := [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 1), (0, -1, 1)]
def s4YList : List Z3 := [(-1, -1, 2), (-1, 1, 0), (1, -1, 0), (1, 1, 0)]
def s4Witnesses : List (Nat × Nat × Nat × Nat × List Nat) := [
  (0, 1, 2, 1, [0, 0, 0, 0, 2, 0]),
  (0, 2, 2, 1, [0, 0, 0, 0, 0, 2]),
  (0, 3, 2, 1, [0, 0, 0, 2, 0, 0]),
  (1, 2, 2, 1, [2, 0, 0, 0, 0, 0]),
  (1, 3, 2, 1, [0, 0, 2, 0, 0, 0]),
  (2, 3, 2, 1, [0, 2, 0, 0, 0, 0])
]
def s4Edges : List (Nat × Nat) := s4Witnesses.map fun e => (e.1, e.2.1)
def s4Tree : RefuteTree := (.force 2 2 0 1 (.leaf 3 0 1 2))

lemma s4_cert_check :
    s4List.Nodup ∧
    (s4YList.all fun y => decide (y ∉ s4List)) = true ∧
    (s4Witnesses.all fun e => e.1 < s4YList.length && e.2.1 < s4YList.length &&
      checkEdgeWitness s4List s4YList e) = true ∧
    hasEdge s4Edges 0 1 = true ∧
    checkRefute s4YList.length s4Edges [(0, 0), (1, 1)] s4Tree = true := by
  decide

theorem s4_no_3facet_sep (P : Fin 3 → Halfspace3) :
    ¬ Separates3 s4List.toFinset s4YList.toFinset P := by
  intro hsep
  have hchk := s4_cert_check
  have hV_in : ∀ i : Fin s4YList.length,
      s4YList.get i ∈ s4YList.toFinset ∧ s4YList.get i ∉ s4List.toFinset := by
    intro i
    have hmem : s4YList.get i ∈ s4YList := List.get_mem _ _
    refine ⟨List.mem_toFinset.mpr hmem, ?_⟩
    have hall := List.all_eq_true.mp hchk.2.1 (s4YList.get i) hmem
    simp only [decide_eq_true_eq] at hall
    simpa [List.mem_toFinset] using hall
  have hE_lt : ∀ e ∈ s4Edges, e.1 < s4YList.length ∧ e.2 < s4YList.length := by
    intro e he
    rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
    have hok := List.all_eq_true.mp hchk.2.2.1 w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1, hok.1.2⟩
  have hE_hiding : ∀ e ∈ s4Edges, ∀ (hi : e.1 < s4YList.length) (hj : e.2 < s4YList.length),
      HidingEdge3 s4List.toFinset (s4YList.get ⟨e.1, hi⟩) (s4YList.get ⟨e.2, hj⟩) := by
    intro e he hi hj
    rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
    have hok := List.all_eq_true.mp hchk.2.2.1 w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact checkEdgeWitness_sound hchk.1 hok.2 hi hj
  exact not_three_colorable_of_refute 0 1 s4Tree hE_lt hchk.2.2.2.1 hchk.2.2.2.2
    (separates_induces_coloring (fun i => s4YList.get i) s4Edges hsep hV_in hE_hiding)


def T3List : List Z3 := [(-2, 1, 1), (-1, 0, 1), (-1, 1, 0), (-1, 1, 1), (0, -1, 1), (0, 0, 0), (0, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, 1), (1, -2, 1), (1, -1, 0), (1, -1, 1), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1)]
def R16List : List Z3 := [(-2, 1, 1), (-1, 0, 1), (-1, 1, 0), (-1, 1, 1), (0, -1, 1), (0, 1, -1), (0, 1, 1), (1, -2, 1), (1, -1, 0), (1, -1, 1), (1, 0, -1), (1, 0, 1), (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1)]
def valid1List : List Z3 := [(-1, 0, 1), (-1, 1, 0), (-1, 1, 1), (0, -1, 1), (0, 1, -1), (0, 1, 1), (1, -1, 0), (1, -1, 1), (1, 0, -1), (1, 0, 1), (1, 1, -1), (1, 1, 0)]

def repList : Nat → List Z3
  | 0 => delta3List
  | 1 => s2List
  | 2 => s3List
  | _ => s4List

def t3Maps : List (List Z3 × Nat × Z3 × Z3 × Z3 × Z3) := [
  ([], 0, (0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)),
  ([(-1, 0, 1)], 1, (-1, 0, 1), (1, 0, -1), (1, 1, -1), (2, 0, -1)),
  ([(-1, 1, 0)], 1, (-1, 0, 1), (1, 0, -1), (2, 0, -1), (1, 1, -1)),
  ([(-1, 1, 1)], 1, (0, 1, 0), (-1, -1, 1), (0, -1, 0), (0, -1, 1)),
  ([(0, -1, 1)], 1, (-1, 0, 1), (1, 1, -1), (1, 0, -1), (2, 0, -1)),
  ([(0, 1, -1)], 1, (-1, 0, 1), (1, 1, -1), (2, 0, -1), (1, 0, -1)),
  ([(0, 1, 1)], 1, (-1, 0, 1), (1, 1, -1), (1, 0, -1), (1, 0, 0)),
  ([(1, -1, 0)], 1, (-1, 0, 1), (2, 0, -1), (1, 0, -1), (1, 1, -1)),
  ([(1, -1, 1)], 1, (0, 1, 0), (-1, -1, 1), (0, -1, 0), (1, -1, 0)),
  ([(1, 0, -1)], 1, (-1, 0, 1), (2, 0, -1), (1, 1, -1), (1, 0, -1)),
  ([(1, 0, 1)], 1, (-1, 0, 1), (1, 0, -1), (1, 1, -1), (1, 0, 0)),
  ([(1, 1, -1)], 1, (0, 1, 0), (-1, -1, 1), (1, -1, 0), (0, -1, 0)),
  ([(1, 1, 0)], 1, (-1, 0, 1), (1, 0, -1), (1, 0, 0), (1, 1, -1)),
  ([(-1, 0, 1), (-1, 1, 0)], 2, (-1, 0, 1), (1, 0, 0), (1, 1, -1), (2, 0, -1)),
  ([(-1, 0, 1), (-1, 1, 1)], 2, (-1, 0, 1), (0, 1, -1), (1, 0, -1), (1, 1, -1)),
  ([(-1, 0, 1), (0, -1, 1)], 3, (-1, 0, 1), (1, -1, 0), (1, 0, -1), (2, 0, -1)),
  ([(-1, 0, 1), (1, 1, -1)], 2, (-1, 0, 1), (0, 1, -1), (2, 0, -1), (1, 1, -1)),
  ([(-1, 0, 1), (1, 1, 0)], 2, (-1, 0, 1), (1, 0, 0), (0, 1, -1), (2, 0, -1)),
  ([(-1, 1, 0), (-1, 1, 1)], 2, (-1, 0, 1), (0, 1, -1), (1, 1, -1), (1, 0, -1)),
  ([(-1, 1, 0), (0, 1, -1)], 3, (-1, 0, 1), (1, -1, 0), (2, 0, -1), (1, 0, -1)),
  ([(-1, 1, 0), (1, -1, 1)], 2, (-1, 0, 1), (0, 1, -1), (1, 1, -1), (2, 0, -1)),
  ([(-1, 1, 0), (1, 0, 1)], 2, (-1, 0, 1), (1, 0, 0), (1, 1, -1), (1, 0, -1)),
  ([(-1, 1, 1), (0, 1, 1)], 3, (-1, 0, 1), (1, -1, 0), (1, 0, -1), (1, 0, 0)),
  ([(-1, 1, 1), (1, -1, 0)], 2, (-1, 0, 1), (1, 1, -1), (0, 1, -1), (2, 0, -1)),
  ([(-1, 1, 1), (1, 0, -1)], 2, (-1, 0, 1), (1, 1, -1), (2, 0, -1), (0, 1, -1)),
  ([(0, -1, 1), (1, -1, 0)], 2, (-1, 0, 1), (1, 1, -1), (1, 0, 0), (2, 0, -1)),
  ([(0, -1, 1), (1, -1, 1)], 2, (-1, 0, 1), (0, 1, -1), (1, 0, -1), (2, 0, -1)),
  ([(0, -1, 1), (1, 1, -1)], 2, (-1, 0, 1), (1, 1, -1), (1, 0, -1), (2, 0, -1)),
  ([(0, -1, 1), (1, 1, 0)], 2, (-1, 0, 1), (0, 1, -1), (1, 0, 0), (2, 0, -1)),
  ([(0, 1, -1), (1, -1, 1)], 2, (-1, 0, 1), (1, 1, -1), (2, 0, -1), (1, 0, -1)),
  ([(0, 1, -1), (1, 0, -1)], 2, (-1, 0, 1), (1, 1, -1), (2, 0, -1), (1, 0, 0)),
  ([(0, 1, -1), (1, 0, 1)], 2, (-1, 0, 1), (0, 1, -1), (2, 0, -1), (1, 0, 0)),
  ([(0, 1, -1), (1, 1, -1)], 2, (-1, 0, 1), (0, 1, -1), (2, 0, -1), (1, 0, -1)),
  ([(0, 1, 1), (1, -1, 0)], 2, (-1, 0, 1), (1, 1, -1), (1, 0, 0), (1, 0, -1)),
  ([(0, 1, 1), (1, 0, -1)], 2, (-1, 0, 1), (1, 1, -1), (1, 0, -1), (1, 0, 0)),
  ([(0, 1, 1), (1, 0, 1)], 2, (-1, 0, 1), (0, 1, -1), (1, 0, -1), (1, 0, 0)),
  ([(0, 1, 1), (1, 1, 0)], 2, (-1, 0, 1), (0, 1, -1), (1, 0, 0), (1, 0, -1)),
  ([(1, -1, 0), (1, -1, 1)], 2, (-1, 0, 1), (1, 1, -1), (0, 1, -1), (1, 0, -1)),
  ([(1, -1, 0), (1, 0, -1)], 3, (-1, 0, 1), (2, 0, -1), (1, -1, 0), (1, 0, -1)),
  ([(1, -1, 1), (1, 0, 1)], 3, (-1, 0, 1), (1, -1, 0), (1, 0, -1), (1, 1, -1)),
  ([(1, 0, -1), (1, 1, -1)], 2, (-1, 0, 1), (1, 1, -1), (1, 0, -1), (0, 1, -1)),
  ([(1, 0, 1), (1, 1, 0)], 2, (-1, 0, 1), (1, 0, 0), (0, 1, -1), (1, 0, -1)),
  ([(1, 1, -1), (1, 1, 0)], 3, (-1, 0, 1), (1, -1, 0), (1, 1, -1), (1, 0, -1))
]

def inv1Wits : List (Z3 × Z3 × Z3 × Z3 × Z3) := [
  ((-2, 1, 1), ((0, 0, 0), (0, 1, 0), (0, 0, 1), (-2, 1, 1))),
  ((1, -2, 1), ((0, 0, 0), (1, 0, 0), (0, 0, 1), (1, -2, 1))),
  ((1, 1, -2), ((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, -2))),
  ((1, 1, 1), ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)))
]

def inv2Wits : List (Z3 × Z3 × Z3 × Z3 × Z3 × Z3) := [
  ((-1, 0, 1), (0, 1, -1), ((1, 0, 0), (0, 1, 0), (-1, 0, 1), (0, 1, -1))),
  ((-1, 0, 1), (0, 1, 1), ((1, 0, 0), (0, 1, 0), (-1, 0, 1), (0, 1, 1))),
  ((-1, 0, 1), (1, -1, 0), ((0, 1, 0), (0, 0, 1), (-1, 0, 1), (1, -1, 0))),
  ((-1, 0, 1), (1, -1, 1), ((0, 0, 0), (0, 1, 0), (-1, 0, 1), (1, -1, 1))),
  ((-1, 0, 1), (1, 0, -1), ((1, 0, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -1))),
  ((-1, 0, 1), (1, 0, 1), ((0, 0, 0), (0, 1, 0), (-1, 0, 1), (1, 0, 1))),
  ((-1, 1, 0), (0, -1, 1), ((1, 0, 0), (0, 0, 1), (-1, 1, 0), (0, -1, 1))),
  ((-1, 1, 0), (0, 1, 1), ((1, 0, 0), (0, 0, 1), (-1, 1, 0), (0, 1, 1))),
  ((-1, 1, 0), (1, -1, 0), ((1, 0, 0), (0, 0, 1), (-1, 1, 0), (1, -1, 0))),
  ((-1, 1, 0), (1, 0, -1), ((0, 1, 0), (0, 0, 1), (-1, 1, 0), (1, 0, -1))),
  ((-1, 1, 0), (1, 1, -1), ((0, 0, 0), (0, 0, 1), (-1, 1, 0), (1, 1, -1))),
  ((-1, 1, 0), (1, 1, 0), ((0, 0, 0), (0, 0, 1), (-1, 1, 0), (1, 1, 0))),
  ((-1, 1, 1), (0, -1, 1), ((0, 0, 0), (1, 0, 0), (-1, 1, 1), (0, -1, 1))),
  ((-1, 1, 1), (0, 1, -1), ((0, 0, 0), (1, 0, 0), (-1, 1, 1), (0, 1, -1))),
  ((-1, 1, 1), (1, -1, 1), ((0, 0, 0), (1, 0, 0), (-1, 1, 1), (1, -1, 1))),
  ((-1, 1, 1), (1, 0, 1), ((0, 0, 0), (0, 1, 0), (-1, 1, 1), (1, 0, 1))),
  ((-1, 1, 1), (1, 1, -1), ((0, 0, 0), (1, 0, 0), (-1, 1, 1), (1, 1, -1))),
  ((-1, 1, 1), (1, 1, 0), ((0, 0, 0), (0, 0, 1), (-1, 1, 1), (1, 1, 0))),
  ((0, -1, 1), (0, 1, -1), ((1, 0, 0), (0, 1, 0), (0, -1, 1), (0, 1, -1))),
  ((0, -1, 1), (0, 1, 1), ((0, 0, 0), (1, 0, 0), (0, -1, 1), (0, 1, 1))),
  ((0, -1, 1), (1, 0, -1), ((1, 0, 0), (0, 1, 0), (0, -1, 1), (1, 0, -1))),
  ((0, -1, 1), (1, 0, 1), ((1, 0, 0), (0, 1, 0), (0, -1, 1), (1, 0, 1))),
  ((0, 1, -1), (0, 1, 1), ((0, 0, 0), (1, 0, 0), (0, 1, -1), (0, 1, 1))),
  ((0, 1, -1), (1, -1, 0), ((1, 0, 0), (0, 0, 1), (0, 1, -1), (1, -1, 0))),
  ((0, 1, -1), (1, 1, 0), ((1, 0, 0), (0, 0, 1), (0, 1, -1), (1, 1, 0))),
  ((0, 1, 1), (1, -1, 1), ((0, 0, 0), (1, 0, 0), (0, 1, 1), (1, -1, 1))),
  ((0, 1, 1), (1, 1, -1), ((0, 0, 0), (1, 0, 0), (0, 1, 1), (1, 1, -1))),
  ((1, -1, 0), (1, 0, 1), ((0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, 1))),
  ((1, -1, 0), (1, 1, -1), ((0, 0, 0), (0, 0, 1), (1, -1, 0), (1, 1, -1))),
  ((1, -1, 0), (1, 1, 0), ((0, 0, 0), (0, 0, 1), (1, -1, 0), (1, 1, 0))),
  ((1, -1, 1), (1, 0, -1), ((0, 0, 0), (0, 1, 0), (1, -1, 1), (1, 0, -1))),
  ((1, -1, 1), (1, 1, -1), ((0, 0, 0), (0, 1, 0), (1, -1, 1), (1, 1, -1))),
  ((1, -1, 1), (1, 1, 0), ((0, 0, 0), (0, 0, 1), (1, -1, 1), (1, 1, 0))),
  ((1, 0, -1), (1, 0, 1), ((0, 0, 0), (0, 1, 0), (1, 0, -1), (1, 0, 1))),
  ((1, 0, -1), (1, 1, 0), ((0, 1, 0), (0, 0, 1), (1, 0, -1), (1, 1, 0))),
  ((1, 0, 1), (1, 1, -1), ((0, 0, 0), (0, 1, 0), (1, 0, 1), (1, 1, -1)))
]

def inv3Wits : List (Z3 × Z3 × Z3 × Z3 × Z3 × Z3 × Z3) := [
  ((-1, 0, 1), (-1, 1, 0), (-1, 1, 1), ((1, 0, 0), (-1, 0, 1), (-1, 1, 0), (-1, 1, 1))),
  ((-1, 0, 1), (0, -1, 1), (1, 1, -1), ((0, 0, 1), (-1, 0, 1), (0, -1, 1), (1, 1, -1))),
  ((-1, 0, 1), (0, -1, 1), (1, 1, 0), ((0, 0, 0), (-1, 0, 1), (0, -1, 1), (1, 1, 0))),
  ((-1, 0, 1), (1, 1, -1), (1, 1, 0), ((1, 0, 0), (-1, 0, 1), (1, 1, -1), (1, 1, 0))),
  ((-1, 1, 0), (0, 1, -1), (1, -1, 1), ((0, 1, 0), (-1, 1, 0), (0, 1, -1), (1, -1, 1))),
  ((-1, 1, 0), (0, 1, -1), (1, 0, 1), ((0, 0, 0), (-1, 1, 0), (0, 1, -1), (1, 0, 1))),
  ((-1, 1, 0), (1, -1, 1), (1, 0, 1), ((1, 0, 0), (-1, 1, 0), (1, -1, 1), (1, 0, 1))),
  ((-1, 1, 1), (0, 1, 1), (1, -1, 0), ((0, 1, 0), (-1, 1, 1), (0, 1, 1), (1, -1, 0))),
  ((-1, 1, 1), (0, 1, 1), (1, 0, -1), ((0, 0, 1), (-1, 1, 1), (0, 1, 1), (1, 0, -1))),
  ((-1, 1, 1), (1, -1, 0), (1, 0, -1), ((1, 0, 0), (-1, 1, 1), (1, -1, 0), (1, 0, -1))),
  ((0, -1, 1), (1, -1, 0), (1, -1, 1), ((0, 1, 0), (0, -1, 1), (1, -1, 0), (1, -1, 1))),
  ((0, -1, 1), (1, 1, -1), (1, 1, 0), ((0, 1, 0), (0, -1, 1), (1, 1, -1), (1, 1, 0))),
  ((0, 1, -1), (1, -1, 1), (1, 0, 1), ((0, 0, 1), (0, 1, -1), (1, -1, 1), (1, 0, 1))),
  ((0, 1, -1), (1, 0, -1), (1, 1, -1), ((0, 0, 1), (0, 1, -1), (1, 0, -1), (1, 1, -1))),
  ((0, 1, 1), (1, -1, 0), (1, 0, -1), ((0, 0, 0), (0, 1, 1), (1, -1, 0), (1, 0, -1))),
  ((0, 1, 1), (1, 0, 1), (1, 1, 0), ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)))
]


def isBigTetra (pts : List Z3) (p0 p1 p2 p3 : Z3) : Bool :=
  pts.contains p0 && pts.contains p1 && pts.contains p2 && pts.contains p3 &&
  decide (1 < Int.natAbs (det3Z (sub3Z p1 p0) (sub3Z p2 p0) (sub3Z p3 p0)))

lemma t3_partition_ok :
    T3List.all (fun p => delta3List.contains p || valid1List.contains p ||
      inv1Wits.any (fun w => w.1 == p)) = true := by decide

lemma inv1Wits_sound :
    inv1Wits.all (fun w =>
      isBigTetra (delta3List ++ [w.1]) w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) = true := by decide

lemma inv2Wits_sound :
    inv2Wits.all (fun w =>
      isBigTetra (delta3List ++ [w.1, w.2.1]) w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2) = true := by decide

lemma inv3Wits_sound :
    inv3Wits.all (fun w =>
      isBigTetra (delta3List ++ [w.1, w.2.1, w.2.2.1])
        w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2) = true := by decide

lemma valid1_triples_covered :
    valid1List.all (fun a => valid1List.all (fun b => valid1List.all (fun c =>
      (a == b) || (a == c) || (b == c) ||
      inv2Wits.any (fun w =>
        let p := [a, b, c]
        p.contains w.1 && p.contains w.2.1) ||
      inv3Wits.any (fun w =>
        let s := [w.1, w.2.1, w.2.2.1]
        s.contains a && s.contains b && s.contains c)))) = true := by decide

lemma t3Maps_sound :
    t3Maps.all (fun e =>
      let S := e.1
      let rid := e.2.1
      let q0 := e.2.2.1
      let c1 := e.2.2.2.1
      let c2 := e.2.2.2.2.1
      let c3 := e.2.2.2.2.2
      let d := det3Z c1 c2 c3
      let φ : AffMap3 := ⟨q0, c1, c2, c3⟩
      let src := delta3List ++ S
      let dst := repList rid
      ((d == 1) || (d == -1)) &&
      src.all (fun p => dst.contains (φ.apply p)) &&
      dst.all (fun q => src.any (fun p => φ.apply p == q))) = true := by decide

lemma t3Maps_cover_zero : t3Maps.any (fun e => e.1 == []) = true := by decide

lemma t3Maps_cover_one :
    valid1List.all (fun a => t3Maps.any (fun e => e.1 == [a])) = true := by decide

lemma t3Maps_cover_two :
    valid1List.all (fun a => valid1List.all (fun b =>
      (a == b) ||
      t3Maps.any (fun e => e.1 == [a, b] || e.1 == [b, a]) ||
      inv2Wits.any (fun w => (w.1 == a && w.2.1 == b) || (w.1 == b && w.2.1 == a)))) = true := by decide

private lemma mem_T3List_of_ineqs (z : Z3)
    (h1 : z.1 ≤ 1) (h2 : z.2.1 ≤ 1) (h3 : z.2.2 ≤ 1)
    (hsum : 0 ≤ z.1 + z.2.1 + z.2.2) : z ∈ T3List := by
  have h1lo : -2 ≤ z.1 := by omega
  have h2lo : -2 ≤ z.2.1 := by omega
  have h3lo : -2 ≤ z.2.2 := by omega
  have hx : z.1 = -2 ∨ z.1 = -1 ∨ z.1 = 0 ∨ z.1 = 1 := by omega
  have hy : z.2.1 = -2 ∨ z.2.1 = -1 ∨ z.2.1 = 0 ∨ z.2.1 = 1 := by omega
  have hz : z.2.2 = -2 ∨ z.2.2 = -1 ∨ z.2.2 = 0 ∨ z.2.2 = 1 := by omega
  rcases z with ⟨x, y, w⟩
  simp only at hsum hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first | omega | decide

/-! ### Section 3: Cramer's Rule + Unconditional Lean 4.35 Proof of AHS Proposition 9 -/

lemma cramer_det3Z (b1 b2 b3 z : Z3) :
    let p : Z3 := (z.1 * b1.1 + z.2.1 * b2.1 + z.2.2 * b3.1,
                   z.1 * b1.2.1 + z.2.1 * b2.2.1 + z.2.2 * b3.2.1,
                   z.1 * b1.2.2 + z.2.1 * b2.2.2 + z.2.2 * b3.2.2)
    det3Z p b2 b3 = z.1 * det3Z b1 b2 b3 ∧
    det3Z b1 p b3 = z.2.1 * det3Z b1 b2 b3 ∧
    det3Z b1 b2 p = z.2.2 * det3Z b1 b2 b3 ∧
    det3Z (sub3Z b1 p) (sub3Z b2 p) (sub3Z b3 p) = (1 - z.1 - z.2.1 - z.2.2) * det3Z b1 b2 b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [det3Z, sub3Z] <;> ring

lemma det3Z_mul_map (φ : AffMap3) (u v w : Z3) :
    let L (z : Z3) : Z3 := (z.1 * φ.c1.1 + z.2.1 * φ.c2.1 + z.2.2 * φ.c3.1,
                            z.1 * φ.c1.2.1 + z.2.1 * φ.c2.2.1 + z.2.2 * φ.c3.2.1,
                            z.1 * φ.c1.2.2 + z.2.1 * φ.c2.2.2 + z.2.2 * φ.c3.2.2)
    det3Z (L u) (L v) (L w) = det3Z φ.c1 φ.c2 φ.c3 * det3Z u v w := by
  dsimp [det3Z]; ring

lemma sub3Z_apply (φ : AffMap3) (a b : Z3) :
    sub3Z (φ.apply a) (φ.apply b) =
      ((a.1 - b.1) * φ.c1.1 + (a.2.1 - b.2.1) * φ.c2.1 + (a.2.2 - b.2.2) * φ.c3.1,
       (a.1 - b.1) * φ.c1.2.1 + (a.2.1 - b.2.1) * φ.c2.2.1 + (a.2.2 - b.2.2) * φ.c3.2.1,
       (a.1 - b.1) * φ.c1.2.2 + (a.2.1 - b.2.1) * φ.c2.2.2 + (a.2.2 - b.2.2) * φ.c3.2.2) := by
  dsimp [sub3Z, AffMap3.apply]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma rep_no_3facet_sep (rid : Nat) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ (repList rid).toFinset) ∧
      ∀ P : Fin 3 → Halfspace3, ¬ Separates3 (repList rid).toFinset Y P := by
  match rid with
  | 0 =>
    refine ⟨delta3YList.toFinset, ?_, delta3_no_3facet_sep le_rfl⟩
    intro y hy hX
    have hall := List.all_eq_true.mp delta3_cert_check.2.1 y (List.mem_toFinset.mp hy)
    simp only [decide_eq_true_eq] at hall
    exact hall (List.mem_toFinset.mp hX)
  | 1 =>
    refine ⟨s2YList.toFinset, ?_, s2_no_3facet_sep⟩
    intro y hy hX
    have hall := List.all_eq_true.mp s2_cert_check.2.1 y (List.mem_toFinset.mp hy)
    simp only [decide_eq_true_eq] at hall
    exact hall (List.mem_toFinset.mp hX)
  | 2 =>
    refine ⟨s3YList.toFinset, ?_, s3_no_3facet_sep⟩
    intro y hy hX
    have hall := List.all_eq_true.mp s3_cert_check.2.1 y (List.mem_toFinset.mp hy)
    simp only [decide_eq_true_eq] at hall
    exact hall (List.mem_toFinset.mp hX)
  | _ + 3 =>
    refine ⟨s4YList.toFinset, ?_, s4_no_3facet_sep⟩
    intro y hy hX
    have hall := List.all_eq_true.mp s4_cert_check.2.1 y (List.mem_toFinset.mp hy)
    simp only [decide_eq_true_eq] at hall
    exact hall (List.mem_toFinset.mp hX)

private lemma contra_of_isBigTetra (X' : Finset Z3) (pts : List Z3) (p0 p1 p2 p3 : Z3)
    (hpts : ∀ q ∈ pts, q ∈ X')
    (hmax : ∀ q0 ∈ X', ∀ q1 ∈ X', ∀ q2 ∈ X', ∀ q3 ∈ X',
      Int.natAbs (det3Z (sub3Z q1 q0) (sub3Z q2 q0) (sub3Z q3 q0)) ≤ 1)
    (hbig : isBigTetra pts p0 p1 p2 p3 = true) : False := by
  simp only [isBigTetra, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hbig
  rcases hbig with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hgt⟩
  have hle := hmax p0 (hpts p0 h0) p1 (hpts p1 h1) p2 (hpts p2 h2) p3 (hpts p3 h3)
  omega

private lemma t3_subset_no_3facet_sep (X' : Finset Z3)
    (hsub : ∀ z ∈ X', z ∈ T3List)
    (hD3 : ∀ z ∈ delta3List, z ∈ X')
    (hmax : ∀ p0 ∈ X', ∀ p1 ∈ X', ∀ p2 ∈ X', ∀ p3 ∈ X',
      Int.natAbs (det3Z (sub3Z p1 p0) (sub3Z p2 p0) (sub3Z p3 p0)) ≤ 1) :
    ∃ Y' : Finset Z3, (∀ y ∈ Y', y ∉ X') ∧ ∀ P : Fin 3 → Halfspace3, ¬ Separates3 X' Y' P := by
  classical
  let S : Finset Z3 := X' \ delta3List.toFinset
  have hS_valid1 : ∀ p ∈ S, p ∈ valid1List := by
    intro p hp
    have hpX : p ∈ X' := (Finset.mem_sdiff.mp hp).1
    have hpD : p ∉ delta3List := fun h => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr h)
    have hpart := List.all_eq_true.mp t3_partition_ok p (hsub p hpX)
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at hpart
    rcases hpart with (hD | hV) | ⟨w, hw, rfl⟩
    · exact (hpD hD).elim
    · exact hV
    · exfalso
      have hbig := List.all_eq_true.mp inv1Wits_sound w hw
      apply contra_of_isBigTetra X' (delta3List ++ [w.1]) w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 _ hmax hbig
      intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl; exact hD3 q hq; exact hpX
  have hS_card : S.card ≤ 2 := by
    by_contra hgt
    rcases Finset.two_lt_card.mp (by omega : 2 < S.card) with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
    have haX : a ∈ X' := (Finset.mem_sdiff.mp ha).1
    have hbX : b ∈ X' := (Finset.mem_sdiff.mp hb).1
    have hcX : c ∈ X' := (Finset.mem_sdiff.mp hc).1
    have hcov := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp valid1_triples_covered a (hS_valid1 a ha))
        b (hS_valid1 b hb)) c (hS_valid1 c hc)
    simp only [Bool.or_eq_true, beq_iff_eq, hab, hac, hbc, false_or,
      List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hcov
    rcases hcov with ⟨w, hw, hw1, hw2⟩ | ⟨w, hw, ⟨h1, h2⟩, h3⟩
    · have hbig := List.all_eq_true.mp inv2Wits_sound w hw
      apply contra_of_isBigTetra X' (delta3List ++ [w.1, w.2.1])
        w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 _ hmax hbig
      intro q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq hw1 hw2
      rcases hq with hq | rfl | rfl
      · exact hD3 q hq
      · rcases hw1 with rfl | rfl | rfl <;> first | exact haX | exact hbX | exact hcX
      · rcases hw2 with rfl | rfl | rfl <;> first | exact haX | exact hbX | exact hcX
    · have hbig := List.all_eq_true.mp inv3Wits_sound w hw
      have hw_in : ∀ q ∈ [w.1, w.2.1, w.2.2.1], q ∈ X' := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3 ⊢
        intro q hq
        rcases h1 with rfl | rfl | rfl <;>
          rcases h2 with h2 | h2 | h2 <;>
          rcases h3 with h3 | h3 | h3 <;>
          subst_vars <;>
          (try exact (hab rfl).elim) <;>
          (try exact (hac rfl).elim) <;>
          (try exact (hbc rfl).elim) <;>
          rcases hq with rfl | rfl | rfl <;>
          first | exact haX | exact hbX | exact hcX
      apply contra_of_isBigTetra X' (delta3List ++ [w.1, w.2.1, w.2.2.1])
        w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2 _ hmax hbig
      intro q hq
      simp only [List.mem_append] at hq
      rcases hq with hq | hq; exact hD3 q hq; exact hw_in q hq
  have hex_entry : ∃ e ∈ t3Maps, ∀ z : Z3, z ∈ X' ↔ z ∈ delta3List ++ e.1 := by
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rcases List.any_eq_true.mp t3Maps_cover_zero with ⟨e, he, he0⟩
      simp only [beq_iff_eq] at he0
      refine ⟨e, he, fun z => ?_⟩
      rw [he0, List.append_nil]
      constructor
      · intro hz
        by_contra hnot
        have : z ∈ S := Finset.mem_sdiff.mpr ⟨hz, fun h => hnot (List.mem_toFinset.mp h)⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty z this
      · exact hD3 z
    · rcases Finset.card_eq_one.mp h1 with ⟨a, haS⟩
      have ha_mem : a ∈ S := by rw [haS]; exact Finset.mem_singleton_self a
      have ha1 : a ∈ valid1List := hS_valid1 a ha_mem
      have hcov := List.all_eq_true.mp t3Maps_cover_one a ha1
      rcases List.any_eq_true.mp hcov with ⟨e, he, hea⟩
      simp only [beq_iff_eq] at hea
      refine ⟨e, he, fun z => ?_⟩
      rw [hea]
      constructor
      · intro hz
        by_cases hD : z ∈ delta3List
        · exact List.mem_append_left _ hD
        · have : z ∈ S := Finset.mem_sdiff.mpr ⟨hz, fun h => hD (List.mem_toFinset.mp h)⟩
          rw [haS, Finset.mem_singleton] at this
          exact List.mem_append_right _ (by simp [this])
      · intro hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hD | rfl
        · exact hD3 z hD
        · exact (Finset.mem_sdiff.mp ha_mem).1
    · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, habS⟩
      have ha_mem : a ∈ S := by rw [habS]; simp
      have hb_mem : b ∈ S := by rw [habS]; simp
      have ha1 : a ∈ valid1List := hS_valid1 a ha_mem
      have hb1 : b ∈ valid1List := hS_valid1 b hb_mem
      have haX : a ∈ X' := (Finset.mem_sdiff.mp ha_mem).1
      have hbX : b ∈ X' := (Finset.mem_sdiff.mp hb_mem).1
      have hcov := List.all_eq_true.mp (List.all_eq_true.mp t3Maps_cover_two a ha1) b hb1
      simp only [Bool.or_eq_true, beq_iff_eq, hab, false_or, List.any_eq_true, Bool.and_eq_true] at hcov
      rcases hcov with ⟨e, he, heab⟩ | ⟨w, hw, hwab⟩
      · refine ⟨e, he, fun z => ?_⟩
        constructor
        · intro hz
          by_cases hD : z ∈ delta3List
          · exact List.mem_append_left _ hD
          · have : z ∈ S := Finset.mem_sdiff.mpr ⟨hz, fun h => hD (List.mem_toFinset.mp h)⟩
            rw [habS] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases heab with heq | heq <;> rw [heq] <;>
              rcases this with rfl | rfl <;> exact List.mem_append_right _ (by simp)
        · intro hz
          rcases heab with heq | heq <;> rw [heq] at hz <;>
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz <;>
            rcases hz with hD | rfl | rfl
          all_goals first | exact hD3 _ hD | exact haX | exact hbX
      · exfalso
        have hbig := List.all_eq_true.mp inv2Wits_sound w hw
        apply contra_of_isBigTetra X' (delta3List ++ [w.1, w.2.1])
          w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 _ hmax hbig
        intro q hq
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hwab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hq with hD | rfl | rfl <;>
          first | exact hD3 _ hD | exact haX | exact hbX
  rcases hex_entry with ⟨e, he_mem, hX'_iff⟩
  have hsound := List.all_eq_true.mp t3Maps_sound e he_mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, List.any_eq_true] at hsound
  rcases hsound with ⟨⟨hdet, hfwd⟩, hbwd⟩
  let U : UnimodMap3 := ⟨⟨e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2⟩, hdet⟩
  have himg_eq : X'.image U.apply = (repList e.2.1).toFinset := by
    ext q
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hfwd p ((hX'_iff p).mp hp)
    · intro hq
      rcases hbwd q hq with ⟨p, hp, hpq⟩
      exact ⟨p, (hX'_iff p).mpr hp, hpq⟩
  rcases rep_no_3facet_sep e.2.1 with ⟨Yrep, hYrep_disj, hYrep_no3⟩
  refine ⟨Yrep.image U.inv.apply, ?_, ?_⟩
  · intro y hy hmem
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have : z ∈ X'.image U.apply := by
      have := Finset.mem_image_of_mem U.apply hmem
      simpa [U.apply_inv] using this
    rw [himg_eq] at this
    exact hYrep_disj z hz this
  · intro P hsep
    apply hYrep_no3 (fun i => (P i).pullback U.inv.toAffMap3)
    rw [← himg_eq]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rw [inPoly3_pullback, U.inv_apply]
      exact hsep.1 p hp
    · intro y hy hyX hIn
      rw [inPoly3_pullback] at hIn
      apply hsep.2 (U.inv.apply y) (Finset.mem_image_of_mem U.inv.apply hy) _ hIn
      intro hmem
      apply hyX
      have := Finset.mem_image_of_mem U.apply hmem
      simpa [U.apply_inv] using this

/-- **AHS (2023) Proposition 9 (100% Unconditional in Lean 4.35, zero SageMath dependency!)**:
    Every full-dimensional finite set `X ⊆ Z^3` admits a finite exterior witness set
    `Y ⊆ Z^3 \ X` that cannot be separated from `X` by 3 (or fewer) half-spaces. -/
theorem ahs_prop9_no_lt4_sep (X : Finset Z3) (hFD : FullDim3 X) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧
      ∀ k < 4, ∀ P : Fin k → Halfspace3, ¬ Separates3 X Y P := by
  classical
  let Q4 := X ×ˢ (X ×ˢ (X ×ˢ X))
  rcases hFD with ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, hdet_ne⟩
  have hQ4_ne : Q4.Nonempty := ⟨(p0, p1, p2, p3), by simp [Q4, hp0, hp1, hp2, hp3]⟩
  let vol (q : Z3 × Z3 × Z3 × Z3) : ℕ :=
    Int.natAbs (det3Z (sub3Z q.2.1 q.1) (sub3Z q.2.2.1 q.1) (sub3Z q.2.2.2 q.1))
  rcases Finset.exists_max_image Q4 vol hQ4_ne with ⟨⟨b0, b1, b2, b3⟩, hb_mem, hb_max⟩
  simp only [Q4, Finset.mem_product] at hb_mem
  rcases hb_mem with ⟨hb0, hb1, hb2, hb3⟩
  let φ : AffMap3 := ⟨b0, sub3Z b1 b0, sub3Z b2 b0, sub3Z b3 b0⟩
  let d : ℤ := det3Z φ.c1 φ.c2 φ.c3
  have hd_pos : 0 < Int.natAbs d := by
    have h0 : 0 < vol (p0, p1, p2, p3) := Int.natAbs_pos.mpr hdet_ne
    have hle := hb_max (p0, p1, p2, p3) (by simp [Q4, hp0, hp1, hp2, hp3])
    exact lt_of_lt_of_le h0 hle
  let X' : Finset Z3 := T3List.toFinset.filter (fun z => φ.apply z ∈ X)
  have hX'_iff : ∀ z : Z3, φ.apply z ∈ X ↔ z ∈ X' := by
    intro z
    constructor
    · intro hzX
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hzX⟩
      have hcr := cramer_det3Z φ.c1 φ.c2 φ.c3 z
      have hsub : sub3Z (φ.apply z) b0 =
          (z.1 * φ.c1.1 + z.2.1 * φ.c2.1 + z.2.2 * φ.c3.1,
           z.1 * φ.c1.2.1 + z.2.1 * φ.c2.2.1 + z.2.2 * φ.c3.2.1,
           z.1 * φ.c1.2.2 + z.2.1 * φ.c2.2.2 + z.2.2 * φ.c3.2.2) := by
        dsimp [sub3Z, AffMap3.apply, φ]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
      have hb_abs : ∀ a : ℤ, Int.natAbs (a * d) ≤ Int.natAbs d → Int.natAbs a ≤ 1 := by
        intro a ha
        rw [Int.natAbs_mul] at ha
        exact Nat.le_of_mul_le_mul_right (by simpa using ha) hd_pos
      have hz1 : Int.natAbs z.1 ≤ 1 := by
        apply hb_abs
        rw [← hcr.1, ← hsub]
        exact hb_max (b0, φ.apply z, b2, b3) (by simp [Q4, hb0, hzX, hb2, hb3])
      have hz2 : Int.natAbs z.2.1 ≤ 1 := by
        apply hb_abs
        rw [← hcr.2.1, ← hsub]
        exact hb_max (b0, b1, φ.apply z, b3) (by simp [Q4, hb0, hb1, hzX, hb3])
      have hz3 : Int.natAbs z.2.2 ≤ 1 := by
        apply hb_abs
        rw [← hcr.2.2.1, ← hsub]
        exact hb_max (b0, b1, b2, φ.apply z) (by simp [Q4, hb0, hb1, hb2, hzX])
      have hzsum : Int.natAbs (1 - z.1 - z.2.1 - z.2.2) ≤ 1 := by
        apply hb_abs
        rw [← hcr.2.2.2]
        have hs1 : sub3Z φ.c1 (sub3Z (φ.apply z) b0) = sub3Z b1 (φ.apply z) := by
          dsimp [sub3Z, φ]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        have hs2 : sub3Z φ.c2 (sub3Z (φ.apply z) b0) = sub3Z b2 (φ.apply z) := by
          dsimp [sub3Z, φ]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        have hs3 : sub3Z φ.c3 (sub3Z (φ.apply z) b0) = sub3Z b3 (φ.apply z) := by
          dsimp [sub3Z, φ]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        rw [← hsub, hs1, hs2, hs3]
        exact hb_max (φ.apply z, b1, b2, b3) (by simp [Q4, hzX, hb1, hb2, hb3])
      apply mem_T3List_of_ineqs <;> omega
    · intro hz; exact (Finset.mem_filter.mp hz).2
  have hX'_sub : ∀ z ∈ X', z ∈ T3List := fun z hz => List.mem_toFinset.mp (Finset.mem_filter.mp hz).1
  have hX'_D3 : ∀ z ∈ delta3List, z ∈ X' := by
    intro z hz
    rw [← hX'_iff]
    simp only [delta3List, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simpa [AffMap3.apply, φ, sub3Z] using hb0
    · convert hb1 using 1; dsimp [AffMap3.apply, φ, sub3Z]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · convert hb2 using 1; dsimp [AffMap3.apply, φ, sub3Z]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · convert hb3 using 1; dsimp [AffMap3.apply, φ, sub3Z]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hX'_max : ∀ q0 ∈ X', ∀ q1 ∈ X', ∀ q2 ∈ X', ∀ q3 ∈ X',
      Int.natAbs (det3Z (sub3Z q1 q0) (sub3Z q2 q0) (sub3Z q3 q0)) ≤ 1 := by
    intro q0 h0 q1 h1 q2 h2 q3 h3
    have hmul := det3Z_mul_map φ (sub3Z q1 q0) (sub3Z q2 q0) (sub3Z q3 q0)
    have hle := hb_max (φ.apply q0, φ.apply q1, φ.apply q2, φ.apply q3)
      (by simp [Q4, (hX'_iff _).mpr h0, (hX'_iff _).mpr h1, (hX'_iff _).mpr h2, (hX'_iff _).mpr h3])
    dsimp [vol] at hle
    rw [sub3Z_apply, sub3Z_apply, sub3Z_apply] at hle
    have heq : det3Z
        ((q1.1 - q0.1) * φ.c1.1 + (q1.2.1 - q0.2.1) * φ.c2.1 + (q1.2.2 - q0.2.2) * φ.c3.1,
         (q1.1 - q0.1) * φ.c1.2.1 + (q1.2.1 - q0.2.1) * φ.c2.2.1 + (q1.2.2 - q0.2.2) * φ.c3.2.1,
         (q1.1 - q0.1) * φ.c1.2.2 + (q1.2.1 - q0.2.1) * φ.c2.2.2 + (q1.2.2 - q0.2.2) * φ.c3.2.2)
        ((q2.1 - q0.1) * φ.c1.1 + (q2.2.1 - q0.2.1) * φ.c2.1 + (q2.2.2 - q0.2.2) * φ.c3.1,
         (q2.1 - q0.1) * φ.c1.2.1 + (q2.2.1 - q0.2.1) * φ.c2.2.1 + (q2.2.2 - q0.2.2) * φ.c3.2.1,
         (q2.1 - q0.1) * φ.c1.2.2 + (q2.2.1 - q0.2.1) * φ.c2.2.2 + (q2.2.2 - q0.2.2) * φ.c3.2.2)
        ((q3.1 - q0.1) * φ.c1.1 + (q3.2.1 - q0.2.1) * φ.c2.1 + (q3.2.2 - q0.2.2) * φ.c3.1,
         (q3.1 - q0.1) * φ.c1.2.1 + (q3.2.1 - q0.2.1) * φ.c2.2.1 + (q3.2.2 - q0.2.2) * φ.c3.2.1,
         (q3.1 - q0.1) * φ.c1.2.2 + (q3.2.1 - q0.2.1) * φ.c2.2.2 + (q3.2.2 - q0.2.2) * φ.c3.2.2) =
        d * det3Z (sub3Z q1 q0) (sub3Z q2 q0) (sub3Z q3 q0) := by
      simpa [sub3Z, d] using hmul
    rw [heq, Int.natAbs_mul] at hle
    exact Nat.le_of_mul_le_mul_left (by simpa using hle) hd_pos
  rcases t3_subset_no_3facet_sep X' hX'_sub hX'_D3 hX'_max with ⟨Y', hY'_disj, hY'_no3⟩
  let Y := Y'.image φ.apply
  have hY_disj : ∀ y ∈ Y, y ∉ X := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    intro hmem
    exact hY'_disj z hz ((hX'_iff z).mp hmem)
  have hno_lt4 : ∀ k < 4, ∀ P : Fin k → Halfspace3, ¬ Separates3 X Y P := by
    intro k hk P hsep
    let P3 : Fin 3 → Halfspace3 := fun i =>
      if h : i.val < k then P ⟨i.val, h⟩ else ⟨(0, 0, 0), 0⟩
    have hsep3 : Separates3 X Y P3 := by
      constructor
      · intro x hx i
        dsimp [P3]; split_ifs with h
        · exact hsep.1 x hx ⟨i.val, h⟩
        · simp [Halfspace3.sat, dot3]
      · intro y hy hyX hIn
        apply hsep.2 y hy hyX
        intro i
        have hi := hIn ⟨i.val, by omega⟩
        simpa [P3, i.isLt] using hi
    exact hY'_no3 (fun i => (P3 i).pullback φ)
      (separates3_sublattice φ (fun z hz => (hX'_iff z).mpr hz)
        (fun z _ hz hmem => hz ((hX'_iff z).mp hmem)) hsep3)
  exact ⟨Y, hY_disj, hno_lt4⟩

theorem conj10_of_rc_le_4 (X : Finset Z3) (hFD : FullDim3 X)
    (h4 : ∃ P : Fin 4 → Halfspace3, IsRelaxation3 X P) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = rc3 X ∧ rc3 X = 4 := by
  rcases ahs_prop9_no_lt4_sep X hFD with ⟨Y, hY_disj, hno_lt4⟩
  rcases h4 with ⟨P4, hP4⟩
  have hrcOn_ge : 4 ≤ rcOn3 X Y := by
    unfold rcOn3
    have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, Separates3 X Y P}).Nonempty :=
      ⟨4, P4, isRelaxation_imp_separates hP4⟩
    apply le_csInf hne
    rintro k ⟨P, hP⟩
    by_contra hlt
    exact hno_lt4 k (by omega) P hP
  have hrcOn_le : rcOn3 X Y ≤ 4 :=
    Nat.sInf_le ⟨P4, isRelaxation_imp_separates hP4⟩
  have hrc_ge : 4 ≤ rc3 X := by
    unfold rc3
    have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, IsRelaxation3 X P}).Nonempty := ⟨4, P4, hP4⟩
    apply le_csInf hne
    rintro k ⟨P, hP⟩
    by_contra hlt
    exact hno_lt4 k (by omega) P (isRelaxation_imp_separates hP)
  have hrc_le : rc3 X ≤ 4 := Nat.sInf_le ⟨P4, hP4⟩
  exact ⟨Y, hY_disj, by omega, by omega⟩

#print axioms s2_no_3facet_sep
#print axioms s3_no_3facet_sep
#print axioms s4_no_3facet_sep
#print axioms ahs_prop9_no_lt4_sep
#print axioms conj10_of_rc_le_4

end AHSC10
