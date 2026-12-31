/-
Q21Main.lean -- the d = 3 negative answer to Question 21 of Averkov--Hojny--Schymura,
"Computational aspects of relaxation complexity: possibilities and limitations"
(Math. Program. 197 (2023) 1173--1200, arXiv 2105.12509):

  there is no constant h_3 with rc(X) <= H(X) + h_3 for all finite full-dimensional
  lattice-convex X in Z^3.

Definitions follow the paper:
* lattice-convex  : conv(X) ∩ Z^d = X;
* full-dimensional: aff(X) = R^d;
* relaxation      : n real linear inequalities a_i . x <= b_i whose integer solutions are exactly X
                    (rc(X) = least such n; we state the lower bound for every relaxation);
* hiding set      : H ⊆ Z^d \ X with [x, y] ∩ conv(X) ≠ ∅ for all distinct x, y ∈ H.
-/
module

public import Mathlib
public import Q21Data
public import Q21Core

@[expose] public section


namespace Q21

/-! ## definitions -/

/-- the inclusion `Z^d → R^d` -/
def emb {d : ℕ} (p : Fin d → ℤ) : Fin d → ℝ := fun i => (p i : ℝ)

/-- `X` is lattice-convex: `conv(X) ∩ Z^d = X` -/
def LatticeConvex {d : ℕ} (X : Finset (Fin d → ℤ)) : Prop :=
  ∀ p : Fin d → ℤ, emb p ∈ convexHull ℝ (emb '' (X : Set (Fin d → ℤ))) → p ∈ X

/-- `X` is full-dimensional: its affine hull is `R^d` -/
def FullDim {d : ℕ} (X : Finset (Fin d → ℤ)) : Prop :=
  affineSpan ℝ (emb '' (X : Set (Fin d → ℤ))) = ⊤

/-- `a_i . x <= b_i` (`i < n`) is a relaxation of `X`: its integer points are exactly `X` -/
def IsRelaxation {d n : ℕ} (X : Finset (Fin d → ℤ)) (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ) : Prop :=
  ∀ p : Fin d → ℤ, p ∈ X ↔ ∀ i, ∑ j, a i j * (p j : ℝ) ≤ b i

/-- `H` is a hiding set of `X` -/
def IsHidingSet {d : ℕ} (X H : Finset (Fin d → ℤ)) : Prop :=
  (∀ h ∈ H, h ∉ X) ∧ ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
    (segment ℝ (emb x) (emb y) ∩ convexHull ℝ (emb '' (X : Set (Fin d → ℤ)))).Nonempty

/-! ## half-spaces -/

lemma isLinear_dot {d : ℕ} (a : Fin d → ℝ) : IsLinearMap ℝ (fun x : Fin d → ℝ => ∑ i, a i * x i) := by
  constructor
  · intro x y; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro r x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

lemma hull_le {d : ℕ} (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) (c : ℝ)
    (h : ∀ x ∈ S, ∑ i, a i * x i ≤ c) {z : Fin d → ℝ} (hz : z ∈ convexHull ℝ S) :
    ∑ i, a i * z i ≤ c := by
  have hconv : Convex ℝ {y : Fin d → ℝ | ∑ i, a i * y i ≤ c} := convex_halfSpace_le (isLinear_dot a) c
  have hsub : S ⊆ {y : Fin d → ℝ | ∑ i, a i * y i ≤ c} := fun y hy => h y hy
  exact convexHull_min hsub hconv hz

lemma seg_hull_empty {d : ℕ} (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) (c : ℝ)
    (h : ∀ x ∈ S, ∑ i, a i * x i ≤ c) {p q : Fin d → ℝ}
    (hp : c < ∑ i, a i * p i) (hq : c < ∑ i, a i * q i) :
    segment ℝ p q ∩ convexHull ℝ S = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz hz'
  have h1 : c < ∑ i, a i * z i := (convex_halfSpace_gt (isLinear_dot a) c).segment_subset hp hq hz
  have h2 := hull_le S a c h hz'
  linarith

lemma hull3_le (X : Finset (Fin 3 → ℤ)) (a0 a1 a2 c : ℝ)
    (h : ∀ x ∈ X, a0 * (x 0 : ℝ) + a1 * x 1 + a2 * x 2 ≤ c) {p : Fin 3 → ℤ}
    (hp : emb p ∈ convexHull ℝ (emb '' (X : Set (Fin 3 → ℤ)))) :
    a0 * (p 0 : ℝ) + a1 * p 1 + a2 * p 2 ≤ c := by
  have := hull_le _ ![a0, a1, a2] c ?_ hp
  · simpa [Fin.sum_univ_three, emb] using this
  · rintro _ ⟨x, hx, rfl⟩
    simpa [Fin.sum_univ_three, emb] using h x hx

lemma seg3_empty (X : Finset (Fin 3 → ℤ)) (a0 a1 a2 c : ℝ)
    (h : ∀ x ∈ X, a0 * (x 0 : ℝ) + a1 * x 1 + a2 * x 2 ≤ c) {p q : Fin 3 → ℤ}
    (hp : c < a0 * (p 0 : ℝ) + a1 * p 1 + a2 * p 2) (hq : c < a0 * (q 0 : ℝ) + a1 * q 1 + a2 * q 2) :
    segment ℝ (emb p) (emb q) ∩ convexHull ℝ (emb '' (X : Set (Fin 3 → ℤ))) = ∅ := by
  apply seg_hull_empty _ ![a0, a1, a2] c
  · rintro _ ⟨x, hx, rfl⟩
    simpa [Fin.sum_univ_three, emb] using h x hx
  · simpa [Fin.sum_univ_three, emb] using hp
  · simpa [Fin.sum_univ_three, emb] using hq

/-! ## pieces (fact C) and supporting planes through two points of a piece -/

/-- representative of the residue class of `(x, y)` in its piece, and the piece type -/
def rep1 (x y : ℤ) : ℤ := (pieceRep (x % 4).toNat (y % 4).toNat).2.1
def rep2 (x y : ℤ) : ℤ := (pieceRep (x % 4).toNat (y % 4).toNat).2.2
def ptype (x y : ℤ) : ℕ := (pieceRep (x % 4).toNat (y % 4).toNat).1

lemma coverOK_at {rx ry : ℕ} (hrx : rx < 4) (hry : ry < 4) :
    (pieceRep rx ry).2.1 % 4 = rx ∧ (pieceRep rx ry).2.2 % 4 = ry ∧
    -1 ≤ (pieceRep rx ry).2.1 ∧ (pieceRep rx ry).2.1 ≤ 3 ∧
    -1 ≤ (pieceRep rx ry).2.2 ∧ (pieceRep rx ry).2.2 ≤ 3 ∧ (pieceRep rx ry).1 < 5 ∧
    ∀ sx < 4, ∀ sy < 4, (pieceRep rx ry).1 = (pieceRep sx sy).1 →
      ∃ P ∈ planes, P.at (pieceRep rx ry).2.1 (pieceRep rx ry).2.2 = true ∧
        P.at (pieceRep sx sy).2.1 (pieceRep sx sy).2.2 = true := by
  have h := coverOK_eq_true
  unfold coverOK at h
  rw [List.all_eq_true] at h
  have h1 := h rx (List.mem_range.2 hrx)
  rw [List.all_eq_true] at h1
  have h2 := h1 ry (List.mem_range.2 hry)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, hG⟩, hH⟩ := h2
  refine ⟨hA, hB, hC, hD, hE, hF, hG, ?_⟩
  intro sx hsx sy hsy heq
  rcases hH sx hsx sy hsy with h | h
  · exact absurd heq h
  · exact h

lemma rep_eq (x y : ℤ) : x = rep1 x y + 4 * ((x - rep1 x y) / 4) ∧ y = rep2 x y + 4 * ((y - rep2 x y) / 4) := by
  obtain ⟨hA, hB, -⟩ := coverOK_at (res_lt x) (res_lt y)
  rw [res_cast] at hA
  rw [res_cast] at hB
  unfold rep1 rep2
  constructor <;> omega

/-- an affine minorant of `phi` touching it at two points of the same piece -/
lemma pair_minorant (x y x' y' : ℤ) (hτ : ptype x y = ptype x' y')
    (hv1 : (x - rep1 x y) / 4 = (x' - rep1 x' y') / 4) (hv2 : (y - rep2 x y) / 4 = (y' - rep2 x' y') / 4) :
    ∃ α β γ : ℤ, (∀ u v, α * u + β * v + γ ≤ phi u v) ∧ α * x + β * y + γ = phi x y ∧
      α * x' + β * y' + γ = phi x' y' := by
  obtain ⟨-, -, -, -, -, -, -, hP⟩ := coverOK_at (res_lt x) (res_lt y)
  unfold ptype at hτ
  obtain ⟨P, hPm, hP1, hP2⟩ := hP _ (res_lt x') _ (res_lt y') hτ
  unfold Plane.at at hP1 hP2
  simp only [decide_eq_true_eq] at hP1 hP2
  obtain ⟨v1, hv1d⟩ : ∃ v : ℤ, v = (x - rep1 x y) / 4 := ⟨_, rfl⟩
  obtain ⟨v2, hv2d⟩ : ∃ v : ℤ, v = (y - rep2 x y) / 4 := ⟨_, rfl⟩
  have hx := (rep_eq x y).1
  have hy := (rep_eq x y).2
  have hx' := (rep_eq x' y').1
  have hy' := (rep_eq x' y').2
  refine ⟨P.a + 8 * (20 * v1 - 9 * v2), P.b + 8 * (-9 * v1 + 20 * v2),
    P.g - 4 * (P.a * v1 + P.b * v2) - 16 * (20 * v1 * v1 - 18 * v1 * v2 + 20 * v2 * v2), ?_, ?_, ?_⟩
  · intro u v; exact shear_minorant P.a P.b P.g (Plane.global hPm) v1 v2 u v
  · have := shear_at P.a P.b P.g _ _ v1 v2 hP1
    have e1 : (pieceRep (x % 4).toNat (y % 4).toNat).2.1 + 4 * v1 = x := by
      unfold rep1 at hx hv1d; omega
    have e2 : (pieceRep (x % 4).toNat (y % 4).toNat).2.2 + 4 * v2 = y := by
      unfold rep2 at hy hv2d; omega
    rw [e1, e2] at this
    exact this
  · have := shear_at P.a P.b P.g _ _ v1 v2 hP2
    have e1 : (pieceRep (x' % 4).toNat (y' % 4).toNat).2.1 + 4 * v1 = x' := by
      unfold rep1 at hx' hv1 hv1d; omega
    have e2 : (pieceRep (x' % 4).toNat (y' % 4).toNat).2.2 + 4 * v2 = y' := by
      unfold rep2 at hy' hv2 hv2d; omega
    rw [e1, e2] at this
    exact this

/-! ## the family X_k (manuscript section 4) -/

/-- `N = 1 + max_{w ∈ D} phi(w)` -/
def Ntop (k : ℕ) : ℤ := 1 + (((Dset k).sup fun w => (phi w.1 w.2).toNat : ℕ) : ℤ)

lemma phi_le_Ntop {k : ℕ} {w : ℤ × ℤ} (hw : w ∈ Dset k) : phi w.1 w.2 ≤ Ntop k - 1 := by
  unfold Ntop
  have h1 : (phi w.1 w.2).toNat ≤ (Dset k).sup fun w => (phi w.1 w.2).toNat :=
    Finset.le_sup (f := fun w => (phi w.1 w.2).toNat) hw
  have h2 : ((phi w.1 w.2).toNat : ℤ) = phi w.1 w.2 := Int.toNat_of_nonneg (phi_nonneg _ _)
  omega

/-- `X_k = {(w, z) : w ∈ D, phi(w) <= z <= N}` with `D = {0, ..., 4k-1}^2` -/
def Xk (k : ℕ) : Finset (Fin 3 → ℤ) :=
  (Dset k).biUnion fun w => (Finset.Icc (phi w.1 w.2) (Ntop k)).image fun z => ![w.1, w.2, z]

lemma mem_Xk {k : ℕ} {p : Fin 3 → ℤ} :
    p ∈ Xk k ↔ (p 0, p 1) ∈ Dset k ∧ phi (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ Ntop k := by
  constructor
  · intro h
    simp only [Xk, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at h
    obtain ⟨w, hw, z, ⟨hz1, hz2⟩, rfl⟩ := h
    exact ⟨hw, hz1, hz2⟩
  · rintro ⟨h1, h2, h3⟩
    simp only [Xk, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    refine ⟨(p 0, p 1), h1, p 2, ⟨h2, h3⟩, ?_⟩
    ext i; fin_cases i <;> rfl

lemma mem_Xk' {k : ℕ} {p : Fin 3 → ℤ} (hp : p ∈ Xk k) :
    0 ≤ p 0 ∧ p 0 ≤ 4 * (k : ℤ) - 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 4 * (k : ℤ) - 1 ∧
      phi (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ Ntop k := by
  rw [mem_Xk, mem_Dset'] at hp
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma Iset_sub_Dset (k : ℕ) : Iset k ⊆ Dset k := by
  intro w hw
  obtain ⟨h1, h2, h3, h4⟩ := mem_Iset.1 hw
  exact mem_Dset.2 ⟨by omega, by omega, by omega, by omega⟩

/-! ## lemma 2: X_k is lattice-convex and full-dimensional -/

theorem Xk_latticeConvex (k : ℕ) : LatticeConvex (Xk k) := by
  intro p hp
  have c1 := hull3_le (Xk k) (-1) 0 0 0 (fun x hx => by
    have h := (mem_Xk' hx).1
    have : (0 : ℝ) ≤ x 0 := by exact_mod_cast h
    linarith) hp
  have c2 := hull3_le (Xk k) 1 0 0 (4 * (k : ℝ) - 1) (fun x hx => by
    have h := (mem_Xk' hx).2.1
    have : (x 0 : ℝ) ≤ 4 * (k : ℝ) - 1 := by exact_mod_cast h
    linarith) hp
  have c3 := hull3_le (Xk k) 0 (-1) 0 0 (fun x hx => by
    have h := (mem_Xk' hx).2.2.1
    have : (0 : ℝ) ≤ x 1 := by exact_mod_cast h
    linarith) hp
  have c4 := hull3_le (Xk k) 0 1 0 (4 * (k : ℝ) - 1) (fun x hx => by
    have h := (mem_Xk' hx).2.2.2.1
    have : (x 1 : ℝ) ≤ 4 * (k : ℝ) - 1 := by exact_mod_cast h
    linarith) hp
  have c5 := hull3_le (Xk k) 0 0 1 (Ntop k : ℝ) (fun x hx => by
    have h := (mem_Xk' hx).2.2.2.2.2
    have : (x 2 : ℝ) ≤ (Ntop k : ℝ) := by exact_mod_cast h
    linarith) hp
  obtain ⟨α, β, γ, hmin, heq, -⟩ := pair_minorant (p 0) (p 1) (p 0) (p 1) rfl rfl rfl
  have c6 := hull3_le (Xk k) α β (-1) (-γ : ℝ) (fun x hx => by
    have h := (mem_Xk' hx).2.2.2.2.1
    have h' := hmin (x 0) (x 1)
    have : ((α * x 0 + β * x 1 + γ : ℤ) : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast h'.trans h
    push_cast at this
    linarith) hp
  have i1 : 0 ≤ p 0 := by have : (0 : ℝ) ≤ p 0 := by linarith
                          exact_mod_cast this
  have i2 : p 0 ≤ 4 * (k : ℤ) - 1 := by
    have : (p 0 : ℝ) ≤ 4 * (k : ℝ) - 1 := by linarith
    exact_mod_cast this
  have i3 : 0 ≤ p 1 := by have : (0 : ℝ) ≤ p 1 := by linarith
                          exact_mod_cast this
  have i4 : p 1 ≤ 4 * (k : ℤ) - 1 := by
    have : (p 1 : ℝ) ≤ 4 * (k : ℝ) - 1 := by linarith
    exact_mod_cast this
  have i5 : p 2 ≤ Ntop k := by
    have : (p 2 : ℝ) ≤ (Ntop k : ℝ) := by linarith
    exact_mod_cast this
  have i6 : phi (p 0) (p 1) ≤ p 2 := by
    have : ((α * p 0 + β * p 1 + γ : ℤ) : ℝ) ≤ (p 2 : ℝ) := by push_cast; linarith
    have : α * p 0 + β * p 1 + γ ≤ p 2 := by exact_mod_cast this
    linarith
  rw [mem_Xk, mem_Dset']
  exact ⟨⟨i1, i2, i3, i4⟩, i6, i5⟩

theorem Xk_fullDim (k : ℕ) (hk : 1 ≤ k) : FullDim (Xk k) := by
  have hD : ∀ a b : ℤ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (a, b) ∈ Dset k :=
    fun a b h1 h2 h3 h4 => mem_Dset'.2 ⟨h1, by omega, h3, by omega⟩
  have m0 : ![0, 0, Ntop k] ∈ Xk k := by
    rw [mem_Xk]
    have := phi_le_Ntop (hD 0 0 le_rfl zero_le_one le_rfl zero_le_one)
    simp only at this
    refine ⟨hD 0 0 le_rfl zero_le_one le_rfl zero_le_one, ?_, ?_⟩
    · show phi 0 0 ≤ Ntop k; omega
    · show Ntop k ≤ Ntop k; exact le_rfl
  have m1 : ![1, 0, Ntop k] ∈ Xk k := by
    rw [mem_Xk]
    have := phi_le_Ntop (hD 1 0 zero_le_one le_rfl le_rfl zero_le_one)
    simp only at this
    refine ⟨hD 1 0 zero_le_one le_rfl le_rfl zero_le_one, ?_, ?_⟩
    · show phi 1 0 ≤ Ntop k; omega
    · show Ntop k ≤ Ntop k; exact le_rfl
  have m2 : ![0, 1, Ntop k] ∈ Xk k := by
    rw [mem_Xk]
    have := phi_le_Ntop (hD 0 1 le_rfl zero_le_one zero_le_one le_rfl)
    simp only at this
    refine ⟨hD 0 1 le_rfl zero_le_one zero_le_one le_rfl, ?_, ?_⟩
    · show phi 0 1 ≤ Ntop k; omega
    · show Ntop k ≤ Ntop k; exact le_rfl
  have m3 : ![0, 0, Ntop k - 1] ∈ Xk k := by
    rw [mem_Xk]
    have := phi_le_Ntop (hD 0 0 le_rfl zero_le_one le_rfl zero_le_one)
    simp only at this
    refine ⟨hD 0 0 le_rfl zero_le_one le_rfl zero_le_one, ?_, ?_⟩
    · show phi 0 0 ≤ Ntop k - 1; omega
    · show Ntop k - 1 ≤ Ntop k; omega
  have img : ∀ p ∈ Xk k, emb p ∈ emb '' (Xk k : Set (Fin 3 → ℤ)) :=
    fun p hp => Set.mem_image_of_mem emb (Finset.mem_coe.2 hp)
  have v0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ vectorSpan ℝ (emb '' (Xk k : Set (Fin 3 → ℤ))) := by
    have := vsub_mem_vectorSpan ℝ (img _ m1) (img _ m0)
    convert this using 1
    ext i; fin_cases i <;> simp [emb]
  have v1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ vectorSpan ℝ (emb '' (Xk k : Set (Fin 3 → ℤ))) := by
    have := vsub_mem_vectorSpan ℝ (img _ m2) (img _ m0)
    convert this using 1
    ext i; fin_cases i <;> simp [emb]
  have v2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ vectorSpan ℝ (emb '' (Xk k : Set (Fin 3 → ℤ))) := by
    have := vsub_mem_vectorSpan ℝ (img _ m0) (img _ m3)
    convert this using 1
    ext i; fin_cases i <;> simp [emb]
  have hne : (emb '' (Xk k : Set (Fin 3 → ℤ))).Nonempty := ⟨_, img _ m0⟩
  unfold FullDim
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) hne]
  rw [Submodule.eq_top_iff']
  intro v
  have hv : v = v 0 • (![1, 0, 0] : Fin 3 → ℝ) + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hv]
  exact add_mem (add_mem (Submodule.smul_mem _ _ v0) (Submodule.smul_mem _ _ v1)) (Submodule.smul_mem _ _ v2)

/-! ## proposition 5: every relaxation of X_k has at least |I|/3 inequalities -/

lemma band_of_ineq (α β γ b : ℝ) (hγ : γ < 0) (x1 x2 f x1' x2' f' : ℝ)
    (h1 : b < α * x1 + β * x2 + γ * (f - 1)) (h2 : α * x1' + β * x2' + γ * f' ≤ b) :
    f - α / (-γ) * x1 - β / (-γ) * x2 - 1 < f' - α / (-γ) * x1' - β / (-γ) * x2' := by
  have hl : 0 < -γ := by linarith
  have ht : α / (-γ) * (-γ) = α := div_mul_cancel₀ α (ne_of_gt hl)
  have hu : β / (-γ) * (-γ) = β := div_mul_cancel₀ β (ne_of_gt hl)
  have key : (-γ) * (f - α / (-γ) * x1 - β / (-γ) * x2 - 1) < (-γ) * (f' - α / (-γ) * x1' - β / (-γ) * x2') := by
    have e1 : (-γ) * (f - α / (-γ) * x1 - β / (-γ) * x2 - 1)
        = -γ * f - (α / (-γ) * (-γ)) * x1 - (β / (-γ) * (-γ)) * x2 + γ := by ring
    have e2 : (-γ) * (f' - α / (-γ) * x1' - β / (-γ) * x2')
        = -γ * f' - (α / (-γ) * (-γ)) * x1' - (β / (-γ) * (-γ)) * x2' := by ring
    rw [e1, e2, ht, hu]
    linarith
  exact lt_of_mul_lt_mul_left key hl.le

/-- the lower point `y_w = (w, phi(w) - 1)` -/
def ylow (w : ℤ × ℤ) : Fin 3 → ℤ := ![w.1, w.2, phi w.1 w.2 - 1]

lemma fiber_card_le (k : ℕ) {n : ℕ} (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ)
    (h : IsRelaxation (Xk k) a b) (i : Fin n) :
    ((Iset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ))).card ≤ 3 := by
  classical
  by_cases hS : (Iset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ)) = ∅
  · rw [hS]; simp
  obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.2 hS
  have hX : ∀ x : ℤ × ℤ, x ∈ Dset k →
      a i 0 * (x.1 : ℝ) + a i 1 * (x.2 : ℝ) + a i 2 * (phi x.1 x.2 : ℝ) ≤ b i := by
    intro x hx
    have hmem : (![x.1, x.2, phi x.1 x.2] : Fin 3 → ℤ) ∈ Xk k := by
      rw [mem_Xk]
      have := phi_le_Ntop hx
      refine ⟨hx, le_rfl, ?_⟩
      show phi x.1 x.2 ≤ Ntop k
      omega
    have := (h _).1 hmem i
    simpa [Fin.sum_univ_three] using this
  have hY : ∀ w ∈ (Iset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ)),
      b i < a i 0 * (w.1 : ℝ) + a i 1 * (w.2 : ℝ) + a i 2 * ((phi w.1 w.2 : ℝ) - 1) := by
    intro w hw
    have := (Finset.mem_filter.1 hw).2
    simpa [Fin.sum_univ_three, ylow] using this
  have hγ : a i 2 < 0 := by
    have h1 := hY w0 hw0
    have h2 := hX w0 (Iset_sub_Dset k (Finset.mem_filter.1 hw0).1)
    linarith
  apply band_card_le k (a i 0 / (-(a i 2))) (a i 1 / (-(a i 2))) _ (Finset.filter_subset _ _)
  intro w hw w' hw'
  unfold gfun
  exact band_of_ineq (a i 0) (a i 1) (a i 2) (b i) hγ _ _ _ _ _ _ (hY w hw) (hX w' hw')

theorem Xk_rc_lower_card (k : ℕ) {n : ℕ} (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ)
    (h : IsRelaxation (Xk k) a b) : (Iset k).card ≤ 3 * n := by
  classical
  have hsub : Iset k ⊆ Finset.univ.biUnion
      (fun i => (Iset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ))) := by
    intro w hw
    have hnot : ylow w ∉ Xk k := by
      rw [mem_Xk]
      rintro ⟨-, h2, -⟩
      simp [ylow] at h2
    rw [h] at hnot
    obtain ⟨i, hi⟩ := not_forall.1 hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨i, hw, not_le.1 hi⟩
  calc (Iset k).card ≤ (Finset.univ.biUnion
        (fun i => (Iset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i, ((Iset k).filter (fun w => b i < ∑ j, a i j * ((ylow w) j : ℝ))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, 3 := Finset.sum_le_sum (fun i _ => fiber_card_le k a b h i)
    _ = 3 * n := by simp [mul_comm]

lemma Iset_card (k : ℕ) (hk : 2 ≤ k) : ((Iset k).card : ℤ) = (4 * (k : ℤ) - 8) ^ 2 := by
  unfold Iset
  rw [Finset.card_product, Int.card_Icc]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  ring

/-- **Proposition 5.** every relaxation of `X_k` has at least `(4k-8)^2 / 3` inequalities -/
theorem Xk_rc_lower (k : ℕ) (hk : 2 ≤ k) {n : ℕ} (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ)
    (h : IsRelaxation (Xk k) a b) : (4 * (k : ℤ) - 8) ^ 2 ≤ 3 * n := by
  rw [← Iset_card k hk]
  exact_mod_cast Xk_rc_lower_card k a b h

/-! ## section 6: every hiding set of X_k has at most 5 + 5 (k+1)^2 points -/

/-- the buckets of section 6: top, four walls, and the pieces of fact C meeting `D` -/
def bucket (k : ℕ) (p : Fin 3 → ℤ) : ℤ × ℤ × ℤ :=
  if Ntop k < p 2 then (-1, 0, 0)
  else if p 0 < 0 then (-2, 0, 0)
  else if 4 * (k : ℤ) - 1 < p 0 then (-2, 1, 0)
  else if p 1 < 0 then (-2, 2, 0)
  else if 4 * (k : ℤ) - 1 < p 1 then (-2, 3, 0)
  else ((ptype (p 0) (p 1) : ℤ), (p 0 - rep1 (p 0) (p 1)) / 4, (p 1 - rep2 (p 0) (p 1)) / 4)

def labels (k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ({(-1, 0, 0), (-2, 0, 0), (-2, 1, 0), (-2, 2, 0), (-2, 3, 0)} : Finset (ℤ × ℤ × ℤ)) ∪
    (Finset.Icc (0 : ℤ) 4 ×ˢ Finset.Icc (0 : ℤ) k ×ˢ Finset.Icc (0 : ℤ) k)

lemma labels_card (k : ℕ) : (labels k).card ≤ 5 + 5 * (k + 1) ^ 2 := by
  unfold labels
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ({(-1, 0, 0), (-2, 0, 0), (-2, 1, 0), (-2, 2, 0), (-2, 3, 0)} : Finset (ℤ × ℤ × ℤ)).card = 5 := by
    rfl
  have h2 : (Finset.Icc (0 : ℤ) 4).card = 5 := by rfl
  have h3 : (Finset.Icc (0 : ℤ) k).card = k + 1 := by
    rw [Int.card_Icc]; omega
  rw [h1, Finset.card_product, Finset.card_product, h2, h3]
  nlinarith

lemma bucket_mem (k : ℕ) (p : Fin 3 → ℤ) : bucket k p ∈ labels k := by
  unfold bucket labels
  split_ifs with h1 h2 h3 h4 h5
  · simp
  · simp
  · simp
  · simp
  · simp
  · apply Finset.mem_union_right
    obtain ⟨hA, hB, hC, hD, hE, hF, hG, -⟩ := coverOK_at (res_lt (p 0)) (res_lt (p 1))
    rw [res_cast] at hA
    rw [res_cast] at hB
    simp only [Finset.mem_product, Finset.mem_Icc]
    unfold ptype rep1 rep2
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

lemma bucket_top {k : ℕ} {p : Fin 3 → ℤ} (h : bucket k p = (-1, 0, 0)) : Ntop k < p 2 := by
  unfold bucket at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> (try simp only [Prod.mk.injEq] at h) <;> omega

lemma bucket_w0 {k : ℕ} {p : Fin 3 → ℤ} (h : bucket k p = (-2, 0, 0)) : p 0 < 0 := by
  unfold bucket at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> (try simp only [Prod.mk.injEq] at h) <;> omega

lemma bucket_w1 {k : ℕ} {p : Fin 3 → ℤ} (h : bucket k p = (-2, 1, 0)) : 4 * (k : ℤ) - 1 < p 0 := by
  unfold bucket at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> (try simp only [Prod.mk.injEq] at h) <;> omega

lemma bucket_w2 {k : ℕ} {p : Fin 3 → ℤ} (h : bucket k p = (-2, 2, 0)) : p 1 < 0 := by
  unfold bucket at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> (try simp only [Prod.mk.injEq] at h) <;> omega

lemma bucket_w3 {k : ℕ} {p : Fin 3 → ℤ} (h : bucket k p = (-2, 3, 0)) : 4 * (k : ℤ) - 1 < p 1 := by
  unfold bucket at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> (try simp only [Prod.mk.injEq] at h) <;> omega

lemma bucket_piece {k : ℕ} {p : Fin 3 → ℤ} (h : 0 ≤ (bucket k p).1) :
    p 2 ≤ Ntop k ∧ 0 ≤ p 0 ∧ p 0 ≤ 4 * (k : ℤ) - 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 4 * (k : ℤ) - 1 ∧
    bucket k p = ((ptype (p 0) (p 1) : ℤ), (p 0 - rep1 (p 0) (p 1)) / 4, (p 1 - rep2 (p 0) (p 1)) / 4) := by
  unfold bucket at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4 h5 <;> (try simp only at h) <;>
    first | omega | exact ⟨by omega, by omega, by omega, by omega, by omega, rfl⟩

/-- **lemma 6.** two points of the same bucket are separated from `conv X_k` by one half-space -/
lemma bucket_sep (k : ℕ) (p q : Fin 3 → ℤ) (hp : p ∉ Xk k) (hq : q ∉ Xk k)
    (hpq : bucket k p = bucket k q) :
    ∃ a0 a1 a2 c : ℝ, (∀ x ∈ Xk k, a0 * (x 0 : ℝ) + a1 * x 1 + a2 * x 2 ≤ c) ∧
      c < a0 * (p 0 : ℝ) + a1 * p 1 + a2 * p 2 ∧ c < a0 * (q 0 : ℝ) + a1 * q 1 + a2 * q 2 := by
  by_cases h1 : Ntop k < p 2
  · have hb : bucket k p = (-1, 0, 0) := by simp only [bucket, h1, ↓reduceIte]
    have hq2 := bucket_top (hpq ▸ hb)
    refine ⟨0, 0, 1, (Ntop k : ℝ), ?_, ?_, ?_⟩
    · intro x hx
      have := (mem_Xk' hx).2.2.2.2.2
      have : (x 2 : ℝ) ≤ (Ntop k : ℝ) := by exact_mod_cast this
      linarith
    · have : (Ntop k : ℝ) < (p 2 : ℝ) := by exact_mod_cast h1
      linarith
    · have : (Ntop k : ℝ) < (q 2 : ℝ) := by exact_mod_cast hq2
      linarith
  by_cases h2 : p 0 < 0
  · have hb : bucket k p = (-2, 0, 0) := by simp only [bucket, h1, h2, ↓reduceIte]
    have hq2 := bucket_w0 (hpq ▸ hb)
    refine ⟨-1, 0, 0, 0, ?_, ?_, ?_⟩
    · intro x hx
      have := (mem_Xk' hx).1
      have : (0 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast this
      linarith
    · have : (p 0 : ℝ) < 0 := by exact_mod_cast h2
      linarith
    · have : (q 0 : ℝ) < 0 := by exact_mod_cast hq2
      linarith
  by_cases h3 : 4 * (k : ℤ) - 1 < p 0
  · have hb : bucket k p = (-2, 1, 0) := by simp only [bucket, h1, h2, h3, ↓reduceIte]
    have hq2 := bucket_w1 (hpq ▸ hb)
    refine ⟨1, 0, 0, 4 * (k : ℝ) - 1, ?_, ?_, ?_⟩
    · intro x hx
      have := (mem_Xk' hx).2.1
      have : (x 0 : ℝ) ≤ 4 * (k : ℝ) - 1 := by exact_mod_cast this
      linarith
    · have : 4 * (k : ℝ) - 1 < (p 0 : ℝ) := by exact_mod_cast h3
      linarith
    · have : 4 * (k : ℝ) - 1 < (q 0 : ℝ) := by exact_mod_cast hq2
      linarith
  by_cases h4 : p 1 < 0
  · have hb : bucket k p = (-2, 2, 0) := by simp only [bucket, h1, h2, h3, h4, ↓reduceIte]
    have hq2 := bucket_w2 (hpq ▸ hb)
    refine ⟨0, -1, 0, 0, ?_, ?_, ?_⟩
    · intro x hx
      have := (mem_Xk' hx).2.2.1
      have : (0 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast this
      linarith
    · have : (p 1 : ℝ) < 0 := by exact_mod_cast h4
      linarith
    · have : (q 1 : ℝ) < 0 := by exact_mod_cast hq2
      linarith
  by_cases h5 : 4 * (k : ℤ) - 1 < p 1
  · have hb : bucket k p = (-2, 3, 0) := by
      simp only [bucket, h1, h2, h3, h4, h5, ↓reduceIte]
    have hq2 := bucket_w3 (hpq ▸ hb)
    refine ⟨0, 1, 0, 4 * (k : ℝ) - 1, ?_, ?_, ?_⟩
    · intro x hx
      have := (mem_Xk' hx).2.2.2.1
      have : (x 1 : ℝ) ≤ 4 * (k : ℝ) - 1 := by exact_mod_cast this
      linarith
    · have : 4 * (k : ℝ) - 1 < (p 1 : ℝ) := by exact_mod_cast h5
      linarith
    · have : 4 * (k : ℝ) - 1 < (q 1 : ℝ) := by exact_mod_cast hq2
      linarith
  -- the piece buckets
  have hb : bucket k p = ((ptype (p 0) (p 1) : ℤ), (p 0 - rep1 (p 0) (p 1)) / 4, (p 1 - rep2 (p 0) (p 1)) / 4) := by
    simp only [bucket, h1, h2, h3, h4, h5, ↓reduceIte]
  have hq0 : 0 ≤ (bucket k q).1 := by rw [← hpq, hb]; simp
  obtain ⟨hq2, hq0a, hq0b, hq1a, hq1b, hqb⟩ := bucket_piece hq0
  rw [hb, hqb] at hpq
  simp only [Prod.mk.injEq, Nat.cast_inj] at hpq
  obtain ⟨hτ, hv1, hv2⟩ := hpq
  obtain ⟨α, β, γ, hmin, hpe, hqe⟩ := pair_minorant (p 0) (p 1) (q 0) (q 1) hτ hv1 hv2
  have hp2 : p 2 < phi (p 0) (p 1) := by
    by_contra hc
    apply hp
    rw [mem_Xk, mem_Dset']
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
  have hq2' : q 2 < phi (q 0) (q 1) := by
    by_contra hc
    apply hq
    rw [mem_Xk, mem_Dset']
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
  refine ⟨α, β, -1, -(γ : ℝ), ?_, ?_, ?_⟩
  · intro x hx
    have h5 := (mem_Xk' hx).2.2.2.2.1
    have h' := hmin (x 0) (x 1)
    have : ((α * x 0 + β * x 1 + γ : ℤ) : ℝ) ≤ (x 2 : ℝ) := by exact_mod_cast h'.trans h5
    push_cast at this
    linarith
  · have hz : p 2 + 1 ≤ α * p 0 + β * p 1 + γ := by linarith
    have : ((p 2 + 1 : ℤ) : ℝ) ≤ ((α * p 0 + β * p 1 + γ : ℤ) : ℝ) := by exact_mod_cast hz
    push_cast at this
    linarith
  · have hz : q 2 + 1 ≤ α * q 0 + β * q 1 + γ := by linarith
    have : ((q 2 + 1 : ℤ) : ℝ) ≤ ((α * q 0 + β * q 1 + γ : ℤ) : ℝ) := by exact_mod_cast hz
    push_cast at this
    linarith

/-- **Section 6.** every hiding set of `X_k` has at most `5 + 5 (k+1)^2` points -/
theorem Xk_hiding_upper (k : ℕ) (H : Finset (Fin 3 → ℤ)) (hH : IsHidingSet (Xk k) H) :
    H.card ≤ 5 + 5 * (k + 1) ^ 2 := by
  have hinj : Set.InjOn (bucket k) (H : Set (Fin 3 → ℤ)) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨a0, a1, a2, c, hX, hpx, hpy⟩ := bucket_sep k x y (hH.1 x hx) (hH.1 y hy) hxy
    have hne' := hH.2 x hx y hy hne
    rw [seg3_empty (Xk k) a0 a1 a2 c hX hpx hpy] at hne'
    exact Set.not_nonempty_empty hne'
  calc H.card ≤ (labels k).card :=
        Finset.card_le_card_of_injOn (bucket k) (fun x _ => bucket_mem k x) hinj
    _ ≤ 5 + 5 * (k + 1) ^ 2 := labels_card k

/-! ## Theorem 1 and the answer to Question 21 for d = 3 -/

/-- **Theorem 1 (d = 3).** For `k >= 2`, `X_k` is a finite full-dimensional lattice-convex set,
every relaxation of `X_k` has at least `(4k-8)^2/3` inequalities and every hiding set of `X_k`
has at most `5 + 5(k+1)^2` points. -/
theorem theorem1 (k : ℕ) (hk : 2 ≤ k) :
    LatticeConvex (Xk k) ∧ FullDim (Xk k) ∧
    (∀ (n : ℕ) (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ), IsRelaxation (Xk k) a b →
      (4 * (k : ℤ) - 8) ^ 2 ≤ 3 * n) ∧
    (∀ H : Finset (Fin 3 → ℤ), IsHidingSet (Xk k) H → H.card ≤ 5 + 5 * (k + 1) ^ 2) :=
  ⟨Xk_latticeConvex k, Xk_fullDim k (by omega), fun _ a b h => Xk_rc_lower k hk a b h,
    fun H hH => Xk_hiding_upper k H hH⟩

/-- **Question 21 has a negative answer in dimension 3.** For every `M` there is a finite
full-dimensional lattice-convex `X ⊆ Z^3` such that every relaxation of `X` has at least
`|H| + M` inequalities for every hiding set `H` of `X`; i.e. `rc(X) >= H(X) + M`. -/
theorem q21_negative_d3 (M : ℕ) :
    ∃ X : Finset (Fin 3 → ℤ), LatticeConvex X ∧ FullDim X ∧
      ∀ (n : ℕ) (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ), IsRelaxation X a b →
        ∀ H : Finset (Fin 3 → ℤ), IsHidingSet X H → H.card + M ≤ n := by
  refine ⟨Xk (3 * M + 100), Xk_latticeConvex _, Xk_fullDim _ (by omega), ?_⟩
  intro n a b ha H hH
  have h1 := Xk_rc_lower (3 * M + 100) (by omega) a b ha
  have h2 := Xk_hiding_upper (3 * M + 100) H hH
  have h2' : (H.card : ℤ) ≤ 5 + 5 * (((3 * M + 100 : ℕ) : ℤ) + 1) ^ 2 := by exact_mod_cast h2
  push_cast at h1 h2'
  have h3 : (3 : ℤ) * ((H.card : ℤ) + M) ≤ 3 * n := by nlinarith
  have h4 : ((H.card : ℤ) + M) ≤ n := by linarith
  exact_mod_cast h4

end Q21

#print axioms Q21.theorem1
#print axioms Q21.q21_negative_d3
#print axioms Q21.Xk_latticeConvex
#print axioms Q21.Xk_fullDim
#print axioms Q21.Xk_rc_lower
#print axioms Q21.Xk_hiding_upper
#print axioms Q21.band_card_le
#print axioms Q21.checkAll_eq_true
#print axioms Q21.planesOK_eq_true
#print axioms Q21.coverOK_eq_true
