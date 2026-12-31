/-
Q21Thm2.lean -- manuscript v2 (English draft, 19 Dec 2026), Theorem 1, Section 6, and Corollary 2:

* `theorem1_v2`       : full Theorem 1 for every `k >= 1` with sharp constants `⌈16k^2/3⌉` and `5k^2 + 3k + 5`;
* `theorem1_gap`      : `((k : ℝ)^2 - 9*k - 15)/3 <= rc(X_k) - chi(G(X_k))`;
* `theorem1_k11`      : at `k = 11`, `(11^2 - 9*11 - 15)/3 = 7/3`, `⌈16*11^2/3⌉ = 646`, `chi <= 643`, and `rc - chi >= 3`;
* `theorem1_ratio`    : `∀ ε > 0, ∃ K, ∀ k >= K, 16/15 - ε <= rc(X_k) / chi(G(X_k))`;
* `prismPow`          : iterated `{0, 1}` prism `X_k × {0, 1}^j ⊆ Z^(3 + j)`;
* `corollary2_bounds` : explicit sharp `rc`, `H`, `chi` bounds in every dimension `d = 3 + j >= 3`;
* `corollary2_unbounded` & `question21_negative_v2` : `sup_X (rc(X) - chi(G(X))) = ∞` and negative answer to Question 21 for all `d >= 3`.
-/
module

public import Q21Data
public import Q21Win
public import Q21Core
public import Q21Main
public import Q21Ext
public import Q21Band2
public import Q21Count2
public import Q21HChi

@[expose] public section


namespace Q21

theorem chiN_pos {d : ℕ} (X : Finset (Fin d → ℤ))
    (hcol : ∃ (m : ℕ) (c : (Fin d → ℤ) → Fin m), IsHidingColoring X m c) :
    1 ≤ chiN X := by
  obtain ⟨m0, c0, hc0⟩ := hcol
  have hne : ({m | ∃ c : (Fin d → ℤ) → Fin m, IsHidingColoring X m c} : Set ℕ).Nonempty :=
    ⟨m0, c0, hc0⟩
  obtain ⟨c_min, _⟩ := Nat.sInf_mem hne
  by_contra h0
  have hzero : chiN X = 0 := by omega
  unfold chiN at hzero
  rw [hzero] at c_min
  exact (c_min 0).elim0

/-- **Theorem 1 (manuscript v2).** For every `k >= 1`, `X_k ⊆ Z^3` is finite, lattice-convex, and
full-dimensional, with `rc(X_k) >= ⌈16k^2/3⌉` and `H(X_k) <= chi(G(X_k)) <= 5k^2 + 3k + 5`. -/
theorem theorem1_v2 (k : ℕ) (hk : 1 ≤ k) :
    LatticeConvex (Xk k) ∧ FullDim (Xk k) ∧
    (∀ (n : ℕ) (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ), IsRelaxation (Xk k) a b → 16 * k ^ 2 ≤ 3 * n) ∧
    ⌈(16 * (k : ℝ) ^ 2) / 3⌉ ≤ (rcN (Xk k) : ℤ) ∧
    HN (Xk k) ≤ chiN (Xk k) ∧
    chiN (Xk k) ≤ 5 * k ^ 2 + 3 * k + 5 ∧
    (∃ c : (Fin 3 → ℤ) → Fin (5 * k ^ 2 + 3 * k + 5), IsHidingColoring (Xk k) _ c) := by
  obtain ⟨⟨c, hc⟩, hchi, _, _⟩ := prop11_colouring k
  exact ⟨Xk_latticeConvex k, Xk_fullDim k hk, fun _ a b h => prop9 k a b h,
    prop9_ceil k, HN_le_chiN (Xk_latticeConvex k) ⟨_, c, hc⟩, hchi, ⟨c, hc⟩⟩

theorem theorem1_gap (k : ℕ) :
    ((k : ℝ) ^ 2 - 9 * (k : ℝ) - 15) / 3 ≤ (rcN (Xk k) : ℝ) - (chiN (Xk k) : ℝ) := by
  have hrc : 16 * (k : ℝ) ^ 2 ≤ 3 * (rcN (Xk k) : ℝ) := by exact_mod_cast prop9_rcN k
  have hchi : (chiN (Xk k) : ℝ) ≤ 5 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 5 := by
    exact_mod_cast (prop11_colouring k).2.1
  linarith

theorem theorem1_k11 :
    (((11 : ℝ) ^ 2 - 9 * 11 - 15) / 3 = 7 / 3) ∧
    ⌈(16 * (11 : ℝ) ^ 2) / 3⌉ = 646 ∧
    646 ≤ rcN (Xk 11) ∧
    chiN (Xk 11) ≤ 643 ∧
    (3 : ℤ) ≤ (rcN (Xk 11) : ℤ) - (chiN (Xk 11) : ℤ) := by
  have hformula : ((11 : ℝ) ^ 2 - 9 * 11 - 15) / 3 = 7 / 3 := by norm_num
  have hceil : ⌈(16 * (11 : ℝ) ^ 2) / 3⌉ = 646 := by
    rw [Int.ceil_eq_iff]
    norm_num
  have hrc_nat : 646 ≤ rcN (Xk 11) := by
    have := prop9_rcN 11
    omega
  have hchi11 : chiN (Xk 11) ≤ 643 := by
    have := (prop11_colouring 11).2.1
    omega
  refine ⟨hformula, hceil, hrc_nat, hchi11, by omega⟩

theorem theorem1_ratio :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (16 : ℝ) / 15 - ε ≤ (rcN (Xk k) : ℝ) / (chiN (Xk k) : ℝ) := by
  intro ε hε
  refine ⟨⌈(2 : ℝ) / ε⌉₊ + 1, fun k hk => ?_⟩
  obtain ⟨⟨c, hc⟩, hchi_le, _, _⟩ := prop11_colouring k
  have hchi_pos_nat : 1 ≤ chiN (Xk k) := chiN_pos (Xk k) ⟨_, c, hc⟩
  have hchi_pos : (0 : ℝ) < (chiN (Xk k) : ℝ) := by exact_mod_cast hchi_pos_nat
  have hrc : (16 : ℝ) * (k : ℝ) ^ 2 / 3 ≤ (rcN (Xk k) : ℝ) := by
    have h1 : 16 * (k : ℝ) ^ 2 ≤ 3 * (rcN (Xk k) : ℝ) := by exact_mod_cast prop9_rcN k
    linarith
  have hchi : (chiN (Xk k) : ℝ) ≤ 5 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 5 := by exact_mod_cast hchi_le
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hk_gt : (2 : ℝ) / ε < (k : ℝ) := by
    have h1 : (2 : ℝ) / ε ≤ (⌈(2 : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hεk : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk_gt
  have hden_pos : (0 : ℝ) < 5 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 5 := by positivity
  rw [le_div_iff₀ hchi_pos]
  have hstep1 : ((16 : ℝ) / 15 - ε) * (chiN (Xk k) : ℝ) ≤
      (16 / 15) * (5 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 5) - ε * (chiN (Xk k) : ℝ) := by
    nlinarith
  -- Wait: if 16/15 - ε < 0 (large ε), LHS <= 0 <= rcN! Split on ε >= 16/15 vs ε < 16/15!
  by_cases hbig : (16 : ℝ) / 15 ≤ ε
  · have hnonpos : ((16 : ℝ) / 15 - ε) * (chiN (Xk k) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hchi_pos.le
    have hrc_nn : (0 : ℝ) ≤ (rcN (Xk k) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hbig' : ε < (16 : ℝ) / 15 := lt_of_not_ge hbig
    have hmul : ((16 : ℝ) / 15 - ε) * (chiN (Xk k) : ℝ) ≤
        ((16 : ℝ) / 15 - ε) * (5 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 5) :=
      mul_le_mul_of_nonneg_left hchi (by linarith)
    -- Show (16/15 - ε)*(5k^2 + 3k + 5) <= 16k^2/3:
    -- Expand: (16/3)k^2 + (16/5)k + 16/3 - ε*(5k^2 + 3k + 5) <= (16/3)k^2
    -- iff 16/5 * k + 16/3 <= 5*(ε*k)*k + 3*(ε*k) + 5*ε.
    -- Since ε*k > 2 and k >= 1 and ε > 0:
    -- 5*(ε*k)*k + 3*(ε*k) + 5*ε > 10*k + 6 > (16/5)*k + 16/3!
    have hquad : ((16 : ℝ) / 15 - ε) * (5 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 5) ≤
        (16 : ℝ) * (k : ℝ) ^ 2 / 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hεk.le (show (0 : ℝ) ≤ (k : ℝ) by positivity)]
    linarith

/-- Iterated `{0, 1}` prism `X × {0, 1}^j ⊆ Z^(d + j)`. -/
def prismPow {d : ℕ} (X : Finset (Fin d → ℤ)) : (j : ℕ) → Finset (Fin (d + j) → ℤ)
  | 0 => X
  | j + 1 => prism (prismPow X j)

lemma prismPow_latticeConvex {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : LatticeConvex X) (j : ℕ) :
    LatticeConvex (prismPow X j) := by
  induction j with
  | zero => exact hX
  | succ j ih => exact prism_latticeConvex ih

lemma prismPow_fullDim {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : FullDim X) (j : ℕ) :
    FullDim (prismPow X j) := by
  induction j with
  | zero => exact hX
  | succ j ih => exact prism_fullDim ih

lemma prismPow_has_relaxation {d : ℕ} {X : Finset (Fin d → ℤ)}
    (hex : ∃ (n : ℕ) (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), IsRelaxation X a b) (j : ℕ) :
    ∃ (n : ℕ) (a : Fin n → Fin (d + j) → ℝ) (b : Fin n → ℝ), IsRelaxation (prismPow X j) a b := by
  induction j with
  | zero => exact hex
  | succ j ih =>
    obtain ⟨n, a, b, h⟩ := ih
    obtain ⟨a', b', h'⟩ := relax_lift h
    exact ⟨n + 2, a', b', h'⟩

lemma prismPow_relax_slice {d n : ℕ} {X : Finset (Fin d → ℤ)} :
    ∀ (j : ℕ) {a : Fin n → Fin (d + j) → ℝ} {b : Fin n → ℝ},
      IsRelaxation (prismPow X j) a b →
      ∃ (a0 : Fin n → Fin d → ℝ) (b0 : Fin n → ℝ), IsRelaxation X a0 b0
  | 0, a, b, h => ⟨a, b, h⟩
  | j + 1, _, _, h => prismPow_relax_slice j (relax_slice h)

lemma prismPow_sepColoring {d m : ℕ} {X : Finset (Fin d → ℤ)} (hX : LatticeConvex X)
    (hc : ∃ c : (Fin d → ℤ) → Fin m, IsSepColoring X m c) (j : ℕ) :
    ∃ c' : (Fin (d + j) → ℤ) → Fin (m + 2 * j), IsSepColoring (prismPow X j) (m + 2 * j) c' := by
  induction j with
  | zero => simpa [prismPow] using hc
  | succ j ih =>
    obtain ⟨cj, hcj⟩ := ih
    obtain ⟨c_next, hc_next⟩ := prism_sepColoring (prismPow_latticeConvex hX j) hcj
    have heq : m + 2 * j + 2 = m + 2 * (j + 1) := by omega
    refine ⟨fun p => Fin.cast heq (c_next p), ?_⟩
    intro x y hx hy hxy hcol
    apply hc_next x y hx hy hxy
    exact Fin.cast_injective heq hcol

theorem corollary2_bounds (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    let X := prismPow (Xk k) j
    LatticeConvex X ∧ FullDim X ∧
    rcN (Xk k) ≤ rcN X ∧
    16 * k ^ 2 ≤ 3 * rcN X ∧
    HN X ≤ chiN X ∧
    chiN X ≤ 5 * k ^ 2 + 3 * k + 5 + 2 * j ∧
    ((k : ℝ) ^ 2 - 9 * (k : ℝ) - 15) / 3 - 2 * (j : ℝ) ≤ (rcN X : ℝ) - (chiN X : ℝ) := by
  intro X
  have hlc : LatticeConvex X := prismPow_latticeConvex (Xk_latticeConvex k) j
  have hfd : FullDim X := prismPow_fullDim (Xk_fullDim k hk) j
  have hex : ∃ (n : ℕ) (a : Fin n → Fin (3 + j) → ℝ) (b : Fin n → ℝ), IsRelaxation X a b :=
    prismPow_has_relaxation (Xk_has_relaxation k) j
  obtain ⟨c_sep, hc_sep⟩ := prismPow_sepColoring (Xk_latticeConvex k) (Xk_sepColoring2 k) j
  obtain ⟨_, hchi_le, a_opt, b_opt, hrel_opt⟩ := values_of hc_sep hex
  obtain ⟨a0, b0, hrel0⟩ := prismPow_relax_slice j hrel_opt
  have hrc_le : rcN (Xk k) ≤ rcN X := Nat.sInf_le ⟨a0, b0, hrel0⟩
  have h16 : 16 * k ^ 2 ≤ 3 * rcN X := (prop9_rcN k).trans (Nat.mul_le_mul_left 3 hrc_le)
  have hH_chi : HN X ≤ chiN X := HN_le_chiN hlc ⟨_, c_sep, hc_sep.hiding⟩
  have hrc_real : 16 * (k : ℝ) ^ 2 ≤ 3 * (rcN X : ℝ) := by exact_mod_cast h16
  have hchi_real : (chiN X : ℝ) ≤ 5 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 5 + 2 * (j : ℝ) := by
    exact_mod_cast hchi_le
  refine ⟨hlc, hfd, hrc_le, h16, hH_chi, hchi_le, by linarith⟩

/-- **Corollary 2 (manuscript v2).** For every `d >= 3`, `rc(X) - chi(G(X))` is not bounded above
over finite full-dimensional lattice-convex subsets `X ⊆ Z^d`. -/
theorem corollary2_unbounded (d : ℕ) (hd : 3 ≤ d) :
    ¬ BddAbove {r : ℤ | ∃ X : Finset (Fin d → ℤ),
      LatticeConvex X ∧ FullDim X ∧ r = (rcN X : ℤ) - (chiN X : ℤ)} := by
  intro ⟨M, hM⟩
  let Mnat : ℕ := Int.toNat (max M 0) + 1
  obtain ⟨X, hlc, hfd, ⟨a, b, hab⟩, _, hchiM⟩ := q21_negative_values d hd Mnat
  have hmem : ((rcN X : ℤ) - (chiN X : ℤ)) ∈
      {r : ℤ | ∃ X : Finset (Fin d → ℤ),
        LatticeConvex X ∧ FullDim X ∧ r = (rcN X : ℤ) - (chiN X : ℤ)} :=
    ⟨X, hlc, hfd, rfl⟩
  have hle := hM hmem
  omega

/-- **Negative Answer to AHS Question 21 (manuscript v2).** For every `d >= 3`, there is no
additive constant `h` such that `rc(X) <= H(X) + h` for all finite full-dimensional
lattice-convex `X ⊆ Z^d`. -/
theorem question21_negative_v2 (d : ℕ) (hd : 3 ≤ d) :
    ¬ ∃ h : ℕ, ∀ X : Finset (Fin d → ℤ), LatticeConvex X → FullDim X → rcN X ≤ HN X + h := by
  rintro ⟨h, hh⟩
  obtain ⟨X, hlc, hfd, _, hHM, _⟩ := q21_negative_values d hd (h + 1)
  have := hh X hlc hfd
  omega

end Q21

#print axioms Q21.theorem1_v2
#print axioms Q21.theorem1_gap
#print axioms Q21.theorem1_k11
#print axioms Q21.theorem1_ratio
#print axioms Q21.corollary2_bounds
#print axioms Q21.corollary2_unbounded
#print axioms Q21.question21_negative_v2
