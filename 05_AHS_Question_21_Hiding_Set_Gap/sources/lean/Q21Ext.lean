/-
Q21Ext.lean -- extensions of Q21Main (manuscript v1.2, sections 7 and 12):

* `rcN`, `HN`, `chiN` : rc(X), H(X) and chi(G(X)) as natural numbers (inf / sup), so that the
  answer to Question 21 can be stated literally as `HN X + M <= rcN X`;
* an explicit relaxation of `X_k` (so `rcN (Xk k)` is attained);
* Theorem 2: the buckets of section 6 colour the hiding graph `G(X_k)` with `5 + 5(k+1)^2` colours;
* Lemma 7 (prism `X × {0,1}`) and Corollaries 8 and 9: the statements hold for every `d >= 3`.
-/
module

public import Mathlib
public import Q21Data
public import Q21Core
public import Q21Main

@[expose] public section


namespace Q21

/-! ## observers, the hiding graph and its colourings (paper, lines 212-215 and 480-500) -/

/-- `z` is an observer of `X`: `z ∉ X` and `conv(X ∪ {z}) ∩ Z^d = X ∪ {z}` -/
def IsObserver {d : ℕ} (X : Finset (Fin d → ℤ)) (z : Fin d → ℤ) : Prop :=
  z ∉ X ∧ ∀ p : Fin d → ℤ,
    emb p ∈ convexHull ℝ (emb '' ((insert z X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) → p ∈ insert z X

/-- `c` is a proper colouring with `m` colours of the hiding graph `G(X)`: the vertices are the
observers of `X`, and distinct `x, y` are adjacent iff `[x, y] ∩ conv(X) ≠ ∅` -/
def IsHidingColoring {d : ℕ} (X : Finset (Fin d → ℤ)) (m : ℕ) (c : (Fin d → ℤ) → Fin m) : Prop :=
  ∀ x y, IsObserver X x → IsObserver X y → x ≠ y →
    (segment ℝ (emb x) (emb y) ∩ convexHull ℝ (emb '' (X : Set (Fin d → ℤ)))).Nonempty → c x ≠ c y

/-- `rc(X)`: the least number of inequalities of a relaxation of `X` -/
noncomputable def rcN {d : ℕ} (X : Finset (Fin d → ℤ)) : ℕ :=
  sInf {n | ∃ (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), IsRelaxation X a b}

/-- `H(X)`: the largest size of a hiding set of `X` -/
noncomputable def HN {d : ℕ} (X : Finset (Fin d → ℤ)) : ℕ :=
  sSup {m | ∃ H : Finset (Fin d → ℤ), IsHidingSet X H ∧ H.card = m}

/-- `chi(G(X))`: the chromatic number of the hiding graph -/
noncomputable def chiN {d : ℕ} (X : Finset (Fin d → ℤ)) : ℕ :=
  sInf {m | ∃ c : (Fin d → ℤ) → Fin m, IsHidingColoring X m c}

/-- a colouring of all lattice points in which two distinct points outside `X` with the same colour
are always jointly separable from `conv(X)` -/
def IsSepColoring {d : ℕ} (X : Finset (Fin d → ℤ)) (m : ℕ) (c : (Fin d → ℤ) → Fin m) : Prop :=
  ∀ x y, x ∉ X → y ∉ X → x ≠ y → c x = c y →
    segment ℝ (emb x) (emb y) ∩ convexHull ℝ (emb '' (X : Set (Fin d → ℤ))) = ∅

lemma IsSepColoring.hiding {d m : ℕ} {X : Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → Fin m}
    (h : IsSepColoring X m c) : IsHidingColoring X m c := by
  intro x y hx hy hxy hne heq
  rw [h x y hx.1 hy.1 hxy heq] at hne
  exact Set.not_nonempty_empty hne

lemma IsSepColoring.card_le {d m : ℕ} {X : Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → Fin m}
    (h : IsSepColoring X m c) {H : Finset (Fin d → ℤ)} (hH : IsHidingSet X H) : H.card ≤ m := by
  have hinj : Set.InjOn c (H : Set (Fin d → ℤ)) := by
    intro x hx y hy hxy
    by_contra hne
    have := hH.2 x hx y hy hne
    rw [h x y (hH.1 x hx) (hH.1 y hy) hne hxy] at this
    exact Set.not_nonempty_empty this
  calc H.card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card_of_injOn c (fun x _ => Finset.mem_univ _) hinj
    _ = m := Finset.card_fin m

lemma isHidingSet_empty {d : ℕ} (X : Finset (Fin d → ℤ)) : IsHidingSet X ∅ :=
  ⟨fun h hh => absurd hh (Finset.notMem_empty h), fun x hx => absurd hx (Finset.notMem_empty x)⟩

/-- from a relaxation with `n` inequalities and a separating colouring with `m` colours:
`H(X) <= m`, `chi(G(X)) <= m` and `rc(X)` is attained -/
lemma values_of {d m : ℕ} {X : Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → Fin m}
    (hc : IsSepColoring X m c) (hex : ∃ (n : ℕ) (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), IsRelaxation X a b) :
    HN X ≤ m ∧ chiN X ≤ m ∧ ∃ (a : Fin (rcN X) → Fin d → ℝ) (b : Fin (rcN X) → ℝ), IsRelaxation X a b := by
  refine ⟨?_, ?_, ?_⟩
  · apply csSup_le (show ({m | ∃ H : Finset (Fin d → ℤ), IsHidingSet X H ∧ H.card = m} : Set ℕ).Nonempty
      from ⟨0, ∅, isHidingSet_empty X, rfl⟩)
    rintro x ⟨H, hH, rfl⟩
    exact hc.card_le hH
  · exact Nat.sInf_le ⟨c, hc.hiding⟩
  · obtain ⟨n, a, b, h⟩ := hex
    have hne : ({n | ∃ (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), IsRelaxation X a b} : Set ℕ).Nonempty :=
      ⟨n, a, b, h⟩
    exact Nat.sInf_mem hne

/-- Kaibel--Weltge (paper, display (eqn:hiding-set-bound)): `|H| <= n` for every hiding set `H` and
every relaxation with `n` inequalities -- a sanity check that the definitions fit together -/
theorem hiding_le_relax {d n : ℕ} {X : Finset (Fin d → ℤ)} {a : Fin n → Fin d → ℝ} {b : Fin n → ℝ}
    (hab : IsRelaxation X a b) {H : Finset (Fin d → ℤ)} (hH : IsHidingSet X H) : H.card ≤ n := by
  classical
  have hcut : ∀ h ∈ H, ∃ i, b i < ∑ j, a i j * (h j : ℝ) := by
    intro h hh
    have hn := hH.1 h hh
    rw [hab] at hn
    obtain ⟨i, hi⟩ := not_forall.1 hn
    exact ⟨i, not_le.1 hi⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hE : H = ∅ := by
      ext h
      simp only [Finset.notMem_empty, iff_false]
      intro hh
      obtain ⟨i, -⟩ := hcut h hh
      exact i.elim0
    rw [hE, Finset.card_empty]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    choose! f hf using hcut
    have hinj : Set.InjOn f (H : Set (Fin d → ℤ)) := by
      intro x hx y hy hxy
      by_contra hne
      have hseg := hH.2 x hx y hy hne
      have hX : ∀ z ∈ emb '' (X : Set (Fin d → ℤ)), ∑ j, a (f x) j * z j ≤ b (f x) := by
        rintro _ ⟨p, hp, rfl⟩
        exact (hab p).1 hp (f x)
      have hy' : b (f x) < ∑ j, a (f x) j * emb y j := by
        rw [hxy]; exact hf y hy
      rw [seg_hull_empty (p := emb x) (q := emb y) _ (a (f x)) (b (f x)) hX (hf x hx) hy'] at hseg
      exact Set.not_nonempty_empty hseg
    calc H.card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card_of_injOn f (fun x _ => Finset.mem_univ _) hinj
      _ = n := Finset.card_fin n

/-! ## X_k: an explicit relaxation, and the bucket colouring (Theorem 2) -/

/-- `X_k` has a relaxation (with `|D| + 5` inequalities), so `rcN (Xk k)` is attained -/
theorem Xk_has_relaxation (k : ℕ) :
    ∃ (n : ℕ) (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ), IsRelaxation (Xk k) a b := by
  classical
  have hex : ∀ w : ℤ × ℤ, ∃ m : ℤ × ℤ × ℤ, (∀ u v, m.1 * u + m.2.1 * v + m.2.2 ≤ phi u v) ∧
      m.1 * w.1 + m.2.1 * w.2 + m.2.2 = phi w.1 w.2 := by
    intro w
    obtain ⟨α, β, γ, h1, h2, -⟩ := pair_minorant w.1 w.2 w.1 w.2 rfl rfl rfl
    exact ⟨(α, β, γ), h1, h2⟩
  choose mm hmm using hex
  let e := (Dset k).equivFin
  let A : Fin (Dset k).card → Fin 3 → ℝ := fun j =>
    ![((mm (e.symm j).1).1 : ℝ), ((mm (e.symm j).1).2.1 : ℝ), -1]
  let B : Fin (Dset k).card → ℝ := fun j => -((mm (e.symm j).1).2.2 : ℝ)
  let A5 : Fin 5 → Fin 3 → ℝ := ![![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, 1]]
  let B5 : Fin 5 → ℝ := ![0, 4 * (k : ℝ) - 1, 0, 4 * (k : ℝ) - 1, (Ntop k : ℝ)]
  refine ⟨(Dset k).card + 5, Fin.append A A5, Fin.append B B5, ?_⟩
  intro p
  constructor
  · intro hp i
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_Xk' hp
    have c1 : (0 : ℝ) ≤ p 0 := by exact_mod_cast h1
    have c2 : (p 0 : ℝ) ≤ 4 * (k : ℝ) - 1 := by exact_mod_cast h2
    have c3 : (0 : ℝ) ≤ p 1 := by exact_mod_cast h3
    have c4 : (p 1 : ℝ) ≤ 4 * (k : ℝ) - 1 := by exact_mod_cast h4
    have c6 : (p 2 : ℝ) ≤ (Ntop k : ℝ) := by exact_mod_cast h6
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      have hm := (hmm (e.symm j).1).1 (p 0) (p 1)
      have : (((mm (e.symm j).1).1 * p 0 + (mm (e.symm j).1).2.1 * p 1 + (mm (e.symm j).1).2.2 : ℤ) : ℝ)
          ≤ (p 2 : ℝ) := by exact_mod_cast hm.trans h5
      push_cast at this
      simp only [A, B, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
    · rw [Fin.append_right, Fin.append_right]
      fin_cases j <;> simp [A5, B5, Fin.sum_univ_three] <;> linarith
  · intro h
    have hb : ∀ j : Fin 5, ∑ l, A5 j l * (p l : ℝ) ≤ B5 j := fun j => by
      have := h (Fin.natAdd _ j)
      rwa [Fin.append_right, Fin.append_right] at this
    have c1 := hb 0
    have c2 := hb 1
    have c3 := hb 2
    have c4 := hb 3
    have c5 := hb 4
    simp [A5, B5, Fin.sum_univ_three] at c1 c2 c3 c4 c5
    have i1 : 0 ≤ p 0 := c1
    have i2 : p 0 ≤ 4 * (k : ℤ) - 1 := by
      have : (p 0 : ℝ) ≤ 4 * (k : ℝ) - 1 := by linarith
      exact_mod_cast this
    have i3 : 0 ≤ p 1 := c3
    have i4 : p 1 ≤ 4 * (k : ℤ) - 1 := by
      have : (p 1 : ℝ) ≤ 4 * (k : ℝ) - 1 := by linarith
      exact_mod_cast this
    have i5 : p 2 ≤ Ntop k := c5
    have hw : (p 0, p 1) ∈ Dset k := mem_Dset'.2 ⟨i1, i2, i3, i4⟩
    have hj := h (Fin.castAdd 5 (e ⟨(p 0, p 1), hw⟩))
    rw [Fin.append_left, Fin.append_left] at hj
    simp only [A, B, Equiv.symm_apply_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hj
    have hm := (hmm (p 0, p 1)).2
    have hm' : (((mm (p 0, p 1)).1 * p 0 + (mm (p 0, p 1)).2.1 * p 1 + (mm (p 0, p 1)).2.2 : ℤ) : ℝ)
        = (phi (p 0) (p 1) : ℝ) := by exact_mod_cast hm
    push_cast at hm'
    have i6 : phi (p 0) (p 1) ≤ p 2 := by
      have : (phi (p 0) (p 1) : ℝ) ≤ (p 2 : ℝ) := by linarith
      exact_mod_cast this
    rw [mem_Xk, mem_Dset']
    exact ⟨⟨i1, i2, i3, i4⟩, i6, i5⟩

/-- the buckets of section 6 give a separating colouring of `Z^3 \ X_k` with `5 + 5(k+1)^2` colours -/
theorem Xk_sepColoring (k : ℕ) : ∃ c : (Fin 3 → ℤ) → Fin (5 + 5 * (k + 1) ^ 2), IsSepColoring (Xk k) _ c := by
  classical
  let e := (labels k).equivFin
  let f : (ℤ × ℤ × ℤ) → Fin (5 + 5 * (k + 1) ^ 2) := fun x =>
    if hx : x ∈ labels k then Fin.castLE (labels_card k) (e ⟨x, hx⟩) else ⟨0, by positivity⟩
  have hf : ∀ x ∈ labels k, ∀ y ∈ labels k, f x = f y → x = y := by
    intro x hx y hy hxy
    simp only [f, hx, hy, ↓reduceDIte] at hxy
    have h1 := Fin.castLE_injective (labels_card k) hxy
    have h2 := e.injective h1
    exact congrArg Subtype.val h2
  refine ⟨fun p => f (bucket k p), ?_⟩
  intro x y hx hy _ hc
  have hb := hf _ (bucket_mem k x) _ (bucket_mem k y) hc
  obtain ⟨a0, a1, a2, c, hX, hpx, hpy⟩ := bucket_sep k x y hx hy hb
  exact seg3_empty (Xk k) a0 a1 a2 c hX hpx hpy

/-- **Theorem 2 (d = 3).** For `k >= 2` the hiding graph `G(X_k)` has a proper colouring with
`5 + 5(k+1)^2` colours, while every relaxation of `X_k` has at least `(4k-8)^2/3` inequalities. -/
theorem theorem2 (k : ℕ) (hk : 2 ≤ k) :
    (∃ c : (Fin 3 → ℤ) → Fin (5 + 5 * (k + 1) ^ 2), IsHidingColoring (Xk k) _ c) ∧
    (∀ (n : ℕ) (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ), IsRelaxation (Xk k) a b →
      (4 * (k : ℤ) - 8) ^ 2 ≤ 3 * n) := by
  obtain ⟨c, hc⟩ := Xk_sepColoring k
  exact ⟨⟨c, hc.hiding⟩, fun _ a b h => Xk_rc_lower k hk a b h⟩

/-- **Theorem 1, difference form, for every `k >= 1`** (manuscript section 7):
`3 (n - |H|) >= k^2 - 94k + 34` for every relaxation (`n` inequalities) and every hiding set `H` of
`X_k`. For `k = 1` this uses only Kaibel--Weltge `|H| <= n`, because Proposition 5 fails at `k = 1`. -/
theorem theorem1_diff (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (a : Fin n → Fin 3 → ℝ) (b : Fin n → ℝ)
    (hab : IsRelaxation (Xk k) a b) (H : Finset (Fin 3 → ℤ)) (hH : IsHidingSet (Xk k) H) :
    (k : ℤ) ^ 2 - 94 * k + 34 ≤ 3 * ((n : ℤ) - H.card) := by
  have h0 := hiding_le_relax hab hH
  have h0' : (H.card : ℤ) ≤ n := by exact_mod_cast h0
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    push_cast
    linarith
  · have h1 := Xk_rc_lower k hk2 a b hab
    have h2 := Xk_hiding_upper k H hH
    have h2' : (H.card : ℤ) ≤ 5 + 5 * ((k : ℤ) + 1) ^ 2 := by exact_mod_cast h2
    nlinarith

/-! ## Lemma 7: the prism `X × {0,1}` -/

/-- `X × {0,1} ⊆ Z^(d+1)` (new coordinate last) -/
def prism {d : ℕ} (X : Finset (Fin d → ℤ)) : Finset (Fin (d + 1) → ℤ) :=
  (X ×ˢ ({0, 1} : Finset ℤ)).image fun pt => Fin.snoc (α := fun _ => ℤ) pt.1 pt.2

lemma mem_prism {d : ℕ} {X : Finset (Fin d → ℤ)} {p : Fin (d + 1) → ℤ} :
    p ∈ prism X ↔ Fin.init p ∈ X ∧ (p (Fin.last d) = 0 ∨ p (Fin.last d) = 1) := by
  constructor
  · intro h
    simp only [prism, Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := h
    simp only [Fin.init_snoc, Fin.snoc_last]
    exact ⟨hx, ht⟩
  · rintro ⟨h1, h2⟩
    simp only [prism, Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨(Fin.init p, p (Fin.last d)), ⟨h1, h2⟩, Fin.snoc_init_self p⟩

/-- forgetting the last coordinate -/
def projL (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.funLeft ℝ ℝ Fin.castSucc

lemma projL_emb {d : ℕ} (p : Fin (d + 1) → ℤ) : projL d (emb p) = emb (Fin.init p) := rfl

lemma proj_image {d : ℕ} (X : Finset (Fin d → ℤ)) :
    projL d '' (emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ))) ⊆
      emb '' (X : Set (Fin d → ℤ)) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact ⟨Fin.init p, (mem_prism.1 hp).1, rfl⟩

lemma proj_hull {d : ℕ} (X : Finset (Fin d → ℤ)) {z : Fin (d + 1) → ℝ}
    (hz : z ∈ convexHull ℝ (emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ)))) :
    projL d z ∈ convexHull ℝ (emb '' (X : Set (Fin d → ℤ))) := by
  have h : projL d z ∈ projL d '' convexHull ℝ
      (emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ))) := ⟨z, hz, rfl⟩
  rw [LinearMap.image_convexHull] at h
  exact convexHull_mono (proj_image X) h

lemma proj_segment {d : ℕ} {x y z : Fin (d + 1) → ℝ} (hz : z ∈ segment ℝ x y) :
    projL d z ∈ segment ℝ (projL d x) (projL d y) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  exact ⟨s, t, hs, ht, hst, by simp only [map_add, map_smul]⟩

lemma last_hull {d : ℕ} (X : Finset (Fin d → ℤ)) {z : Fin (d + 1) → ℝ}
    (hz : z ∈ convexHull ℝ (emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ)))) :
    0 ≤ z (Fin.last d) ∧ z (Fin.last d) ≤ 1 := by
  have hS : emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ)) ⊆
      {w : Fin (d + 1) → ℝ | 0 ≤ w (Fin.last d) ∧ w (Fin.last d) ≤ 1} := by
    rintro _ ⟨p, hp, rfl⟩
    rcases (mem_prism.1 hp).2 with h | h
    · show (0 : ℝ) ≤ (p (Fin.last d) : ℝ) ∧ (p (Fin.last d) : ℝ) ≤ 1
      rw [h]; norm_num
    · show (0 : ℝ) ≤ (p (Fin.last d) : ℝ) ∧ (p (Fin.last d) : ℝ) ≤ 1
      rw [h]; norm_num
  have hconv : Convex ℝ {w : Fin (d + 1) → ℝ | 0 ≤ w (Fin.last d) ∧ w (Fin.last d) ≤ 1} := by
    have h1 : Convex ℝ {w : Fin (d + 1) → ℝ | (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.last d)) w ≤ 1} :=
      convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.last d)).isLinear 1
    have h0 : Convex ℝ {w : Fin (d + 1) → ℝ | 0 ≤ (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.last d)) w} :=
      convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.last d)).isLinear 0
    exact h0.inter h1
  exact convexHull_min hS hconv hz

/-- Lemma 7, part 1: the prism of a lattice-convex set is lattice-convex -/
theorem prism_latticeConvex {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : LatticeConvex X) :
    LatticeConvex (prism X) := by
  intro p hp
  rw [mem_prism]
  have h := proj_hull X hp
  rw [projL_emb] at h
  refine ⟨hX _ h, ?_⟩
  have h0 : (0 : ℝ) ≤ (p (Fin.last d) : ℝ) := (last_hull X hp).1
  have h1 : (p (Fin.last d) : ℝ) ≤ 1 := (last_hull X hp).2
  have h0' : (0 : ℤ) ≤ p (Fin.last d) := by exact_mod_cast h0
  have h1' : p (Fin.last d) ≤ 1 := by exact_mod_cast h1
  omega

/-- `v ↦ (v, 0)` -/
def incL (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun v := Fin.snoc (α := fun _ => ℝ) v 0
  map_add' u v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' r v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- Lemma 7, part 2: the prism of a full-dimensional set is full-dimensional -/
theorem prism_fullDim {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : FullDim X) : FullDim (prism X) := by
  classical
  unfold FullDim at hX ⊢
  have hSne : (emb '' (X : Set (Fin d → ℤ))).Nonempty := by
    have : ((affineSpan ℝ (emb '' (X : Set (Fin d → ℤ))) : AffineSubspace ℝ (Fin d → ℝ)) :
        Set (Fin d → ℝ)).Nonempty := by
      rw [hX]; exact ⟨0, AffineSubspace.mem_top ℝ _ 0⟩
    exact (affineSpan_nonempty ℝ).1 this
  obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hSne
  have hx0 : (Fin.snoc (α := fun _ => ℤ) x 0) ∈ prism X :=
    mem_prism.2 ⟨by simpa using hx, Or.inl (by simp)⟩
  have hx1 : (Fin.snoc (α := fun _ => ℤ) x 1) ∈ prism X :=
    mem_prism.2 ⟨by simpa using hx, Or.inr (by simp)⟩
  have hne : (emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ))).Nonempty :=
    ⟨_, Set.mem_image_of_mem emb (Finset.mem_coe.2 hx0)⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne]
  have hV : vectorSpan ℝ (emb '' (X : Set (Fin d → ℤ))) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
      ⟨_, Set.mem_image_of_mem emb (Finset.mem_coe.2 hx)⟩).1 hX
  have himg : (incL d) '' (emb '' (X : Set (Fin d → ℤ))) ⊆
      emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ)) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨Fin.snoc (α := fun _ => ℤ) y 0, mem_prism.2 ⟨by simpa using hy, Or.inl (by simp)⟩, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [emb, incL]
  have hmap : (vectorSpan ℝ (emb '' (X : Set (Fin d → ℤ)))).map (incL d) ≤
      vectorSpan ℝ (emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ))) := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.1 hv
    rw [Set.mem_vsub]
    exact ⟨incL d a, himg ⟨a, ha, rfl⟩, incL d b, himg ⟨b, hb, rfl⟩, by simp only [vsub_eq_sub, map_sub]⟩
  have hlast : (Fin.snoc (α := fun _ => ℝ) 0 1) ∈
      vectorSpan ℝ (emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ))) := by
    have h := vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem emb (Finset.mem_coe.2 hx1))
      (Set.mem_image_of_mem emb (Finset.mem_coe.2 hx0))
    convert h using 1
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [emb]
  rw [Submodule.eq_top_iff']
  intro u
  have hu : u = incL d (Fin.init u) + u (Fin.last d) • (Fin.snoc (α := fun _ => ℝ) 0 1) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [incL, Fin.init]
  rw [hu]
  refine add_mem (hmap ⟨Fin.init u, ?_, rfl⟩) (Submodule.smul_mem _ _ hlast)
  rw [hV]; exact Submodule.mem_top

/-- Lemma 7, part 3 (slicing at `t = 0`): a relaxation of the prism gives one of `X` with the same
number of inequalities, hence `rc(X × {0,1}) >= rc(X)` -/
lemma relax_slice {d n : ℕ} {X : Finset (Fin d → ℤ)} {a : Fin n → Fin (d + 1) → ℝ} {b : Fin n → ℝ}
    (h : IsRelaxation (prism X) a b) : IsRelaxation X (fun i => Fin.init (a i)) b := by
  intro p
  have hp := h (Fin.snoc (α := fun _ => ℤ) p 0)
  have hmem : Fin.snoc (α := fun _ => ℤ) p 0 ∈ prism X ↔ p ∈ X := by
    rw [mem_prism]; simp
  rw [hmem] at hp
  rw [hp]
  apply forall_congr'
  intro i
  rw [Fin.sum_univ_castSucc]
  simp [Fin.init]

/-- the prism has a relaxation if `X` has one -/
lemma relax_lift {d n : ℕ} {X : Finset (Fin d → ℤ)} {a : Fin n → Fin d → ℝ} {b : Fin n → ℝ}
    (h : IsRelaxation X a b) :
    ∃ (a' : Fin (n + 2) → Fin (d + 1) → ℝ) (b' : Fin (n + 2) → ℝ), IsRelaxation (prism X) a' b' := by
  refine ⟨Fin.append (fun i => Fin.snoc (α := fun _ => ℝ) (a i) 0)
      ![Fin.snoc (α := fun _ => ℝ) 0 (-1), Fin.snoc (α := fun _ => ℝ) 0 1],
    Fin.append b ![0, 1], ?_⟩
  intro p
  have hsum : ∀ i, ∑ j, Fin.snoc (α := fun _ => ℝ) (a i) 0 j * (p j : ℝ) =
      ∑ j, a i j * (Fin.init p j : ℝ) := by
    intro i
    rw [Fin.sum_univ_castSucc]
    simp [Fin.init]
  have hs1 : ∑ j, Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) (-1) j * (p j : ℝ) = -(p (Fin.last d) : ℝ) := by
    rw [Fin.sum_univ_castSucc]; simp
  have hs2 : ∑ j, Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) 1 j * (p j : ℝ) = (p (Fin.last d) : ℝ) := by
    rw [Fin.sum_univ_castSucc]; simp
  rw [mem_prism, h]
  constructor
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, hsum]
      exact h1 j
    · rw [Fin.append_right, Fin.append_right]
      have h2' : (p (Fin.last d) : ℝ) = 0 ∨ (p (Fin.last d) : ℝ) = 1 := by
        rcases h2 with h2 | h2 <;> [left; right] <;> simp [h2]
      fin_cases j
      · show ∑ j, Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) (-1) j * (p j : ℝ) ≤ 0
        rw [hs1]; rcases h2' with h2' | h2' <;> linarith
      · show ∑ j, Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) 1 j * (p j : ℝ) ≤ 1
        rw [hs2]; rcases h2' with h2' | h2' <;> linarith
  · intro h'
    refine ⟨fun i => ?_, ?_⟩
    · have := h' (Fin.castAdd 2 i)
      rwa [Fin.append_left, Fin.append_left, hsum] at this
    · have e1 := h' (Fin.natAdd n 0)
      have e2 := h' (Fin.natAdd n 1)
      rw [Fin.append_right, Fin.append_right] at e1 e2
      have e1' : ∑ j, Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) (-1) j * (p j : ℝ) ≤ 0 := e1
      have e2' : ∑ j, Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) 1 j * (p j : ℝ) ≤ 1 := e2
      rw [hs1] at e1'
      rw [hs2] at e2'
      have i1 : (0 : ℤ) ≤ p (Fin.last d) := by
        have : (0 : ℝ) ≤ (p (Fin.last d) : ℝ) := by linarith
        exact_mod_cast this
      have i2 : p (Fin.last d) ≤ 1 := by exact_mod_cast e2'
      omega

/-- Lemma 7, part 4 (colouring version, manuscript section 12): a separating colouring of
`Z^d \ X` with `m` colours gives one of `Z^(d+1) \ (X × {0,1})` with `m + 2` colours -/
theorem prism_sepColoring {d m : ℕ} {X : Finset (Fin d → ℤ)} (hX : LatticeConvex X)
    {c : (Fin d → ℤ) → Fin m} (hc : IsSepColoring X m c) :
    ∃ c' : (Fin (d + 1) → ℤ) → Fin (m + 2), IsSepColoring (prism X) (m + 2) c' := by
  classical
  let c' : (Fin (d + 1) → ℤ) → Fin (m + 2) := fun p =>
    if p (Fin.last d) < 0 then ⟨m, by omega⟩
    else if 1 < p (Fin.last d) then ⟨m + 1, by omega⟩
    else ⟨(c (Fin.init p)).val, by have := (c (Fin.init p)).isLt; omega⟩
  refine ⟨c', ?_⟩
  intro x y hx hy hxy hcxy
  -- the half-space of the last coordinate
  have hlast : ∀ (s : ℝ) (r : ℝ), (∀ t : ℤ, (t = 0 ∨ t = 1) → s * t ≤ r) →
      r < s * x (Fin.last d) → r < s * y (Fin.last d) →
      segment ℝ (emb x) (emb y) ∩ convexHull ℝ
        (emb '' ((prism X : Finset (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ))) = ∅ := by
    intro s r hr hxr hyr
    have hsum : ∀ q : Fin (d + 1) → ℝ, ∑ i, Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) s i * q i = s * q (Fin.last d) := by
      intro q; rw [Fin.sum_univ_castSucc]; simp
    apply seg_hull_empty _ (Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) s) r
    · rintro _ ⟨p, hp, rfl⟩
      rw [hsum]
      exact hr _ (mem_prism.1 hp).2
    · rw [hsum]; exact hxr
    · rw [hsum]; exact hyr
  by_cases h1 : x (Fin.last d) < 0
  · have hy1 : y (Fin.last d) < 0 := by
      simp only [c', h1, ↓reduceIte] at hcxy
      by_contra hy1
      simp only [hy1, ↓reduceIte] at hcxy
      split_ifs at hcxy with hy2
      · simp only [Fin.mk.injEq] at hcxy; omega
      · simp only [Fin.mk.injEq] at hcxy; have := (c (Fin.init y)).isLt; omega
    apply hlast (-1) 0
    · rintro t (rfl | rfl) <;> norm_num
    · have : (x (Fin.last d) : ℝ) < 0 := by exact_mod_cast h1
      linarith
    · have : (y (Fin.last d) : ℝ) < 0 := by exact_mod_cast hy1
      linarith
  by_cases h2 : 1 < x (Fin.last d)
  · have hy2 : 1 < y (Fin.last d) := by
      simp only [c', h1, h2, ↓reduceIte] at hcxy
      by_contra hy2
      simp only [hy2, ↓reduceIte] at hcxy
      split_ifs at hcxy with hy1
      · simp only [Fin.mk.injEq] at hcxy; omega
      · simp only [Fin.mk.injEq] at hcxy; have := (c (Fin.init y)).isLt; omega
    apply hlast 1 1
    · rintro t (rfl | rfl) <;> norm_num
    · have : (1 : ℝ) < (x (Fin.last d) : ℝ) := by exact_mod_cast h2
      linarith
    · have : (1 : ℝ) < (y (Fin.last d) : ℝ) := by exact_mod_cast hy2
      linarith
  -- both points lie in the layers t ∈ {0, 1}
  have hy1 : ¬ y (Fin.last d) < 0 := by
    intro hy1
    simp only [c', h1, h2, hy1, ↓reduceIte] at hcxy
    simp only [Fin.mk.injEq] at hcxy; have := (c (Fin.init x)).isLt; omega
  have hy2 : ¬ 1 < y (Fin.last d) := by
    intro hy2
    simp only [c', h1, h2, hy1, hy2, ↓reduceIte] at hcxy
    simp only [Fin.mk.injEq] at hcxy; have := (c (Fin.init x)).isLt; omega
  have hcc : c (Fin.init x) = c (Fin.init y) := by
    simp only [c', h1, h2, hy1, hy2, ↓reduceIte, Fin.mk.injEq] at hcxy
    exact Fin.ext hcxy
  have hxX : Fin.init x ∉ X := fun h => hx (mem_prism.2 ⟨h, by omega⟩)
  have hyX : Fin.init y ∉ X := fun h => hy (mem_prism.2 ⟨h, by omega⟩)
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hzs hzc
  have hps := proj_segment (d := d) hzs
  rw [projL_emb, projL_emb] at hps
  have hpc := proj_hull X hzc
  by_cases hxy' : Fin.init x = Fin.init y
  · rw [hxy', segment_same] at hps
    rw [Set.mem_singleton_iff] at hps
    rw [hps] at hpc
    exact hyX (hX _ hpc)
  · have := hc _ _ hxX hyX hxy' hcc
    have hmem : projL d z ∈ segment ℝ (emb (Fin.init x)) (emb (Fin.init y)) ∩
        convexHull ℝ (emb '' (X : Set (Fin d → ℤ))) := ⟨hps, hpc⟩
    rw [this] at hmem
    exact hmem

/-! ## Corollaries 8 and 9: every dimension d >= 3 -/

/-- the common core of Corollaries 8 and 9: for every `d >= 3` and `M` there is a finite
full-dimensional lattice-convex `X ⊆ Z^d` with a relaxation and a separating colouring with `m`
colours, such that every relaxation has at least `m + M` inequalities -/
theorem core_all_d (d : ℕ) (hd : 3 ≤ d) (M : ℕ) :
    ∃ X : Finset (Fin d → ℤ), LatticeConvex X ∧ FullDim X ∧
      (∃ (n : ℕ) (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), IsRelaxation X a b) ∧
      ∃ (m : ℕ) (c : (Fin d → ℤ) → Fin m), IsSepColoring X m c ∧
        ∀ (n : ℕ) (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), IsRelaxation X a b → m + M ≤ n := by
  induction d, hd using Nat.le_induction generalizing M with
  | base =>
    obtain ⟨c, hc⟩ := Xk_sepColoring (3 * M + 100)
    refine ⟨Xk (3 * M + 100), Xk_latticeConvex _, Xk_fullDim _ (by omega), Xk_has_relaxation _, _, c, hc, ?_⟩
    intro n a b ha
    have h1 := Xk_rc_lower (3 * M + 100) (by omega) a b ha
    push_cast at h1
    have h3 : (3 : ℤ) * ((5 + 5 * ((3 * M + 100 : ℕ) + 1) ^ 2 : ℕ) + M) ≤ 3 * n := by
      push_cast; nlinarith
    have h4 : ((5 + 5 * ((3 * M + 100 : ℕ) + 1) ^ 2 : ℕ) : ℤ) + M ≤ n := by linarith
    exact_mod_cast h4
  | succ d hd ih =>
    obtain ⟨X, hlc, hfd, ⟨n0, a0, b0, hr0⟩, m, c, hc, hrc⟩ := ih (M + 2)
    obtain ⟨c', hc'⟩ := prism_sepColoring hlc hc
    obtain ⟨a', b', hr'⟩ := relax_lift hr0
    refine ⟨prism X, prism_latticeConvex hlc, prism_fullDim hfd, ⟨_, a', b', hr'⟩, m + 2, c', hc', ?_⟩
    intro n a b ha
    have := hrc n _ _ (relax_slice ha)
    omega

/-- **Corollary 8.** For every `d >= 3` Question 21 has a negative answer: for every `M` there is a
finite full-dimensional lattice-convex `X ⊆ Z^d` with `rc(X) >= H(X) + M`, stated for every
relaxation and every hiding set -/
theorem q21_negative (d : ℕ) (hd : 3 ≤ d) (M : ℕ) :
    ∃ X : Finset (Fin d → ℤ), LatticeConvex X ∧ FullDim X ∧
      ∀ (n : ℕ) (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), IsRelaxation X a b →
        ∀ H : Finset (Fin d → ℤ), IsHidingSet X H → H.card + M ≤ n := by
  obtain ⟨X, hlc, hfd, -, m, c, hc, hrc⟩ := core_all_d d hd M
  refine ⟨X, hlc, hfd, fun n a b ha H hH => ?_⟩
  have h1 := hrc n a b ha
  have h2 := hc.card_le hH
  omega

/-- **Corollaries 8 and 9, as numbers.** For every `d >= 3` and `M` there is a finite full-dimensional
lattice-convex `X ⊆ Z^d` (which has a relaxation) with `H(X) + M <= rc(X)` and
`chi(G(X)) + M <= rc(X)`. -/
theorem q21_negative_values (d : ℕ) (hd : 3 ≤ d) (M : ℕ) :
    ∃ X : Finset (Fin d → ℤ), LatticeConvex X ∧ FullDim X ∧
      (∃ (a : Fin (rcN X) → Fin d → ℝ) (b : Fin (rcN X) → ℝ), IsRelaxation X a b) ∧
      HN X + M ≤ rcN X ∧ chiN X + M ≤ rcN X := by
  obtain ⟨X, hlc, hfd, hex, m, c, hc, hrc⟩ := core_all_d d hd M
  obtain ⟨hH, hchi, a, b, hab⟩ := values_of hc hex
  have := hrc _ a b hab
  exact ⟨X, hlc, hfd, ⟨a, b, hab⟩, by omega, by omega⟩

end Q21

#print axioms Q21.hiding_le_relax
#print axioms Q21.theorem1_diff
#print axioms Q21.Xk_has_relaxation
#print axioms Q21.theorem2
#print axioms Q21.prism_latticeConvex
#print axioms Q21.prism_fullDim
#print axioms Q21.relax_slice
#print axioms Q21.prism_sepColoring
#print axioms Q21.core_all_d
#print axioms Q21.q21_negative
#print axioms Q21.q21_negative_values
