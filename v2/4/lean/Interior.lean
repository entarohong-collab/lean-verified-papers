module

public import ProofExtensions

@[expose] public section


/- The promise in Paper 4 includes an *interior lattice point*. A cube
of side one proves full affine span, but it need not have such a point.
The following argument uses all corners of a cube of side two. -/
namespace AuditQ20
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem integer_box_interior {d : ℕ} {X : Set (Fin d → ℤ)}
    (c : Fin d → ℤ)
    (h : ∀ z : Fin d → ℤ, (∀ i, c i ≤ z i ∧ z i ≤ c i + 2) → z ∈ X) :
    (fun i => c i + 1) ∈ X ∧
    intVecToReal (fun i => c i + 1) ∈ interior (convexHull ℝ (intVecToReal '' X)) := by
  let l : Fin d → ℝ := fun i => (c i : ℝ)
  let C := convexHull ℝ (intVecToReal '' X)
  have interp : ∀ s : Finset (Fin d), ∀ y : Fin d → ℝ,
      (∀ i, l i ≤ y i ∧ y i ≤ l i + 2) →
      (∀ i, i ∉ s → y i = l i ∨ y i = l i + 2) → y ∈ C := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y _ hv
      let z : Fin d → ℤ := fun i => if y i = l i then c i else c i + 2
      refine subset_convexHull ℝ _ ⟨z,h z ?_,?_⟩
      · intro i
        dsimp only [z]
        split <;> omega
      · funext i
        change (z i : ℝ) = y i
        by_cases he : y i = l i
        · simpa only [z, ite_eq_left he] using (show (c i : ℝ) = y i from he.symm)
        · have hh := (hv i (Finset.notMem_empty _)).resolve_left he
          simp only [z,ite_eq_right he, Int.cast_add,Int.cast_ofNat]
          exact hh.symm
    | @insert i s _ ih =>
      intro y hy hv
      let Y (t : ℝ) (j : Fin d) := if j = i then t else y j
      have edge (t : ℝ) (ht : t = l i ∨ t = l i + 2) : Y t ∈ C := by
        apply ih
        · intro j
          by_cases e : j = i
          · subst j
            simp only [Y,ite_eq_left rfl]
            rcases ht with rfl | rfl <;> constructor <;> linarith
          · simpa only [Y, ite_eq_right e] using hy j
        · intro j hj
          by_cases e : j = i
          · subst j
            simpa only [Y,ite_eq_left rfl] using ht
          · simpa only [Y,ite_eq_right e] using hv j (by simp [e,hj])
      let a := (y i - l i) / 2
      have a0 : 0 ≤ a := by dsimp [a]; linarith [(hy i).1]
      have a1 : 0 ≤ 1 - a := by dsimp [a]; linarith [(hy i).2]
      have eq : (1-a) • Y (l i) + a • Y (l i + 2) = y := by
        funext j
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Y,a]
        by_cases e : j = i
        · subst j
          simp
          ring
        · simp only [ite_eq_right e]
          ring
      have cv : Convex ℝ C := convex_convexHull ℝ _
      have inc := cv (edge _ (Or.inl rfl)) (edge _ (Or.inr rfl)) a1 a0 (by ring)
      rwa [eq] at inc
  let U := ⋂ i : Fin d, {y : Fin d → ℝ | l i < y i ∧ y i < l i + 2}
  have op : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  refine ⟨h _ (fun i => by omega),mem_interior_iff_mem_nhds.mpr ?_⟩
  have hc : intVecToReal (fun i => c i + 1) ∈ U := by
    apply Set.mem_iInter.mpr
    intro i
    change (c i : ℝ) < ((c i + 1 : ℤ) : ℝ) ∧ ((c i + 1 : ℤ) : ℝ) < (c i : ℝ) + 2
    push_cast
    constructor <;> linarith
  refine Filter.mem_of_superset (op.mem_nhds hc) ?_
  intro y hy
  apply interp Finset.univ
  · intro i
    have hi : l i < y i ∧ y i < l i + 2 := Set.mem_iInter.mp hy i
    exact ⟨hi.1.le,hi.2.le⟩
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim

theorem lift_double_box {W H : ℕ} (G : TileGrid W H) (k : ℕ) :
    ∃ c : Fin (3+k) → ℤ, ∀ z : Fin (3+k) → ℤ,
      (∀ i, c i ≤ z i ∧ z i ≤ c i + 2) → z ∈ lifted G k := by
  have wx := G.hW
  have hy := G.hH
  induction k with
  | zero =>
    refine ⟨![0,0,roof W H],?_⟩
    intro z h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num at h0 h1 h2
    have dom : (z 0,z 1) ∈ rectGrid (12*W) (12*H) :=
      mem_rectGrid_iff.mpr ⟨h0.1,by dsimp;omega,h1.1,by dsimp;omega⟩
    obtain ⟨a,b,c,d⟩ := mem_rectGrid_iff.mp dom
    have nn : 0 ≤ roof W H := by unfold roof; positivity
    exact ⟨a,b,c,d,(phi_bound G _ dom).2.trans h2.1,by unfold topZ;omega⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    let c' : Fin (3+(k+1)) → ℤ := fun i => if hx : i.val < 3+k then c ⟨i.val,hx⟩ else 0
    refine ⟨c',?_⟩
    intro z h
    change (fun i : Fin (3+k) => z i.castSucc) ∈ lifted G k ∧
      0 ≤ z (Fin.last (3+k)) ∧ z (Fin.last (3+k)) ≤ (2 * (radius W H+k) : ℤ)
    refine ⟨hc _ ?_,?_⟩
    · intro i
      simpa [c',i.isLt] using h i.castSucc
    · have h0 := h (Fin.last (3+k))
      simp [c', Fin.last] at h0
      change 0 ≤ z (Fin.last (3+k)) ∧ z (Fin.last (3+k)) ≤ 2 at h0
      unfold radius
      omega

theorem explicit_interior {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) (k : ℕ) :
    ∃ z ∈ explicitList a k, intVecToReal z ∈
      interior (convexHull ℝ (intVecToReal '' {w | w ∈ explicitList a k})) := by
  obtain ⟨c,hc⟩ := lift_double_box (compileGrid a) k
  have hbox : ∀ z : Fin (3+k) → ℤ,
      (∀ i, c i ≤ z i ∧ z i ≤ c i + 2) → z ∈ explicitList a k :=
    fun z h => ((search_spec (compileGrid a) k).2.2 z).mpr (hc z h)
  exact ⟨_,integer_box_interior (X := {w | w ∈ explicitList a k}) c hbox⟩

end AuditQ20
#print axioms AuditQ20.integer_box_interior
#print axioms AuditQ20.lift_double_box
#print axioms AuditQ20.explicit_interior
