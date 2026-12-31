module

public import Bridge
public import Mathlib.Tactic
public import Main
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology

@[expose] public section


/- Paper 4 -/
section
/- Supplement 4 · 2026-12-21. Published prerequisites are unchanged. -/
section
/- Addendum to the released AHSQ19 model. No changes to Core/Tiles/Bridge. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AuditQ20
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge

/-- A boundary lattice point has an incident face with a private interior point.
    This local condition can be checked independently of an optimal solution. -/
def BoundaryForced {l m : ℕ} {φ : GridPt → ℤ} {g : ℝ}
    (P : RegularSubdiv (rectGrid l m) φ g) : Prop :=
  ∀ w ∈ rectGrid l m, w ∉ rectInterior l m →
    ∃ y ∈ rectInterior l m, ∀ F ∈ P.faces, y ∈ F.pts → w ∈ F.pts

theorem full_of_private {l m : ℕ} {φ : GridPt → ℤ} {g : ℝ}
    (P : RegularSubdiv (rectGrid l m) φ g) {C : Finset SubdivFace}
    (hb : BoundaryForced P) (hc : IsFaceCover P C) :
    ∀ w ∈ rectGrid l m, ∃ F ∈ C, w ∈ F.pts := by
  intro w hw
  by_cases hi : w ∈ rectInterior l m
  · exact hc.2 w hi
  obtain ⟨y,hy,force⟩ := hb w hw hi
  obtain ⟨F,hF,inside⟩ := hc.2 y hy
  exact ⟨F,hF,force F (hc.1 hF) inside⟩

/-- Exact threshold equivalence for the assembled instance, with a stated boundary
    premise. This is NOT a polynomial-time reduction from SAT in Lean. -/
theorem threshold {W H : ℕ} (G : TileGrid W H) (hm : G.Matching)
    {φmin φmax N : Int}
    (hφmin : ∀ w ∈ rectGrid (12 * W) (12 * H), φmin ≤ G.globalPhi w)
    (hφmax : ∀ w ∈ rectGrid (12 * W) (12 * H), G.globalPhi w ≤ φmax)
    (hN : 2 * φmax - φmin + 4 ≤ N)
    (hb : BoundaryForced (G.assembledRegularSubdiv hm)) (k t : ℕ) :
    let P := G.assembledRegularSubdiv hm
    let S := max (max (12 * W) (12 * H)) (N - φmin + 1).toNat
    let Xd := IterPrism (XPhi (12 * W) (12 * H) G.globalPhi N) S k
    ((∃ C : Finset SubdivFace, IsFaceCover P C ∧ C.card ≤ t) ↔
      ∃ L : List (RatHalfspace (3 + k)), IsRatRelaxation Xd L ∧ L.length ≤ 5 + 2 * k + t) ∧
    ((∃ L : List (RatHalfspace (3 + k)), IsRatRelaxation Xd L ∧ L.length ≤ 5 + 2 * k + t) ↔
      ∃ L : List (Halfspace (3 + k)), IsRelaxation Xd L ∧ L.length ≤ 5 + 2 * k + t) := by
  intro P S Xd
  obtain ⟨lo,hi⟩ := assembled_tiles_rc_exact_all_dims G hm hφmin hφmax hN k
  let I := ∃ C : Finset SubdivFace, IsFaceCover P C ∧ C.card ≤ t
  let Q := ∃ L : List (RatHalfspace (3 + k)), IsRatRelaxation Xd L ∧ L.length ≤ 5 + 2 * k + t
  let R := ∃ L : List (Halfspace (3 + k)), IsRelaxation Xd L ∧ L.length ≤ 5 + 2 * k + t
  have iq : I → Q := by
    rintro ⟨C, hc, ht⟩
    obtain ⟨L,hr,hlen⟩ := hi C hc.1 (full_of_private P hb hc)
    exact ⟨L,hr,hlen.le.trans (Nat.add_le_add_left ht _)⟩
  have qr : Q → R := by
    rintro ⟨L,hr,ht⟩
    exact ⟨L.map RatHalfspace.toReal, hr, by simpa only [List.length_map] using ht⟩
  have ri : R → I := by
    rintro ⟨L,hr,ht⟩
    obtain ⟨C,hc,hc'⟩ := lo L hr
    exact ⟨C,hc,Nat.le_of_add_le_add_left (hc'.trans ht)⟩
  exact ⟨⟨iq,fun q => ri (qr q)⟩,⟨qr,fun r => iq (ri r)⟩⟩

/-- Edge parity and distinctness allow four positive arms at one variable,
    even in a single clause. This is a scope check, not a failure of the
    pigeonhole theorem. -/
def repeated : TiledSATModel 1 1 (Fin 4) where
  varOf := fun _ => 0
  polOf := fun _ => true
  clauseOf := fun _ => 0
  armLen := fun _ => 1
  armLen_pos := fun _ => le_rfl

theorem model_scope :
    ModelComplete repeated ∧
    (∀ a, repeated.polOf a = true) ∧
    ¬ Function.Injective (fun a => (repeated.varOf a, repeated.clauseOf a)) := by
  refine ⟨?_,fun _ => rfl,fun h => ?_⟩
  · refine ⟨fun r => ⟨2*r.val,by omega⟩,?_,?_⟩
    · intro r
      change 2*r.val % 2 = 0 ↔ true = true
      exact ⟨fun _ => rfl,fun _ => by omega⟩
    · intro r s _ e
      have h : 2*r.val = 2*s.val := congrArg Fin.val e
      apply Fin.ext
      omega
  · have e : (0 : Fin 4) = 1 := h rfl
    exact zero_ne_one e


/-- Only the *outer* cells are required to be blank. No restriction on their orientations. -/
def BlankFrame {W H : ℕ} (G : TileGrid W H) : Prop :=
  ∀ (i : Fin W) (j : Fin H),
    i.val = 0 ∨ i.val + 1 = W ∨ j.val = 0 ∨ j.val + 1 = H →
    (G.cell i j).1 = .BLANK

private theorem coordinates {W H : ℕ} (G : TileGrid W H) {w : GridPt}
    {F : SubdivFace} (hf : F ∈ G.allGlobalFaces) (hw : w ∈ F.pts) :
    ∃ (i : Fin W) (j : Fin H) (f : TileFace), f ∈ tileFaces (G.cell i j).1 ∧
       G.liftFace i j f = F ∧
       (12:ℤ) * i.val ≤ w.1 ∧ w.1 ≤ 12 * (i.val:ℤ) + 12 ∧
       (12:ℤ) * j.val ≤ w.2 ∧ w.2 ≤ 12 * (j.val:ℤ) + 12 := by
  classical
  simp only [TileGrid.allGlobalFaces, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset, Prod.exists] at hf
  obtain ⟨i, j, f, h, rfl⟩ := hf
  refine ⟨i,j,f,h,rfl,?_⟩
  simp only [TileGrid.liftFace, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range] at hw
  obtain ⟨⟨u,v⟩,⟨⟨hu,hv⟩,_⟩,rfl⟩ := hw
  dsimp only
  omega

/-- Every boundary point is forced by the point at local coordinates (1,1)
    of any incident cell. The one face of a blank cell is the only possible
    covering face at that point, even across a shared wall or a corner. -/
theorem blank_boundary {W H : ℕ} (G : TileGrid W H) (hm : G.Matching)
    (hf : BlankFrame G) : BoundaryForced (G.assembledRegularSubdiv hm) := by
  intro w hw hn
  obtain ⟨F,hF,hFw⟩ := G.assembled_covers_grid hm w hw
  obtain ⟨i,j,f,hfmem,he,hx,hx',hy,hy'⟩ := coordinates G hF hFw
  have blank : (G.cell i j).1 = .BLANK := by
    apply hf
    by_contra hout
    apply hn
    exact Finset.mem_filter.mpr ⟨hw,by omega⟩
  let v : GridPt := (12 * (i.val : ℤ) + 1,12 * (j.val : ℤ) + 1)
  have vinside : v ∈ rectInterior (12 * W) (12 * H) := by
    apply Finset.mem_filter.mpr
    rw [mem_rectGrid_iff]
    dsimp [v]
    omega
  refine ⟨v,vinside,?_⟩
  intro F' hF' hv
  obtain ⟨i',j',f',hf'mem,he',h1,h2,h3,h4⟩ := coordinates G hF' hv
  dsimp [v] at h1 h2 h3 h4
  have hi : i' = i := Fin.ext (by omega)
  have hj : j' = j := Fin.ext (by omega)
  subst i' j'
  rw [blank] at hfmem hf'mem
  simp only [tileFaces, faces_BLANK, forced_BLANK, nonForced_BLANK, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.mem_singleton] at hfmem hf'mem
  have h : f' = f := hf'mem.trans hfmem.symm
  rw [← he', h, he]
  exact hFw

/-- On every matching grid with a blank frame, the threshold equivalence
    needs no additional boundary-coverage hypothesis. -/
theorem framed_threshold {W H : ℕ} (G : TileGrid W H) (hm : G.Matching)
    {φmin φmax N : Int}
    (hφmin : ∀ w ∈ rectGrid (12 * W) (12 * H), φmin ≤ G.globalPhi w)
    (hφmax : ∀ w ∈ rectGrid (12 * W) (12 * H), G.globalPhi w ≤ φmax)
    (hN : 2 * φmax - φmin + 4 ≤ N)
    (hf : BlankFrame G) (k t : ℕ) :
    let P := G.assembledRegularSubdiv hm
    let S := max (max (12 * W) (12 * H)) (N - φmin + 1).toNat
    let Xd := IterPrism (XPhi (12 * W) (12 * H) G.globalPhi N) S k
    ((∃ C : Finset SubdivFace, IsFaceCover P C ∧ C.card ≤ t) ↔
      ∃ L : List (RatHalfspace (3 + k)), IsRatRelaxation Xd L ∧ L.length ≤ 5 + 2 * k + t) ∧
    ((∃ L : List (RatHalfspace (3 + k)), IsRatRelaxation Xd L ∧ L.length ≤ 5 + 2 * k + t) ↔
      ∃ L : List (Halfspace (3 + k)), IsRelaxation Xd L ∧ L.length ≤ 5 + 2 * k + t) := by
  exact threshold G hm hφmin hφmax hN (blank_boundary G hm hf) k t


/- Geometric realization only on the traces actually used by a satisfying
assignment. A different parity-compatible edge need not give a literal triple.
The construction of chosen_cover adapts Core.lean (1972-2083), original
artifact doi:10.5281/zenodo.25443853, under Apache-2.0. It fixes a geometric
edge assignment before constructing the list and proves that every member
belongs to the smaller realizable family. -/
section Routing
variable {n m : ℕ} {Arm : Type*} [Fintype Arm] [DecidableEq Arm]
variable {l r : ℕ} {φ : GridPt → ℤ} {g : ℝ}
variable (M : TiledSATModel n m Arm)

def Used (edge : Arm → Fin 8) : AdmFace n m M → Prop
  | .cycEdge _ _ => True
  | .litTriple a i _ => edge a = i
  | .armPair _ _ _ => True
  | .clauseTip _ => True
  | _ => False

/-- Local, assignment-independent data. No cover, optimum or SAT decision
    is supplied by this structure. -/
structure Routing (P : RegularSubdiv (rectGrid l r) φ g) where
  forced : Finset SubdivFace
  pts : UncovVert n m M → GridPt
  edge : Arm → Fin 8
  parity : ∀ a, ((edge a).val % 2 = 0) ↔ M.polOf a = true
  inj : ∀ a b, M.varOf a = M.varOf b → edge a = edge b → a = b
  sub : forced ⊆ P.faces
  witness : ∀ F ∈ forced, ∃ w ∈ rectInterior l r, ∀ H ∈ P.faces, w ∈ H.pts → H = F
  inside : ∀ u, pts u ∈ rectInterior l r
  outside : ∀ u, ∀ F ∈ forced, pts u ∉ F.pts
  exhaustive : ∀ w ∈ rectInterior l r, (∃ F ∈ forced, w ∈ F.pts) ∨ ∃ u, pts u = w
  sound : ∀ F ∈ P.faces, F ∉ forced → (∃ u, pts u ∈ F.pts) →
    ∃ a : AdmFace n m M, ∀ u, pts u ∈ F.pts → a.covers u
  realize : ∀ a, Used M edge a → ∃ F ∈ P.faces, ∀ u, a.covers u → pts u ∈ F.pts

private theorem chosen_cover (edgeOf : Arm → Fin 8)
    (hedge_par : ∀ a, ((edgeOf a).val % 2 = 0) ↔ M.polOf a = true)
    (hedge_inj : ∀ a b, M.varOf a = M.varOf b → edgeOf a = edgeOf b → a = b) :
    M.IsSat → ∃ L : List (AdmFace n m M), IsUncovCover M L ∧
      L.length ≤ 4 * n + (∑ a : Arm, M.armLen a) ∧ ∀ f ∈ L, Used M edgeOf f := by
  classical
  rintro ⟨assign, hsat⟩
  let varFace : Fin n → Fin 4 → AdmFace n m M := fun j q =>
    let k : Fin 8 := ⟨2 * q.val + (if assign j then 0 else 1), by split_ifs <;> omega⟩
    if h : ∃ r : Arm, M.varOf r = j ∧ edgeOf r = k then
      let r := Classical.choose h
      have hr := Classical.choose_spec h
      have hpar : (k.val % 2 = 0) ↔ M.polOf r = true := by
        rw [← hr.2]; exact hedge_par r
      AdmFace.litTriple r k hpar
    else
      AdmFace.cycEdge j k
  let varList : List (AdmFace n m M) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 4))).toList.map
      (fun p => varFace p.1 p.2)
  let armListOf : ∀ r : Arm, List (AdmFace n m M) := fun r =>
    if assign (M.varOf r) = M.polOf r then
      (List.finRange (M.armLen r - 1)).map (fun i =>
        AdmFace.armPair r (2 * i.val + 1) (by have := i.isLt; have := M.armLen_pos r; omega))
      ++ [AdmFace.clauseTip r]
    else
      (List.finRange (M.armLen r)).map (fun i =>
        AdmFace.armPair r (2 * i.val) (by have := i.isLt; omega))
  let allArmsList : List (AdmFace n m M) :=
    (Finset.univ : Finset Arm).toList.flatMap armListOf
  refine ⟨varList ++ allArmsList, ?_, ?_, ?_⟩
  · intro u
    cases u with
    | cyc j k =>
      let q : Fin 4 :=
        if assign j then ⟨k.val / 2, by omega⟩
        else ⟨((k.val + 7) % 8) / 2, by omega⟩
      refine ⟨varFace j q, List.mem_append_left _ (List.mem_map.mpr ⟨(j, q),
        Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩), rfl⟩), ?_⟩
      dsimp only [varFace]
      set e : Fin 8 := ⟨2 * q.val + (if assign j then 0 else 1), by split_ifs <;> omega⟩
      have hcov_k : k = e ∨ k = e + 1 := by
        cases ha : assign j
        · have hq : q.val = ((k.val + 7) % 8) / 2 := by simp [q, ha]
          have he : e.val = 2 * q.val + 1 := by simp [e, ha]
          rcases Nat.mod_two_eq_zero_or_one k.val with hm | hm
          · right; apply Fin.ext; simp only [Fin.val_add, Fin.val_one]; omega
          · left; apply Fin.ext; omega
        · have hq : q.val = k.val / 2 := by simp [q, ha]
          have he : e.val = 2 * q.val := by simp [e, ha]
          rcases Nat.mod_two_eq_zero_or_one k.val with hm | hm
          · left; apply Fin.ext; omega
          · right; apply Fin.ext; simp only [Fin.val_add, Fin.val_one]; omega
      split_ifs with h
      · exact ⟨(Classical.choose_spec h).1.symm, hcov_k⟩
      · exact ⟨rfl, hcov_k⟩
    | arm r idx =>
      by_cases ht : assign (M.varOf r) = M.polOf r
      · by_cases h0 : idx.val = 0
        · let e := edgeOf r
          have hpar := hedge_par r
          let q : Fin 4 := ⟨e.val / 2, by omega⟩
          have he_eq : (⟨2 * q.val + (if assign (M.varOf r) then 0 else 1), by split_ifs <;> omega⟩ : Fin 8) = e := by
            apply Fin.ext; simp only [q]
            cases ha : assign (M.varOf r)
            · have hp : M.polOf r ≠ true := by rw [← ht, ha]; decide
              have hm : e.val % 2 ≠ 0 := fun h => hp (hpar.mp h)
              simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · have hp : M.polOf r = true := ht ▸ ha
              have hm : e.val % 2 = 0 := hpar.mpr hp
              simp only [↓reduceIte, add_zero]; omega
          refine ⟨varFace (M.varOf r) q, List.mem_append_left _ (List.mem_map.mpr ⟨(M.varOf r, q),
            Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩), rfl⟩), ?_⟩
          dsimp only [varFace]
          have hex : ∃ r' : Arm, M.varOf r' = M.varOf r ∧ edgeOf r' =
              ⟨2 * q.val + (if assign (M.varOf r) then 0 else 1), by split_ifs <;> omega⟩ := ⟨r, rfl, he_eq.symm⟩
          simp only [hex, ↓reduceDIte]
          have huniq : Classical.choose hex = r := by
            have hc := Classical.choose_spec hex
            exact hedge_inj _ r hc.1 (hc.2.trans he_eq)
          simp [AdmFace.covers, huniq, h0]
        · by_cases hlast : idx.val + 1 = 2 * M.armLen r
          · refine ⟨AdmFace.clauseTip r, List.mem_append_right _ ?_, ⟨rfl, hlast⟩⟩
            refine List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
            simp [armListOf, ht]
          · let ii : Fin (M.armLen r - 1) := ⟨(idx.val - 1) / 2, by have := idx.isLt; have := M.armLen_pos r; omega⟩
            refine ⟨AdmFace.armPair r (2 * ii.val + 1) (by have := ii.isLt; have := M.armLen_pos r; omega),
              List.mem_append_right _ ?_, ⟨rfl, by simp [ii]; omega⟩⟩
            refine List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
            simp only [armListOf, ht, ↓reduceIte, List.mem_append]
            left; exact List.mem_map.mpr ⟨ii, List.mem_finRange _, rfl⟩
      · let ii : Fin (M.armLen r) := ⟨idx.val / 2, by have := idx.isLt; omega⟩
        refine ⟨AdmFace.armPair r (2 * ii.val) (by have := ii.isLt; omega),
          List.mem_append_right _ ?_, ⟨rfl, by simp [ii]; omega⟩⟩
        refine List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
        simp only [armListOf, ht, ↓reduceIte]
        exact List.mem_map.mpr ⟨ii, List.mem_finRange _, rfl⟩
    | clause ℓ =>
      obtain ⟨r, hr_cl, hr_sat⟩ := hsat ℓ
      refine ⟨AdmFace.clauseTip r, List.mem_append_right _ ?_, hr_cl.symm⟩
      refine List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      simp [armListOf, hr_sat]
  · have hvarLen : varList.length = 4 * n := by
      simp [varList, Finset.length_toList, mul_comm]
    have harmLen : allArmsList.length = ∑ r : Arm, M.armLen r := by
      have hlen_each : ∀ r : Arm, (armListOf r).length = M.armLen r := by
        intro r; dsimp [armListOf]; split_ifs
        · simp [List.length_finRange]; have := M.armLen_pos r; omega
        · simp [List.length_finRange]
      simp only [allArmsList, List.length_flatMap, hlen_each]
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList (Finset.univ : Finset Arm)]
      simp
    rw [List.length_append, hvarLen, harmLen]
  · intro f hf
    rcases List.mem_append.mp hf with hv | ha
    · obtain ⟨⟨j,q⟩,_,rfl⟩ := List.mem_map.mp hv
      dsimp only [varFace]
      set e : Fin 8 := ⟨2 * q.val + (if assign j then 0 else 1), by split_ifs <;> omega⟩
      by_cases h : ∃ a : Arm, M.varOf a = j ∧ edgeOf a = e
      · simp only [h, ↓reduceDIte]
        exact (Classical.choose_spec h).2
      · simp only [h, ↓reduceDIte]
        trivial
    · obtain ⟨a,_,h⟩ := List.mem_flatMap.mp ha
      dsimp only [armListOf] at h
      split_ifs at h
      · rcases List.mem_append.mp h with h' | h'
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h'
          trivial
        · rw [List.mem_singleton] at h'
          subst f
          trivial
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        trivial

/-- Both directions, including the cost of all the forced faces. -/
theorem routing_equivalence {P : RegularSubdiv (rectGrid l r) φ g} (D : Routing M P) :
    M.IsSat ↔ ∃ C, IsFaceCover P C ∧
      C.card ≤ D.forced.card + (4 * n + ∑ a : Arm, M.armLen a) := by
  classical
  constructor
  · intro hs
    obtain ⟨L,hL,hl,hu⟩ := chosen_cover M D.edge D.parity D.inj hs
    have existsF (a : ↥L.toFinset) :=
      D.realize a.val (hu a.val (List.mem_toFinset.mp a.property))
    choose F hF hcov using existsF
    let C := Finset.univ.image F
    refine ⟨D.forced ∪ C,⟨?_,?_⟩,?_⟩
    · intro f h
      rcases Finset.mem_union.mp h with hf | hf
      · exact D.sub hf
      · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
        exact hF a
    · intro w hw
      rcases D.exhaustive w hw with ⟨f,hf,hwf⟩ | ⟨u,rfl⟩
      · exact ⟨f,Finset.mem_union_left _ hf,hwf⟩
      · obtain ⟨a,ha,hu'⟩ := hL u
        let b : ↥L.toFinset := ⟨a,List.mem_toFinset.mpr ha⟩
        exact ⟨F b,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩),
          hcov b u hu'⟩
    · have hu' : C.card ≤ (Finset.univ : Finset ↥L.toFinset).card := Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_coe] at hu'
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (hu'.trans (L.toFinset_card_le.trans hl)) _)
  · rintro ⟨C,hC,hc⟩
    have hsub : D.forced ⊆ C := by
      intro f hf
      obtain ⟨w,hw,uniq⟩ := D.witness f hf
      obtain ⟨F,hF,hwF⟩ := hC.2 w hw
      exact uniq F (hC.1 hF) hwF ▸ hF
    let B := (C \ D.forced).filter (fun F => ∃ u, D.pts u ∈ F.pts)
    have get (f : ↥B) : ∃ a : AdmFace n m M, ∀ u, D.pts u ∈ f.val.pts → a.covers u := by
      obtain ⟨hpm,hmeet⟩ := Finset.mem_filter.mp f.property
      obtain ⟨hc',hnot⟩ := Finset.mem_sdiff.mp hpm
      exact D.sound f.val (hC.1 hc') hnot hmeet
    choose a ha using get
    have hcomp : ModelComplete M := ⟨D.edge,D.parity,D.inj⟩
    apply (pigeonhole_sat_iff_faceCover M hcomp).mpr
    refine ⟨B.attach.toList.map a,?_,?_⟩
    · intro u
      obtain ⟨F,hF,hp⟩ := hC.2 (D.pts u) (D.inside u)
      have hb : F ∈ B := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hF,fun h => D.outside u F h hp⟩,u,hp⟩
      let f : ↥B := ⟨F,hb⟩
      exact ⟨a f,List.mem_map.mpr ⟨f,Finset.mem_toList.mpr (Finset.mem_attach B f),rfl⟩,
        ha f u hp⟩
    · rw [List.length_map,Finset.length_toList,Finset.card_attach]
      have hle : B.card ≤ (C \ D.forced).card := Finset.card_filter_le _ _
      rw [Finset.card_sdiff_of_subset hsub] at hle
      omega

/-- Reduction for a supplied routing, in every iterated prism dimension. -/
theorem routed_threshold {W H : ℕ} (G : TileGrid W H) (hm : G.Matching)
    (hf : BlankFrame G) (D : Routing M (G.assembledRegularSubdiv hm))
    {φmin φmax N : Int}
    (hφmin : ∀ w ∈ rectGrid (12 * W) (12 * H), φmin ≤ G.globalPhi w)
    (hφmax : ∀ w ∈ rectGrid (12 * W) (12 * H), G.globalPhi w ≤ φmax)
    (hN : 2 * φmax - φmin + 4 ≤ N) (k : ℕ) :
    let S := max (max (12 * W) (12 * H)) (N - φmin + 1).toNat
    let Xd := IterPrism (XPhi (12 * W) (12 * H) G.globalPhi N) S k
    let t := D.forced.card + (4 * n + ∑ a : Arm, M.armLen a)
    (M.IsSat ↔ ∃ L : List (RatHalfspace (3 + k)), IsRatRelaxation Xd L ∧
      L.length ≤ 5 + 2 * k + t) ∧
    (M.IsSat ↔ ∃ L : List (Halfspace (3 + k)), IsRelaxation Xd L ∧
      L.length ≤ 5 + 2 * k + t) := by
  intro S Xd t
  obtain ⟨hi, hr⟩ := framed_threshold G hm hφmin hφmax hN hf k t
  have hq := (routing_equivalence M D).trans hi
  exact ⟨hq,hq.trans hr⟩

end Routing

end AuditQ20
#print axioms AuditQ20.full_of_private
#print axioms AuditQ20.threshold
#print axioms AuditQ20.model_scope
#print axioms AuditQ20.blank_boundary
#print axioms AuditQ20.framed_threshold
#print axioms AuditQ20.routing_equivalence
#print axioms AuditQ20.routed_threshold
end

/- Additional formal proofs. -/
/-! Construct the padding, matching certificate, quadratic roof, and size bounds
    for the actual lifts.  Only the published seven tables are used. -/
namespace AuditQ20
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge
set_option autoImplicit false
set_option maxHeartbeats 1600000

private def restore (z : ℤ) (t : ℕ) : ℤ :=
  if z = closedVal then closedVal else openProf t

private theorem rev (z : ℤ) (t : ℕ) (ht : t ≤ 12) :
    restore z (12-t) = restore z t := by
  have h : openProf (12-t) = openProf t := by interval_cases t <;> rfl
  simp only [restore,h]

private theorem raw_sides (k : TileKind) (t : ℕ) (ht : t ≤ 12) :
    tileDelta k 0 t = restore (tileDelta k 0 6) t ∧
    tileDelta k 12 t = restore (tileDelta k 12 6) t ∧
    tileDelta k t 0 = restore (tileDelta k 6 0) t ∧
    tileDelta k t 12 = restore (tileDelta k 6 12) t := by
  have h := tileKind_grid_ok k
  simp only [checkTileGrid, Bool.and_eq_true] at h
  have b (s : ℕ) (hs : s ≤ 12) := allNat_iff.mp h.1.2 s (by omega)
  have bt := b t ht
  have bm := b 6 (by decide)
  simp only [Bool.and_eq_true,beq_iff_eq] at bt bm
  have test (o : Bool) :
      (if o then openProf t else closedVal) =
        restore (if o then openProf 6 else closedVal) t := by cases o <;> rfl
  rw [bt.1.1.1,bt.1.1.2,bt.1.2,bt.2,bm.1.1.1,bm.1.1.2,bm.1.2,bm.2]
  exact ⟨test _, test _, test _, test _⟩

/-- One sample of a shared side determines the full 13-entry profile in every
    orientation, including reflections. -/
private theorem sides (k : TileKind) (s : Sym8) (t : ℕ) (ht : t ≤ 12) :
    let d := fun u v => tileDelta k (symApply s u v).1 (symApply s u v).2
    d 0 t = restore (d 0 6) t ∧ d 12 t = restore (d 12 6) t ∧
    d t 0 = restore (d 6 0) t ∧ d t 12 = restore (d 6 12) t := by
  obtain ⟨a,b,c,d⟩ := raw_sides k t ht
  obtain ⟨e,f,g,h⟩ := raw_sides k (12-t) (by omega)
  rw [rev _ t ht] at e f g h
  cases s <;> dsimp only [symApply] <;> exact ⟨by assumption,by assumption,
    by assumption,by assumption⟩

def MidMatch {W H : ℕ} (G : TileGrid W H) : Prop :=
  (∀ (x : ℕ) (hx : x+1 < W) (y : Fin H),
    G.cellDelta ⟨x, by omega⟩ y 12 6 = G.cellDelta ⟨x+1,hx⟩ y 0 6) ∧
  (∀ (x : Fin W) (y : ℕ) (hy : y+1 < H),
    G.cellDelta x ⟨y, by omega⟩ 6 12 = G.cellDelta x ⟨y+1,hy⟩ 6 0)

theorem midMatch_iff {W H : ℕ} (G : TileGrid W H) : MidMatch G ↔ G.Matching := by
  constructor
  · intro h
    constructor
    · intro x hx y t ht
      have a := (sides (G.cell ⟨x,by omega⟩ y).1 (G.cell ⟨x,by omega⟩ y).2 t ht).2.1
      have b := (sides (G.cell ⟨x+1,hx⟩ y).1 (G.cell ⟨x+1,hx⟩ y).2 t ht).1
      exact a.trans ((congrArg (fun z => restore z t) (h.1 x hx y)).trans b.symm)
    · intro x y hy t ht
      have a := (sides (G.cell x ⟨y,by omega⟩).1 (G.cell x ⟨y,by omega⟩).2 t ht).2.2.2
      have b := (sides (G.cell x ⟨y+1,hy⟩).1 (G.cell x ⟨y+1,hy⟩).2 t ht).2.2.1
      exact a.trans ((congrArg (fun z => restore z t) (h.2 x y hy)).trans b.symm)
  · exact fun h => ⟨fun x hx y => h.1 x hx y 6 (by decide),
      fun x y hy => h.2 x y hy 6 (by decide)⟩

/-- Padding is a total mapping on raw cell arrays. -/
def pad {W H : ℕ} (cell : Fin W → Fin H → TileKind × Sym8) : TileGrid (W+2) (H+2) where
  hW := by omega
  hH := by omega
  cell i j := if h : 1 ≤ i.val ∧ i.val ≤ W ∧ 1 ≤ j.val ∧ j.val ≤ H then
    cell ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩ else (.BLANK,.id)

theorem pad_frame {W H : ℕ} (cell : Fin W → Fin H → TileKind × Sym8) :
    BlankFrame (pad cell) := by
  intro i j hij
  dsimp only [pad]
  split
  · omega
  · rfl

theorem pad_core {W H : ℕ} (cell : Fin W → Fin H → TileKind × Sym8)
    (i : Fin W) (j : Fin H) :
    (pad cell).cell ⟨i.val+1,by omega⟩ ⟨j.val+1,by omega⟩ = cell i j := by
  dsimp only [pad]
  split
  · rfl
  · omega

private theorem coarse_bound (d : ℕ) (x : ℤ) (hx : 0 ≤ x) (hu : x ≤ ↑(12*d)) :
    0 ≤ coarse1D 12 x ∧ coarse1D 12 x ≤ 12*(d:ℤ)^2 := by
  let i := x/12
  have hi : 0 ≤ i := by dsimp [i]; omega
  have hid : i ≤ d := by dsimp [i]; omega
  have e := coarse1D_exact_on_tile (K := 12) (by decide) i (t := x)
    (by dsimp [i]; omega) (by dsimp [i]; omega)
  norm_num at e
  have hlo : 12*i ≤ x := by dsimp [i]; omega
  have hhi : x ≤ 12*(d:ℤ) := by omega
  constructor
  · by_cases h : i = 0
    · rw [h] at e; linarith
    · have : 1 ≤ i := by omega
      nlinarith [mul_le_mul_of_nonneg_left hlo hi]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hi, mul_le_mul_of_nonneg_left hid (Int.natCast_nonneg d)]

def roof (W H : ℕ) : ℤ := 1539360*((W:ℤ)^2+(H:ℤ)^2)+48000

def topZ (W H : ℕ) : ℤ := 2 * roof W H + 58204

def radius (W H : ℕ) : ℕ := max (max (12*W) (12*H)) (topZ W H - (-58200) + 1).toNat

def lifted {W H : ℕ} (G : TileGrid W H) (k : ℕ) : Set (Fin (3+k) → ℤ) :=
  IterPrism (XPhi (12*W) (12*H) G.globalPhi (topZ W H)) (radius W H) k

theorem phi_bound {W H : ℕ} (G : TileGrid W H) (w : GridPt)
    (hw : w ∈ rectGrid (12*W) (12*H)) :
    -58200 ≤ G.globalPhi w ∧ G.globalPhi w ≤ roof W H := by
  obtain ⟨a,b,c,d⟩ := mem_rectGrid_iff.mp hw
  obtain ⟨i,j⟩ := coarse_bound W w.1 a b
  obtain ⟨l,m⟩ := coarse_bound H w.2 c d
  obtain ⟨u,v⟩ := G.globalDelta_bounds w
  dsimp [DELTA_MIN,DELTA_MAX] at u v
  dsimp only [TileGrid.globalPhi,C_CONST,roof]
  constructor <;> linarith

theorem lift_box {W H : ℕ} (G : TileGrid W H) (k : ℕ) :
    ∀ x ∈ lifted G k, ∀ i, |x i| ≤ 2 * ((radius W H : ℤ) + k) := by
  induction k with
  | zero =>
    intro x hx i
    change x ∈ XPhi _ _ _ _ at hx
    obtain ⟨a,b,c,d,e,f⟩ := hx
    have u := (phi_bound G (x 0, x 1) (mem_rectGrid_iff.mpr ⟨a,b,c,d⟩)).1
    have v : 0 ≤ topZ W H := by unfold topZ roof; positivity
    rw [abs_le]
    fin_cases i <;> norm_num [radius] at * <;> omega
  | succ k ih =>
    intro x hx i
    change (fun i : Fin (3+k) => x i.castSucc) ∈ lifted G k ∧
      0 ≤ x (Fin.last (3+k)) ∧ x (Fin.last (3+k)) ≤ (2 * (radius W H+k) : ℤ) at hx
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (abs_of_nonneg hx.2.1).le.trans (hx.2.2.trans (by omega))
    · exact (ih _ hx.1 j).trans (by omega)

/-- The full output is given by an actual finite list of integral candidates.
    For fixed k the cardinal bound is polynomial in the array dimensions. -/
theorem lift_size {W H : ℕ} (G : TileGrid W H) (k : ℕ) :
    ∃ U : Finset (Fin (3+k) → ℤ), (↑U : Set (Fin (3+k) → ℤ)) = lifted G k ∧
      U.card ≤ (4*(radius W H+k)+1)^(3+k) := by
  classical
  let r := 2*(radius W H+k)
  let f (a : Fin (3+k) → Fin (2*r+1)) := fun i => ((a i).val:ℤ)-r
  let A := Finset.univ.image f
  let U := A.filter (fun x => x ∈ lifted G k)
  refine ⟨U,?_,?_⟩
  · ext x
    change x ∈ U ↔ _
    simp only [U, Finset.mem_filter]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    have hb (i : Fin (3+k)) : |x i| ≤ (r:ℤ) := by
      have h' := lift_box G k x h i
      dsimp [r]; omega
    let a (i : Fin (3+k)) : Fin (2*r+1) :=
      ⟨(x i + r).toNat,by have := abs_le.mp (hb i); omega⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,funext fun i => by
      have := abs_le.mp (hb i); dsimp [a,f]; omega⟩
  · have hu : U.card ≤ A.card := Finset.card_filter_le _ _
    refine hu.trans (Finset.card_image_le.trans ?_)
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    rw [show 2*r+1 = 4*(radius W H+k)+1 by dsimp [r]; omega]

theorem padded_threshold {W H n m : ℕ} {Arm : Type*} [Fintype Arm] [DecidableEq Arm]
    (M : TiledSATModel n m Arm) (cell : Fin W → Fin H → TileKind × Sym8)
    (hc : MidMatch (pad cell))
    (D : Routing M ((pad cell).assembledRegularSubdiv ((midMatch_iff _).mp hc))) (k : ℕ) :
    let X := lifted (pad cell) k
    let t := D.forced.card + (4*n + ∑ a : Arm, M.armLen a)
    (M.IsSat ↔ ∃ L : List (RatHalfspace (3+k)), IsRatRelaxation X L ∧ L.length ≤ 5+2*k+t) ∧
    (M.IsSat ↔ ∃ L : List (Halfspace (3+k)), IsRelaxation X L ∧ L.length ≤ 5+2*k+t) :=
  routed_threshold M (pad cell) ((midMatch_iff _).mp hc) (pad_frame _) D
    (φmin := -58200) (φmax := roof (W+2) (H+2)) (N := topZ (W+2) (H+2))
    (fun w hw => (phi_bound _ w hw).1) (fun w hw => (phi_bound _ w hw).2)
    (by unfold topZ; omega) k


/- A tile instance defined using integer table entries only. Each selected
   item identifies one face of a single oriented cell. -/
abbrev Pick (W H : ℕ) := Fin W × Fin H × TileFace

def listed {W H : ℕ} (G : TileGrid W H) (p : Pick W H) : Prop :=
  p.2.2 ∈ tileFaces (G.cell p.1 p.2.1).1

def hits {W H : ℕ} (G : TileGrid W H) (p : Pick W H) (w : GridPt) : Prop :=
  ∃ a b : ℕ, a < 13 ∧ b < 13 ∧
    w = ((↑(12*p.1.val+a):ℤ), (↑(12*p.2.1.val+b):ℤ)) ∧
    let t := G.cell p.1 p.2.1
    let s := symApply t.2 a b
    isTight (tileDelta t.1) p.2.2 s.1 s.2 = true

/-- A finite integer decision problem. It has no real planes, no abstract SAT
    labels, and no assumptions about existence or incidence of a routing. -/
def MaskCover {W H : ℕ} (G : TileGrid W H) (t : ℕ) : Prop :=
  ∃ A : Finset (Pick W H), A.card ≤ t ∧
    (∀ p ∈ A, listed G p) ∧
    ∀ w ∈ rectGrid (12*W) (12*H), ∃ p ∈ A, hits G p w

def liftPick {W H : ℕ} (G : TileGrid W H) (p : Pick W H) :=
  G.liftFace p.1 p.2.1 p.2.2

theorem hit_iff {W H : ℕ} (G : TileGrid W H) (p : Pick W H) (w : GridPt) :
    hits G p w ↔ w ∈ (liftPick G p).pts := by
  simp only [hits,liftPick,TileGrid.liftFace,Finset.mem_image,Finset.mem_filter,
    Finset.mem_product,Finset.mem_range,Prod.exists]
  constructor
  · rintro ⟨a,b,u,v,rfl,e⟩
    exact ⟨a,b,⟨⟨u,v⟩,e⟩,rfl⟩
  · rintro ⟨a,b,⟨⟨u,v⟩,e⟩,rfl⟩
    exact ⟨a,b,u,v,rfl,e⟩

private theorem picks {W H : ℕ} (G : TileGrid W H) (F : SubdivFace) :
    F ∈ G.allGlobalFaces ↔ ∃ p : Pick W H, listed G p ∧ liftPick G p = F := by
  classical
  simp only [TileGrid.allGlobalFaces, Finset.mem_biUnion,Finset.mem_product,
    Finset.mem_univ,true_and,Finset.mem_image,List.mem_toFinset,Prod.exists]
  constructor
  · rintro ⟨i,j,f,h,e⟩
    exact ⟨i,j,f,h,e⟩
  · rintro ⟨i,j,f,h,e⟩
    exact ⟨i,j,f,h,e⟩

/-- Cost in either direction is preserved without assuming that planes
    with different cell labels are distinct. -/
theorem mask_equivalence {W H : ℕ} (G : TileGrid W H) (hm : G.Matching)
    (hf : BlankFrame G) (t : ℕ) :
    MaskCover G t ↔ ∃ C, IsFaceCover (G.assembledRegularSubdiv hm) C ∧ C.card ≤ t := by
  classical
  constructor
  · rintro ⟨A,hcard,ha,hw⟩
    refine ⟨A.image (liftPick G),⟨?_,?_⟩, Finset.card_image_le.trans hcard⟩
    · intro F hF
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hF
      exact (picks G _).mpr ⟨p,ha p hp,rfl⟩
    · intro w h
      obtain ⟨p,hp,he⟩ := hw _ (Finset.mem_filter.mp h).1
      exact ⟨_,Finset.mem_image_of_mem (liftPick G) hp,(hit_iff G p w).mp he⟩
  · rintro ⟨C,hC,hcard⟩
    have ex (F : ↥C) := (picks G F.val).mp (hC.1 F.property)
    choose p vp eq using ex
    refine ⟨Finset.univ.image p,?_,?_,?_⟩
    · have h : (Finset.univ : Finset ↥C).card = C.card := by simp
      exact Finset.card_image_le.trans (h.le.trans hcard)
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact vp i
    · intro w hw
      obtain ⟨F,hF,h⟩ := full_of_private _ (blank_boundary G hm hf) hC w hw
      let i : ↥C := ⟨F,hF⟩
      refine ⟨p i, Finset.mem_image_of_mem _ (Finset.mem_univ i), (hit_iff G _ _).mpr ?_⟩
      rw [eq i]
      exact h

def rawOK {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) (t : ℕ) : Prop :=
  MidMatch (pad a) ∧ MaskCover (pad a) t

instance midDecidable {W H : ℕ} (G : TileGrid W H) : Decidable (MidMatch G) :=
  decidable_of_iff
    ((∀ (x : Fin W) (hx : x.val+1 < W) (y : Fin H),
      G.cellDelta x y 12 6 = G.cellDelta ⟨x.val+1,hx⟩ y 0 6) ∧
     (∀ (x : Fin W) (y : Fin H) (hy : y.val+1 < H),
      G.cellDelta x y 6 12 = G.cellDelta x ⟨y.val+1,hy⟩ 6 0))
    (by
      constructor
      · intro h
        exact ⟨fun x hx y => h.1 ⟨x,by omega⟩ hx y, fun x y hy => h.2 x ⟨y,by omega⟩ hy⟩
      · intro h
        exact ⟨fun x hx y => h.1 x.val hx y, fun x y hy => h.2 x y.val hy⟩)

def emptyCells (W H : ℕ) : Fin W → Fin H → TileKind × Sym8 := fun _ _ => (.BLANK,.id)

/-- Invalid seams map to a valid all-blank array and a zero budget. -/
def compileGrid {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) :=
  if MidMatch (pad a) then pad a else pad (emptyCells W H)

def budget {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) (k t : ℕ) :=
  if MidMatch (pad a) then 5+2*k+t else 0

private theorem empty_mid (W H : ℕ) : MidMatch (pad (emptyCells W H)) := by
  have all (i : Fin (W+2)) (j : Fin (H+2)) :
      (pad (emptyCells W H)).cell i j = (.BLANK,.id) := by
    dsimp only [pad,emptyCells]
    split <;> rfl
  constructor
  · intro x hx y; simp only [TileGrid.cellDelta,all]; rfl
  · intro x y hy; simp only [TileGrid.cellDelta,all]; rfl

theorem compiled_valid {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) :
    (compileGrid a).Matching ∧ BlankFrame (compileGrid a) := by
  unfold compileGrid
  split
  · exact ⟨(midMatch_iff _).mp (by assumption),pad_frame _⟩
  · exact ⟨(midMatch_iff _).mp (empty_mid W H),pad_frame _⟩

/-- All raw arrays and budgets, including invalid input and empty arrays.
    This theorem reduces the finite mask problem. NP-hardness of the
    source problem is not presumed and is not a conclusion here. -/
theorem raw_to_lattice {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) (k t : ℕ) :
    let X := lifted (compileGrid a) k
    let b := budget a k t
    (rawOK a t ↔ ∃ L : List (RatHalfspace (3+k)), IsRatRelaxation X L ∧ L.length ≤ b) ∧
    (rawOK a t ↔ ∃ L : List (Halfspace (3+k)), IsRelaxation X L ∧ L.length ≤ b) := by
  dsimp only [rawOK,compileGrid,budget]
  by_cases h : MidMatch (pad a)
  · rw [ite_eq_left h,ite_eq_left h,and_iff_right h]
    have hm := (midMatch_iff _).mp h
    obtain ⟨hr,hq⟩ := framed_threshold (pad a) hm
      (φmin := -58200) (φmax := roof (W+2) (H+2)) (N := topZ (W+2) (H+2))
      (fun w hw => (phi_bound _ w hw).1) (fun w hw => (phi_bound _ w hw).2)
      (by unfold topZ;omega) (pad_frame _) k t
    have eq := (mask_equivalence _ hm (pad_frame _) t).trans hr
    exact ⟨eq,eq.trans hq⟩
  · rw [ite_eq_right h,ite_eq_right h]
    let G := pad (emptyCells W H)
    have hm : G.Matching := (midMatch_iff G).mp (empty_mid W H)
    have lo := (assembled_tiles_rc_exact_all_dims G hm
      (φmin := -58200) (φmax := roof (W+2) (H+2)) (N := topZ (W+2) (H+2))
      (fun w hw => (phi_bound _ w hw).1) (fun w hw => (phi_bound _ w hw).2)
      (by unfold topZ;omega) k).1
    have fail (L : List (Halfspace (3+k))) (hr : IsRelaxation (lifted G k) L)
        (hl : L.length ≤ 0) : False := by
      obtain ⟨C,_,hc⟩ := lo L hr
      omega
    constructor <;> constructor
    · exact fun ht => (h ht.1).elim
    · rintro ⟨L,hr,hl⟩
      exact (fail (L.map RatHalfspace.toReal) hr (by simpa using hl)).elim
    · exact fun ht => (h ht.1).elim
    · rintro ⟨L,hr,hl⟩
      exact (fail L hr hl).elim

theorem relaxation_hull {d : ℕ} {X : Set (Fin d → ℤ)} {L : List (Halfspace d)}
    (h : IsRelaxation X L) (z : Fin d → ℤ) :
    intVecToReal z ∈ convexHull ℝ (intVecToReal '' X) ↔ z ∈ X := by
  constructor
  · intro hz
    apply (h z).mp
    intro a ha
    have lin : IsLinearMap ℝ a.eval := by
      constructor
      · intro x y
        simp [Halfspace.eval,mul_add,Finset.sum_add_distrib]
      · intro c x
        simp only [Halfspace.eval,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    have sub : intVecToReal '' X ⊆ {w | a.eval w ≤ a.b} := by
      rintro _ ⟨y,hy,rfl⟩
      exact (h y).mpr hy a ha
    exact convexHull_min sub (convex_halfSpace_le lin a.b) hz
  · exact fun hm => subset_convexHull ℝ _ (Set.mem_image_of_mem _ hm)

private theorem cube {W H : ℕ} (G : TileGrid W H) (k : ℕ) :
    ∃ c : Fin (3+k) → ℤ, ∀ z : Fin (3+k) → ℤ,
      (∀ i, c i ≤ z i ∧ z i ≤ c i + 1) → z ∈ lifted G k := by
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
    exact ⟨a,b,c,d,(phi_bound G _ dom).2.trans h2.1, by unfold topZ;omega⟩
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
      change 0 ≤ z (Fin.last (3+k)) ∧ z (Fin.last (3+k)) ≤ 1 at h0
      unfold radius
      omega

theorem lift_span {W H : ℕ} (G : TileGrid W H) (k : ℕ) :
    vectorSpan ℝ (intVecToReal '' (lifted G k)) = ⊤ := by
  obtain ⟨c,hc⟩ := cube G k
  have c0 := hc c (fun i => ⟨le_rfl,by omega⟩)
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin (3+k))).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let z := fun j => c j + if j = i then (1:ℤ) else 0
  have z0 := hc z (by intro j; dsimp [z]; split <;> omega)
  have eq : (Pi.basisFun ℝ (Fin (3+k))) i = intVecToReal z -ᵥ intVecToReal c := by
    funext j
    simp [Pi.basisFun_apply,Pi.single_apply,intVecToReal,z]
  rw [eq]
  exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ z0) (Set.mem_image_of_mem _ c0)

/-- The output always meets the promise of the complexity question, including
    branches reached on malformed input. -/
theorem output_valid {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) (k : ℕ) :
    let X := lifted (compileGrid a) k
    X.Finite ∧ vectorSpan ℝ (intVecToReal '' X) = ⊤ ∧
      (∀ z : Fin (3+k) → ℤ, intVecToReal z ∈ convexHull ℝ (intVecToReal '' X) ↔ z ∈ X) ∧
      ∃ L : List (RatHalfspace (3+k)), IsRatRelaxation X L := by
  let G := compileGrid a
  obtain ⟨hm,_⟩ := compiled_valid a
  obtain ⟨U,hu,_⟩ := lift_size G k
  obtain ⟨L,hL,_⟩ := rcQ_upper_bound_all_dims (G.assembledRegularSubdiv hm)
    (N := topZ (W+2) (H+2)) (by norm_num) (Finset.Subset.refl _)
    (G.assembled_covers_grid hm) (radius (W+2) (H+2)) k
  have eq : IsRatRelaxation (lifted G k) L := hL
  have fin : (lifted G k).Finite := hu ▸ U.finite_toSet
  exact ⟨fin,lift_span G k,relaxation_hull (L := L.map RatHalfspace.toReal) eq,L,eq⟩

end AuditQ20
#print axioms AuditQ20.mask_equivalence
#print axioms AuditQ20.compiled_valid
#print axioms AuditQ20.raw_to_lattice

#print axioms AuditQ20.lift_span
#print axioms AuditQ20.output_valid

#print axioms AuditQ20.midMatch_iff
#print axioms AuditQ20.pad_frame
#print axioms AuditQ20.pad_core
#print axioms AuditQ20.phi_bound
#print axioms AuditQ20.lift_box
#print axioms AuditQ20.lift_size
#print axioms AuditQ20.padded_threshold

namespace AuditQ20
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Membership using only the input table, integer intervals and projection. -/
def scan {W H : ℕ} (G : TileGrid W H) : (k : ℕ) → (Fin (3+k) → ℤ) → Bool
  | 0, v => decide (0 ≤ v 0 ∧ v 0 ≤ (12*W : ℤ) ∧ 0 ≤ v 1 ∧ v 1 ≤ (12*H : ℤ) ∧
      G.globalPhi (v 0,v 1) ≤ v 2 ∧ v 2 ≤ topZ W H)
  | k+1, v => scan G k (fun i => v i.castSucc) &&
      decide (0 ≤ v (Fin.last (3+k)) ∧ v (Fin.last (3+k)) ≤ (2 * (radius W H+k) : ℤ))

theorem scan_iff {W H : ℕ} (G : TileGrid W H) (k : ℕ) (x : Fin (3+k) → ℤ) :
    scan G k x = true ↔ x ∈ lifted G k := by
  induction k with
  | zero =>
    rw [scan,decide_eq_true_eq]
    change _ ↔ 0 ≤ x 0 ∧ x 0 ≤ (↑(12*W : ℕ) : ℤ) ∧ 0 ≤ x 1 ∧
      x 1 ≤ (↑(12*H : ℕ) : ℤ) ∧ G.globalPhi (x 0,x 1) ≤ x 2 ∧ x 2 ≤ topZ W H
    norm_num
  | succ k ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq,ih]
    change _ ↔ (fun i : Fin (3+k) => x i.castSucc) ∈ lifted G k ∧
      0 ≤ x (Fin.last (3+k)) ∧ x (Fin.last (3+k)) ≤ (2 * (↑(radius W H+k : ℕ)) : ℤ)
    rw [Nat.cast_add]

def decode (d r : ℕ) (i : Fin ((2*r+1)^d)) : Fin d → ℤ :=
  fun j => ((finFunctionFinEquiv.symm i j).val : ℤ) - r

def searchList {W H : ℕ} (G : TileGrid W H) (k : ℕ) : List (Fin (3+k) → ℤ) :=
  (List.ofFn (decode (3+k) (2*(radius W H+k)))).filter (scan G k)

theorem search_spec {W H : ℕ} (G : TileGrid W H) (k : ℕ) :
    (searchList G k).Nodup ∧
    (searchList G k).length ≤ (4*(radius W H+k)+1)^(3+k) ∧
    ∀ z, z ∈ searchList G k ↔ z ∈ lifted G k := by
  let r := 2*(radius W H+k)
  refine ⟨List.Nodup.filter _ (List.nodup_ofFn.mpr ?_),?_,?_⟩
  · intro a b he
    apply finFunctionFinEquiv.symm.injective
    funext i
    apply Fin.ext
    have eq := congrFun he i
    dsimp only [decode] at eq
    omega
  · apply (List.length_filter_le _ _).trans
    rw [List.length_ofFn,show 2*(2*(radius W H+k))+1 = 4*(radius W H+k)+1 by omega]
  · intro z
    rw [searchList,List.mem_filter,scan_iff]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    have hb (i : Fin (3+k)) : |z i| ≤ (r:ℤ) := by
      have h' := lift_box G k z h i
      dsimp [r]; omega
    let a (i : Fin (3+k)) : Fin (2*r+1) :=
      ⟨(z i + r).toNat,by have := abs_le.mp (hb i); omega⟩
    apply List.mem_ofFn.mpr
    refine ⟨finFunctionFinEquiv a,?_⟩
    funext i
    simp only [decode,Equiv.symm_apply_apply]
    have := abs_le.mp (hb i)
    dsimp [a,r] at *
    omega

def explicitList {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) (k : ℕ) :=
  searchList (compileGrid a) k

theorem explicit_reduction {W H : ℕ} (a : Fin W → Fin H → TileKind × Sym8) (k t : ℕ) :
    let X := {z | z ∈ explicitList a k}
    let b := budget a k t
    (explicitList a k).Nodup ∧
    (explicitList a k).length ≤ (4*(radius (W+2) (H+2)+k)+1)^(3+k) ∧
    (rawOK a t ↔ ∃ L : List (RatHalfspace (3+k)), IsRatRelaxation X L ∧ L.length ≤ b) ∧
    (rawOK a t ↔ ∃ L : List (Halfspace (3+k)), IsRelaxation X L ∧ L.length ≤ b) := by
  intro X b
  obtain ⟨hn,hs,he⟩ := search_spec (compileGrid a) k
  have eq : X = lifted (compileGrid a) k := Set.ext he
  refine ⟨hn,hs,?_⟩
  rw [eq]
  exact raw_to_lattice a k t
end AuditQ20
#print axioms AuditQ20.scan_iff
#print axioms AuditQ20.search_spec
#print axioms AuditQ20.explicit_reduction

namespace AuditQ20
open AHSQ19
set_option autoImplicit false
set_option maxHeartbeats 1400000

/- The occurrences of each variable form one orbit. Slot names may repeat
   a variable even inside the same original clause. -/
variable {I : Type*} {n m : ℕ}

def cyclicSAT (cl : I → Fin m) (s : I → Bool) (σ : Equiv.Perm I) : Prop :=
  ∃ b : I → Bool, (∀ i, b i = b (σ i)) ∧ ∀ j, ∃ i, cl i = j ∧ b i = s i

private def sameBit (x s : Bool) : Bool := if s then x else !x

private theorem sb_true (x s : Bool) : sameBit x s = true ↔ x = s := by
  cases x <;> cases s <;> decide

private theorem sb_false (x s : Bool) : sameBit x s = false ↔ x = (!s) := by
  cases x <;> cases s <;> decide

private theorem close_cycle [Fintype I] (σ : Equiv.Perm I) (b : I → Bool)
    (h : ∀ i, b i = true → b (σ i) = true) : ∀ i, b i = b (σ i) := by
  let f : {i // b i = true} → {i // b i = true} := fun i => ⟨σ i.val,h i.val i.property⟩
  have inj : Function.Injective f :=
    fun _ _ he => Subtype.ext (σ.injective (congrArg Subtype.val he))
  intro i
  have rev (hi : b (σ i) = true) : b i = true := by
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj ⟨σ i,hi⟩
    have je : j.val = i := σ.injective (congrArg Subtype.val hj)
    exact je ▸ j.property
  specialize h i
  cases h0 : b i <;> cases h1 : b (σ i) <;> first | rfl | simp [h0,h1] at h rev

variable [Fintype I] [DecidableEq I] (e : I ≃ Fin n) (cl : I → Fin m) (s : I → Bool) (σ : Equiv.Perm I)
  (len : I × Fin 3 → ℕ) (hlen : ∀ r, 1 ≤ len r)

def splitModel (e : I ≃ Fin n) (cl : I → Fin m) (s : I → Bool) (σ : Equiv.Perm I)
    (len : I × Fin 3 → ℕ) (hlen : ∀ r, 1 ≤ len r) : TiledSATModel n (m+n) (I × Fin 3) where
  varOf r := e r.1
  polOf r := if r.2 = 0 then true else if r.2 = 1 then !(s r.1) else s r.1
  clauseOf r := finSumFinEquiv
    (if r.2 = 0 then Sum.inl (cl r.1) else
      Sum.inr (e (if r.2 = 1 then r.1 else σ.symm r.1)))
  armLen := len
  armLen_pos := hlen

theorem split_sat :
    cyclicSAT cl s σ ↔ (splitModel e cl s σ len hlen).IsSat := by
  constructor
  · rintro ⟨b,hb,hs⟩
    refine ⟨fun a => sameBit (b (e.symm a)) (s (e.symm a)),?_⟩
    intro j
    obtain ⟨l,rfl⟩ := (finSumFinEquiv (m:=m) (n:=n)).surjective j
    cases l with
    | inl j =>
      obtain ⟨i,hi,hsi⟩ := hs j
      exact ⟨(i,0), by simp [splitModel,hi], by simpa [splitModel,sb_true] using hsi⟩
    | inr x =>
      obtain ⟨i,rfl⟩ := e.surjective x
      cases he : b i with
      | false =>
        exact ⟨(i,1), by simp [splitModel], by simp [splitModel,sameBit,he]⟩
      | true =>
        have he' : b (σ i) = true := (hb i).symm.trans he
        exact ⟨(σ i,2),by simp [splitModel],by simp [splitModel,sameBit,he']⟩
  · rintro ⟨a,ha⟩
    refine ⟨fun i => sameBit (a (e i)) (s i),close_cycle σ _ ?_,?_⟩
    · intro i hi
      obtain ⟨⟨r,t⟩,hr,hv⟩ := ha (finSumFinEquiv (.inr (e i) : Fin m ⊕ Fin n))
      have he := finSumFinEquiv.injective hr
      fin_cases t <;> simp [splitModel] at he hv
      · subst r
        exact False.elim (Bool.false_ne_true (((sb_false _ _).mpr hv).symm.trans hi))
      · have hr' : r = σ i := by simpa using congrArg σ he
        subst r
        exact (sb_true _ _).mpr hv
    · intro j
      obtain ⟨⟨r,t⟩,hr,hv⟩ := ha (finSumFinEquiv (.inl j : Fin m ⊕ Fin n))
      have he := finSumFinEquiv.injective hr
      fin_cases t <;> simp [splitModel] at he hv
      refine ⟨r,he,?_⟩
      dsimp only
      rw [hv]
      cases s r <;> rfl

theorem split_complete : ModelComplete (splitModel e cl s σ len hlen) := by
  let edge : I × Fin 3 → Fin 8 := fun r =>
    if r.2 = 0 then 0 else if r.2 = 1 then (if s r.1 then 5 else 2)
    else (if s r.1 then 2 else 5)
  refine ⟨edge,?_,?_⟩
  · rintro ⟨i,a⟩
    fin_cases a <;> cases hs : s i <;> simp [edge,splitModel,hs]
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hi : i = j := e.injective he
    subst j
    fin_cases a <;> fin_cases b <;> cases hs : s i <;> simp [edge,hs]

theorem split_cover :
    let M := splitModel e cl s σ len hlen
    cyclicSAT cl s σ ↔ ∃ L : List (AdmFace n (m+n) M), IsUncovCover M L ∧
      L.length ≤ 4*n + ∑ r, len r := by
  exact (split_sat e cl s σ len hlen).trans
    (pigeonhole_sat_iff_faceCover _ (split_complete e cl s σ len hlen))
end AuditQ20
#print axioms AuditQ20.split_sat
#print axioms AuditQ20.split_complete
#print axioms AuditQ20.split_cover

namespace AuditQ20
open AHSQ19
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {I : Type*} [Fintype I] [DecidableEq I] {n m : ℕ}
  (e : I ≃ Fin n) (cl : I → Fin m) (s : I → Bool) (σ : Equiv.Perm I)
  (len : I × Fin 3 → ℕ) (hlen : ∀ r, 1 ≤ len r)

theorem split_degrees :
    let M := splitModel e cl s σ len hlen
    ∀ i, (∀ a, M.varOf (i,a) = e i) ∧
      (Finset.univ.filter (fun a => M.polOf (i,a) = true)).card = 2 ∧
      (Finset.univ.filter (fun a => M.polOf (i,a) = false)).card = 1 := by
  intro M i
  refine ⟨fun _ => rfl,?_⟩
  dsimp [M,splitModel]
  have count (v : Bool) :
      (Finset.univ.filter (fun a : Fin 3 =>
        (if a = 0 then true else if a = 1 then !v else v) = true)).card = 2 ∧
      (Finset.univ.filter (fun a : Fin 3 =>
        (if a = 0 then true else if a = 1 then !v else v) = false)).card = 1 := by
    cases v <;> decide
  exact count (s i)

theorem split_simple (hne : ∀ i, σ i ≠ i) :
    let M := splitModel e cl s σ len hlen
    Function.Injective (fun r => (M.varOf r,M.clauseOf r)) := by
  intro M
  rintro ⟨i,a⟩ ⟨j,b⟩ hab
  have hi : i = j := e.injective (congrArg Prod.fst hab)
  subst j
  have hj := finSumFinEquiv.injective (congrArg Prod.snd hab)
  have neq : σ.symm i ≠ i := by
    intro h
    apply hne i
    exact (show i = σ i by simpa using congrArg σ h).symm
  fin_cases a <;> fin_cases b <;> simp [neq,Ne.symm neq] at hj ⊢

/-- Split every slot into three. The two auxiliaries are in a new
two-literal clause, with opposite signs before the Boolean change of variables. -/
def tripleCycle (π : Equiv.Perm I) : Equiv.Perm (I × Fin 3) where
  toFun r := if r.2 = 0 then (r.1,1) else if r.2 = 1 then (r.1,2) else (π r.1,0)
  invFun r := if r.2 = 0 then (π.symm r.1,2) else if r.2 = 1 then (r.1,0) else (r.1,1)
  left_inv := by rintro ⟨i,a⟩; fin_cases a <;> simp
  right_inv := by rintro ⟨i,a⟩; fin_cases a <;> simp

omit [Fintype I] [DecidableEq I] in
theorem triple_free (π : Equiv.Perm I) (r : I × Fin 3) : tripleCycle π r ≠ r := by
  rcases r with ⟨i,a⟩
  fin_cases a <;> simp [tripleCycle]

def tripleClause (e : I ≃ Fin n) (cl : I → Fin m) (r : I × Fin 3) : Fin (m+n) :=
  finSumFinEquiv (if r.2 = 0 then Sum.inl (cl r.1) else Sum.inr (e r.1))

def tripleSign (s : I → Bool) (r : I × Fin 3) : Bool :=
  if r.2 = 0 then s r.1 else decide (r.2 = 1)

omit [Fintype I] [DecidableEq I] in
theorem triple_sat :
    cyclicSAT cl s σ ↔ cyclicSAT (tripleClause e cl) (tripleSign s) (tripleCycle σ) := by
  constructor
  · rintro ⟨b,hb,hs⟩
    refine ⟨fun r => b r.1,?_,?_⟩
    · rintro ⟨i,a⟩
      fin_cases a <;> simp [tripleCycle]
      exact hb i
    · intro j
      obtain ⟨l,rfl⟩ := (finSumFinEquiv (m:=m) (n:=n)).surjective j
      cases l with
      | inl j =>
        obtain ⟨i,hi,hsi⟩ := hs j
        exact ⟨(i,0), by simp [tripleClause,hi],by simp [tripleSign,hsi]⟩
      | inr x =>
        obtain ⟨i,rfl⟩ := e.surjective x
        cases hi : b i with
        | false => exact ⟨(i,2), by simp [tripleClause],by simp [tripleSign,hi]⟩
        | true => exact ⟨(i,1), by simp [tripleClause],by simp [tripleSign,hi]⟩
  · rintro ⟨b,hb,hs⟩
    refine ⟨fun i => b (i,0),?_,?_⟩
    · intro i
      have h0 : b (i,0) = b (i,1) := hb (i,0)
      have h1 : b (i,1) = b (i,2) := hb (i,1)
      have h2 : b (i,2) = b (σ i,0) := hb (i,2)
      exact h0.trans (h1.trans h2)
    · intro j
      obtain ⟨⟨i,k⟩,hi,hsi⟩ := hs (finSumFinEquiv (.inl j : Fin m ⊕ Fin n))
      have h' := finSumFinEquiv.injective hi
      fin_cases k <;> simp at h'
      exact ⟨i,h',hsi⟩
end AuditQ20
#print axioms AuditQ20.split_degrees
#print axioms AuditQ20.split_simple
#print axioms AuditQ20.triple_free
#print axioms AuditQ20.triple_sat

namespace AuditQ20
open AHSQ19
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {I : Type*} {n m : ℕ}

/-- Each orbit is one variable, with repetitions allowed in the input. -/
def namedSAT {V : Type*} (v : I → V) (cl : I → Fin m) (s : I → Bool) : Prop :=
  ∃ a : V → Bool, ∀ j, ∃ i, cl i = j ∧ a (v i) = s i

theorem named_cycle {V : Type*} (v : I → V) (cl : I → Fin m) (s : I → Bool)
    (σ : Equiv.Perm I) (hs : ∀ i, v (σ i) = v i)
    (ht : ∀ i j, v i = v j → ∃ r : ℕ, (σ^[r]) i = j) :
    namedSAT v cl s ↔ cyclicSAT cl s σ := by
  classical
  constructor
  · rintro ⟨a,h⟩
    exact ⟨fun i => a (v i),fun i => congrArg a (hs i).symm,h⟩
  · rintro ⟨b,hb,h⟩
    have same (i j : I) (he : v i = v j) : b i = b j := by
      obtain ⟨r,rfl⟩ := ht i j he
      clear he
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply',← hb]; exact ih
    let a := fun x => if hx : ∃ i, v i = x then b (Classical.choose hx) else false
    refine ⟨a,?_⟩
    intro j
    obtain ⟨i,hi,hv⟩ := h j
    refine ⟨i,hi,?_⟩
    have hx : ∃ l, v l = v i := ⟨i,rfl⟩
    dsimp [a]
    rw [dite_eq_left hx]
    exact (same _ _ (Classical.choose_spec hx)).trans hv

def size23 [Fintype I] (cl : I → Fin m) : Prop :=
  ∀ j, (Finset.univ.filter (fun i => cl i = j)).card ∈ ({2,3} : Finset ℕ)

variable [Fintype I] [DecidableEq I]
  (e : I ≃ Fin n) (cl : I → Fin m) (s : I → Bool) (σ : Equiv.Perm I)
  (len : I × Fin 3 → ℕ) (hlen : ∀ r, 1 ≤ len r)

theorem split_arity (h : size23 cl) : size23 (splitModel e cl s σ len hlen).clauseOf := by
  intro j
  obtain ⟨l,rfl⟩ := (finSumFinEquiv (m:=m) (n:=n)).surjective j
  cases l with
  | inl j =>
    have he : (Finset.univ.filter (fun r => (splitModel e cl s σ len hlen).clauseOf r =
        finSumFinEquiv (.inl j : Fin m ⊕ Fin n))) =
        (Finset.univ.filter (fun i => cl i = j)).image (fun i => (i,(0:Fin 3))) := by
      ext ⟨i,a⟩
      simp only [Finset.mem_filter,splitModel,finSumFinEquiv.injective.eq_iff]
      fin_cases a <;> simp
    rw [he,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)]
    exact h j
  | inr x =>
    obtain ⟨i,rfl⟩ := e.surjective x
    have he : (Finset.univ.filter (fun r => (splitModel e cl s σ len hlen).clauseOf r =
        finSumFinEquiv (.inr (e i) : Fin m ⊕ Fin n))) = {(i,1),(σ i,2)} := by
      ext ⟨l,a⟩
      have hiff : σ.symm l = i ↔ l = σ i := by
        constructor
        · intro hl; simpa using congrArg σ hl
        · rintro rfl; simp
      simp only [Finset.mem_filter,splitModel,finSumFinEquiv.injective.eq_iff]
      fin_cases a <;> simp [hiff]
    rw [he]
    simp

theorem triple_arity (h : size23 cl) : size23 (tripleClause e cl) := by
  intro j
  obtain ⟨l,rfl⟩ := (finSumFinEquiv (m:=m) (n:=n)).surjective j
  cases l with
  | inl j =>
    have he : (Finset.univ.filter (fun r => tripleClause e cl r =
        finSumFinEquiv (.inl j : Fin m ⊕ Fin n))) =
        (Finset.univ.filter (fun i => cl i = j)).image (fun i => (i,(0:Fin 3))) := by
      ext ⟨i,a⟩
      simp only [Finset.mem_filter,tripleClause,finSumFinEquiv.injective.eq_iff]
      fin_cases a <;> simp
    rw [he,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)]
    exact h j
  | inr x =>
    obtain ⟨i,rfl⟩ := e.surjective x
    have he : (Finset.univ.filter (fun r => tripleClause e cl r =
        finSumFinEquiv (.inr (e i) : Fin m ⊕ Fin n))) = {(i,1),(i,2)} := by
      ext ⟨l,a⟩
      simp only [Finset.mem_filter,tripleClause,finSumFinEquiv.injective.eq_iff]
      fin_cases a <;> simp
    rw [he]
    simp

def occurrenceModel (e : I ≃ Fin n) (cl : I → Fin m) (s : I → Bool)
    (σ : Equiv.Perm I) (L : (I × Fin 3) × Fin 3 → ℕ) (hL : ∀ r, 1 ≤ L r) :=
  splitModel ((e.prodCongr (Equiv.refl (Fin 3))).trans finProdFinEquiv)
    (tripleClause e cl) (tripleSign s) (tripleCycle σ) L hL

theorem occurrence_form (L : (I × Fin 3) × Fin 3 → ℕ) (hL : ∀ r, 1 ≤ L r)
    (h : size23 cl) :
    let M := occurrenceModel e cl s σ L hL
    size23 M.clauseOf ∧ Function.Injective (fun r => (M.varOf r,M.clauseOf r)) ∧
      ModelComplete M ∧ (∀ i,
        (Finset.univ.filter (fun a => M.polOf (i,a) = true)).card = 2 ∧
        (Finset.univ.filter (fun a => M.polOf (i,a) = false)).card = 1) := by
  let E := (e.prodCongr (Equiv.refl (Fin 3))).trans finProdFinEquiv
  exact ⟨split_arity E _ _ _ _ _ (triple_arity e cl h),split_simple E _ _ _ L hL
    (triple_free σ),split_complete E _ _ _ L hL,
    fun i => (split_degrees E (tripleClause e cl) (tripleSign s) (tripleCycle σ) L hL i).2⟩

theorem occurrence_cover (L : (I × Fin 3) × Fin 3 → ℕ) (hL : ∀ r, 1 ≤ L r) :
    let M := occurrenceModel e cl s σ L hL
    cyclicSAT cl s σ ↔ ∃ C : List (AdmFace _ _ M),
      IsUncovCover M C ∧ C.length ≤ 4*(n*3) + ∑ r, L r :=
  (triple_sat e cl s σ).trans (split_cover _ _ _ _ L hL)
end AuditQ20
#print axioms AuditQ20.named_cycle
#print axioms AuditQ20.split_arity
#print axioms AuditQ20.triple_arity
#print axioms AuditQ20.occurrence_form
#print axioms AuditQ20.occurrence_cover

namespace AuditQ20
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Arbitrary signed incidences in cyclic order, with no bound on
    occurrences per variable. Only the geometric interface is a premise. -/
theorem occurrence_threshold {I V : Type*} [Fintype I] [DecidableEq I]
    {n m W H : ℕ} (e : I ≃ Fin n) (v : I → V) (cl : I → Fin m) (s : I → Bool)
    (σ : Equiv.Perm I) (hs : ∀ i, v (σ i) = v i)
    (ht : ∀ i j, v i = v j → ∃ r : ℕ, (σ^[r]) i = j)
    (L : (I × Fin 3) × Fin 3 → ℕ) (hL : ∀ r, 1 ≤ L r)
    (a : Fin W → Fin H → TileKind × Sym8) (hc : MidMatch (pad a))
    (D : Routing (occurrenceModel e cl s σ L hL)
      ((pad a).assembledRegularSubdiv ((midMatch_iff _).mp hc))) (k : ℕ) :
    let X := lifted (pad a) k
    let t := D.forced.card + (4*(n*3) + ∑ r, L r)
    (namedSAT v cl s ↔ ∃ Q : List (RatHalfspace (3+k)),
      IsRatRelaxation X Q ∧ Q.length ≤ 5+2*k+t) ∧
    (namedSAT v cl s ↔ ∃ Q : List (Halfspace (3+k)),
      IsRelaxation X Q ∧ Q.length ≤ 5+2*k+t) := by
  have hm : namedSAT v cl s ↔ (occurrenceModel e cl s σ L hL).IsSat :=
    (named_cycle v cl s σ hs ht).trans ((triple_sat e cl s σ).trans
      (split_sat _ _ _ _ L hL))
  obtain ⟨hq,hr⟩ := padded_threshold _ a hc D k
  exact ⟨hm.trans hq,hm.trans hr⟩
end AuditQ20
#print axioms AuditQ20.occurrence_threshold

#print axioms AuditQ20.hit_iff
#print axioms AuditQ20.relaxation_hull
end

/- Paper 6 -/
section
/- Supplement 6 · 2026-12-21. Published prerequisites are unchanged. -/
section
/- Addendum for the *released* AHS C10 definitions.  No shadow definitions.
   Compiled after the unchanged Defs, Parallel, Prop9 and Main modules. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AuditC10
open AHSC10

/-- Overlap between the test set and X is completely immaterial. -/
theorem erase_inside (X Y : Finset Z3) : rcOn3 X Y = rcOn3 X (Y \ X) := by
  have step (k : ℕ) (P : Fin k → Halfspace3) :
      Separates3 X Y P ↔ Separates3 X (Y \ X) P := by
    constructor
    · exact fun h => ⟨h.1, fun y hy hno => h.2 y (Finset.mem_sdiff.mp hy).1 hno⟩
    · exact fun h => ⟨h.1, fun y hy hno => h.2 y (Finset.mem_sdiff.mpr ⟨hy,hno⟩) hno⟩
  unfold rcOn3
  congr 1
  ext k
  change (∃ P : Fin k → Halfspace3, Separates3 X Y P) ↔
    ∃ P : Fin k → Halfspace3, Separates3 X (Y \ X) P
  exact exists_congr (step k)

/-- The coordinate formula in the artifact is the real convex hull. -/
theorem hull_iff (X : Finset Z3) (z : R3) :
    InConv3 X z ↔ z ∈ convexHull ℝ (ofZ3 '' (X : Set Z3)) := by
  classical
  constructor
  · rintro ⟨w,hw,hone,hx,hy,hz⟩
    have pt : ∑ x ∈ X, w x • ofZ3 x = z := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact hx
      · rw [Prod.snd_sum]
        apply Prod.ext
        · rw [Prod.fst_sum]
          exact hy
        · rw [Prod.snd_sum]
          exact hz
    have hc : X.centerMass w ofZ3 ∈ convexHull ℝ (ofZ3 '' (X : Set Z3)) :=
      X.centerMass_mem_convexHull hw (by rw [hone]; norm_num) (fun x h => ⟨x,h,rfl⟩)
    simpa only [Finset.centerMass,hone,inv_one,one_smul,pt] using hc
  · intro h
    have inj : Function.Injective ofZ3 := by
      rintro ⟨a,b,c⟩ ⟨d,e,f⟩
      simp [ofZ3]
    rw [← Finset.coe_image] at h
    obtain ⟨w,hw,hone,pt⟩ := Finset.mem_convexHull'.mp h
    rw [Finset.sum_image inj.injOn] at hone pt
    refine ⟨fun x => w (ofZ3 x),fun x hx => hw _ (Finset.mem_image_of_mem ofZ3 hx),hone,?_⟩
    rw [← pt, Prod.fst_sum, Prod.snd_sum, Prod.fst_sum, Prod.snd_sum]
    exact ⟨rfl,rfl,rfl⟩

private theorem separate (X : Finset Z3) (hl : LatticeConvex3 X) (p : Z3) (hp : p ∉ X) :
    ∃ h : Halfspace3, (∀ x ∈ X, h.sat (ofZ3 x)) ∧ ¬ h.sat (ofZ3 p) := by
  have out : ofZ3 p ∉ convexHull ℝ (ofZ3 '' (X : Set Z3)) :=
    fun h => hp ((hl p).mp ((hull_iff X _).mpr h))
  obtain ⟨f,b,hb,hp'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((X.finite_toSet.image ofZ3).isClosed_convexHull ℝ) out
  let a : R3 := (f (1,0,0),f (0,1,0),f (0,0,1))
  have pair (z : R3) : dot3 a z = f z := by
    have dec : z.1 • ((1,0,0) : R3) + z.2.1 • ((0,1,0) : R3) +
        z.2.2 • ((0,0,1) : R3) = z := by
      rcases z with ⟨x,y,t⟩
      ext <;> simp
    have eq := congrArg (fun y => f y) dec
    simpa only [map_add,map_smul,smul_eq_mul,mul_comm,dot3,a] using eq
  refine ⟨⟨a,b⟩,?_,?_⟩
  · intro x hx
    change dot3 a (ofZ3 x) ≤ b
    rw [pair]
    exact (hb _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)).le
  · change ¬ dot3 a (ofZ3 p) ≤ b
    rw [pair]
    exact not_le.mpr hp'

private def walls (t : ℕ) : Fin 6 → Halfspace3 :=
  ![⟨(1,0,0),t⟩,⟨(-1,0,0),t⟩,⟨(0,1,0),t⟩,
    ⟨(0,-1,0),t⟩,⟨(0,0,1),t⟩,⟨(0,0,-1),t⟩]

private theorem walls_iff (t : ℕ) (x : Z3) :
    InPoly3 (walls t) (ofZ3 x) ↔ x ∈ Box3 t := by
  rw [mem_Box3]
  simp [InPoly3,Fin.forall_fin_succ,walls,Halfspace3.sat,dot3,ofZ3]
  norm_cast
  omega

theorem enclosed (X : Finset Z3) : ∃ t : ℕ, 0 < t ∧ X ⊆ Box3 t := by
  let rad : Z3 → ℕ := fun x => x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs
  refine ⟨X.sup rad + 1, Nat.succ_pos _, ?_⟩
  intro x hx
  rw [mem_Box3]
  have hr : rad x ≤ X.sup rad := Finset.le_sup hx
  dsimp only [rad] at hr ⊢
  omega

/-- No full dimension, structural theorem or prior polyhedron required. -/
theorem poly_of_latticeConvex (X : Finset Z3) (hl : LatticeConvex3 X) :
    ∃ k : ℕ, ∃ P : Fin k → Halfspace3, IsRelaxation3 X P := by
  classical
  obtain ⟨t,_,ht⟩ := enclosed X
  let Y := Box3 t \ X
  have sep (y : ↥Y) := separate X hl y.val (Finset.mem_sdiff.mp y.property).2
  choose h hh using sep
  let e := Fintype.equivFin (Fin 6 ⊕ ↥Y)
  let f : Fin 6 ⊕ ↥Y → Halfspace3 := Sum.elim (walls t) h
  refine ⟨_,fun i => f (e.symm i),?_⟩
  intro z
  constructor
  · intro hP
    have good (a : Fin 6 ⊕ ↥Y) : (f a).sat (ofZ3 z) := by
      simpa only [e.symm_apply_apply] using hP (e a)
    have hb := (walls_iff t z).mp (fun i => good (.inl i))
    by_contra hno
    let y : ↥Y := ⟨z,Finset.mem_sdiff.mpr ⟨hb,hno⟩⟩
    exact (hh y).2 (good (.inr y))
  · intro hz i
    change (f (e.symm i)).sat (ofZ3 z)
    cases e.symm i with
    | inl j => exact (walls_iff t z).mpr (ht hz) j
    | inr y => exact (hh y).1 z hz

/-- Original finite-certificate conclusion with one remaining structural input. -/
theorem finite_certificate (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (hs : AverkovSchymura3DStructure X) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y := by
  obtain ⟨Y,dis,eq⟩ := ahs_conjecture_10_resolved X hf hl (poly_of_latticeConvex X hl) hs
  exact ⟨Y,dis,eq.symm⟩

theorem local_eq (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (hs : AverkovSchymura3DStructure X) :
    rcLoc3 X = rc3 X ∧
    sSup {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = m} = rc3 X :=
  ahs_conjecture_10_rcLoc_eq_rc X hf hl (poly_of_latticeConvex X hl) hs

/-- The positive-box maximum, exterior finite-test maximum, and the archive's
    supremum (boxes including radius zero) agree, even before applying hAS. -/
theorem positive_boxes (X : Finset Z3) (hl : LatticeConvex3 X) :
    IsGreatest {m : ℕ | ∃ t : ℕ, 0 < t ∧ m = rcOn3 X (Box3 t)} (rcLoc3 X) ∧
    IsGreatest {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ m = rcOn3 X Y} (rcLoc3 X) ∧
    rcLoc3 X ≤ rc3 X := by
  classical
  obtain ⟨k,P,hP⟩ := poly_of_latticeConvex X hl
  have bound (Y : Finset Z3) : rcOn3 X Y ≤ rc3 X := by
    unfold rcOn3 rc3
    apply le_csInf
    · exact ⟨k,P,hP⟩
    · rintro j ⟨Q,hQ⟩
      exact Nat.sInf_le ⟨Q,isRelaxation_imp_separates hQ⟩
  have mono {Y Z : Finset Z3} (h : Y ⊆ Z) : rcOn3 X Y ≤ rcOn3 X Z := by
    unfold rcOn3
    apply le_csInf
    · exact ⟨k,P,isRelaxation_imp_separates hP⟩
    · rintro j ⟨Q,hQ⟩
      exact Nat.sInf_le ⟨Q,hQ.1,fun y hy hno => hQ.2 y (h hy) hno⟩
  have cap : ∃ n : ℕ, ∀ Y : Finset Z3, rcOn3 X Y ≤ n := ⟨rc3 X,bound⟩
  let m := Nat.find cap
  have top : ∀ Y : Finset Z3, rcOn3 X Y ≤ m := Nat.find_spec cap
  have got : ∃ Y : Finset Z3, m ≤ rcOn3 X Y := by
    by_contra! hn
    have prev : ∀ Y : Finset Z3, rcOn3 X Y ≤ m - 1 := fun Y => by
      have := hn Y
      omega
    have hle : m ≤ m - 1 := Nat.find_min' cap prev
    have := hn ∅
    omega
  obtain ⟨Y,hY⟩ := got
  obtain ⟨t,ht,inc⟩ := enclosed Y
  have best : m = rcOn3 X (Box3 t) := le_antisymm (hY.trans (mono inc)) (top _)
  have same : rcLoc3 X = m := by
    unfold rcLoc3
    have hm : m ∈ {n : ℕ | ∃ u : ℕ, n = rcOn3 X (Box3 u)} := ⟨t,best⟩
    have hub : ∀ n ∈ {n : ℕ | ∃ u : ℕ, n = rcOn3 X (Box3 u)}, n ≤ m := by
      rintro n ⟨u,rfl⟩
      exact top _
    exact le_antisymm (csSup_le ⟨m,hm⟩ hub) (le_csSup ⟨m,hub⟩ hm)
  rw [same]
  refine ⟨⟨⟨t,ht,best⟩,?_⟩,⟨⟨Box3 t \ X,?_,best.trans (erase_inside X _)⟩,?_⟩,
    best.le.trans (bound _)⟩
  · rintro n ⟨u,_,rfl⟩
    exact top _
  · exact fun y hy => (Finset.mem_sdiff.mp hy).2
  · rintro n ⟨Z,_,rfl⟩
    exact top _

/-- Original finite-witness formulation iff local equality.
    This equivalence itself needs no case classification. -/
theorem exact_question (X : Finset Z3) (hl : LatticeConvex3 X) :
    (∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y) ↔ rcLoc3 X = rc3 X := by
  obtain ⟨_,⟨⟨Y,dis,best⟩,hb⟩,hle⟩ := positive_boxes X hl
  constructor
  · rintro ⟨Z,hZ,h⟩
    exact le_antisymm hle (hb ⟨Z,hZ,h⟩)
  · intro hr
    exact ⟨Y,dis,hr.symm.trans best⟩


/- A planar slice at z = 0.  Its observer set here counts only points in that plane.
The two extra halfspaces used internally to enforce z = 0 are never charged to the
planar problem, because its tests already have z = 0. -/
def base0 (X : Finset Z3) : Finset Z3 := X.filter (fun z => z.2.2 = 0)

def planarObservers (X : Finset Z3) : Set Z3 :=
  {y | y.2.2 = 0 ∧ IsObserver3 (base0 X) y}

noncomputable def planarCount (X : Finset Z3) : ℕ :=
  sInf {k : ℕ | ∃ P : Fin k → Halfspace3, ∀ z : Z3, z.2.2 = 0 →
    (InPoly3 P (ofZ3 z) ↔ z ∈ X)}

private def walls0 (i : Fin 2) : Halfspace3 :=
  if i = 0 then ⟨(0,0,1),0⟩ else ⟨(0,0,-1),0⟩

private theorem walls0_iff (z : Z3) : InPoly3 walls0 (ofZ3 z) ↔ z.2.2 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    norm_num [walls0,Halfspace3.sat,dot3,ofZ3] at h0 h1
    exact_mod_cast le_antisymm h0 h1
  · intro hz i
    fin_cases i <;> norm_num [walls0,Halfspace3.sat,dot3,ofZ3,hz]

theorem convex_base0 (X : Finset Z3) (hl : LatticeConvex3 X) :
    LatticeConvex3 (base0 X) := by
  intro z
  constructor
  · intro hz
    have hw : ∀ a ∈ base0 X, InPoly3 walls0 (ofZ3 a) :=
      fun a ha => (walls0_iff a).mpr (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨(hl z).mp
      (inConv3_trans (fun _ ha => inConv3_mem (Finset.mem_filter.mp ha).1) hz),
      (walls0_iff z).mp (inConv3_poly_mem hw hz)⟩
  · exact inConv3_mem

/-- Project the very same list of inequalities into the plane. -/
theorem planar_test (X : Finset Z3) (hl : LatticeConvex3 X)
    {k : ℕ} (P : Fin k → Halfspace3)
    (hx : ∀ x ∈ base0 X, InPoly3 P (ofZ3 x))
    (ho : ∀ y ∈ planarObservers X, ¬ InPoly3 P (ofZ3 y)) :
    ∀ z : Z3, z.2.2 = 0 → (InPoly3 P (ofZ3 z) ↔ z ∈ X) := by
  let e := Fintype.equivFin (Fin k ⊕ Fin 2)
  let f : Fin k ⊕ Fin 2 → Halfspace3 := Sum.elim P walls0
  let Q : Fin (Fintype.card (Fin k ⊕ Fin 2)) → Halfspace3 := fun i => f (e.symm i)
  have splitQ (z : Z3) :
      InPoly3 Q (ofZ3 z) ↔ InPoly3 P (ofZ3 z) ∧ z.2.2 = 0 := by
    rw [← walls0_iff z]
    constructor
    · intro hz
      have both (a : Fin k ⊕ Fin 2) : (f a).sat (ofZ3 z) := by
        simpa only [Q,e.symm_apply_apply] using hz (e a)
      exact ⟨fun i => both (.inl i),fun i => both (.inr i)⟩
    · rintro ⟨h,h'⟩ i
      change (f (e.symm i)).sat _
      cases e.symm i with
      | inl j => exact h j
      | inr j => exact h' j
  have hQ : IsRelaxation3 (base0 X) Q := by
    apply obs_sufficient_for_relaxation (convex_base0 X hl)
    · exact fun z hz => (splitQ z).mpr ⟨hx z hz,(Finset.mem_filter.mp hz).2⟩
    · intro y hy h
      obtain ⟨yp, yz⟩ := (splitQ y).mp h
      exact ho y ⟨yz,hy⟩ yp
  intro z hz
  simpa only [base0, Finset.mem_filter, hz, and_true] using ((splitQ z).symm.trans (hQ z))

/-- A slice certifies the ambient optimum when its complexity reaches that
    optimum. The arithmetic/geometric upper bound is a separate input. -/
theorem slice_certificate (X : Finset Z3) (hl : LatticeConvex3 X)
    (hfin : (planarObservers X).Finite) (hup : rc3 X ≤ planarCount X) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧
      (∀ y : Z3, y ∈ Y ↔ y ∈ planarObservers X) ∧ rc3 X = rcOn3 X Y := by
  classical
  let Y := hfin.toFinset
  have hy (y : Z3) : y ∈ Y ↔ y ∈ planarObservers X := hfin.mem_toFinset
  have dis : ∀ y ∈ Y, y ∉ X := by
    intro y h hx
    have a := (hy y).mp h
    exact a.2.1 (Finset.mem_filter.mpr ⟨hx,a.1⟩)
  refine ⟨Y,dis,hy,le_antisymm ?_ ?_⟩
  · obtain ⟨n,P,hp⟩ := poly_of_latticeConvex X hl
    apply le_csInf (s := {k : ℕ | ∃ Q : Fin k → Halfspace3, Separates3 X Y Q})
    · exact ⟨n,P,isRelaxation_imp_separates hp⟩
    · rintro k ⟨Q,hQ⟩
      apply hup.trans
      exact Nat.sInf_le ⟨Q,planar_test X hl Q
        (fun x h => hQ.1 x (Finset.mem_filter.mp h).1)
        (fun y h => hQ.2 y ((hy y).mpr h) (dis y ((hy y).mpr h)))⟩
  · obtain ⟨_,hmax,hglobal⟩ := positive_boxes X hl
    exact le_trans (hmax.2 ⟨Y,dis,rfl⟩) hglobal

end AuditC10

#print axioms AuditC10.erase_inside
#print axioms AuditC10.hull_iff
#print axioms AuditC10.enclosed
#print axioms AuditC10.poly_of_latticeConvex
#print axioms AuditC10.finite_certificate
#print axioms AuditC10.local_eq
#print axioms AuditC10.positive_boxes
#print axioms AuditC10.exact_question
#print axioms AuditC10.convex_base0
#print axioms AuditC10.planar_test
#print axioms AuditC10.slice_certificate
end

/- Additional formal proofs. -/
/-! A direct finite two-level argument for the planar part of the certificate.
    This uses the released coordinate predicates and the slice API verbatim. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace AuditC10
open AHSC10

/-- At least one of the two consecutive rows j and j+1 intersects the
    triangle with base (0,0),(1,0) and vertex (a,B) in an integral point. -/
theorem two_rows (j a B : ℤ) (hj : 0 < j) (hB : j * (j+1) < B) :
    ∃ l m r : ℤ, j ≤ l ∧ l ≤ j+1 ∧ 0 ≤ r ∧ r+l ≤ B ∧ B*m = a*l+r := by
  have hB0 : 0 < B := by nlinarith
  let u := a*j % B
  let v := a*(j+1) % B
  let x := a*j / B
  let y := a*(j+1) / B
  have eu : u + B*x = a*j := Int.emod_add_mul_ediv _ _
  have ev : v + B*y = a*(j+1) := Int.emod_add_mul_ediv _ _
  have u0 : 0 ≤ u := Int.emod_nonneg _ (ne_of_gt hB0)
  have v0 : 0 ≤ v := Int.emod_nonneg _ (ne_of_gt hB0)
  have ub : u < B := Int.emod_lt_of_pos _ hB0
  have vb : v < B := Int.emod_lt_of_pos _ hB0
  have big : j+1 < B := by nlinarith
  by_cases hu : u = 0
  · exact ⟨j,x,0,by omega,by omega,le_rfl,by omega,by omega⟩
  by_cases hv : v = 0
  · exact ⟨j+1,y,0,by omega,le_rfl,le_rfl,by omega,by omega⟩
  by_cases hu' : j ≤ u
  · exact ⟨j,x+1,B-u,le_rfl,by omega,by omega,by omega,by linarith⟩
  by_cases hv' : j+1 ≤ v
  · exact ⟨j+1,y+1,B-v,by omega,le_rfl,by omega,by omega,by linarith⟩
  have rel : (j+1)*u-j*v = B*(j*y-(j+1)*x) := by
    linear_combination (j+1)*eu - j*ev
  have hlt : (j+1)*u-j*v < B := by nlinarith
  have hgt : -B < (j+1)*u-j*v := by nlinarith
  have ez : j*y-(j+1)*x = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hh : j*y-(j+1)*x ≤ -1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left hh hB0.le]
    · have hh : 1 ≤ j*y-(j+1)*x := by omega
      nlinarith [mul_le_mul_of_nonneg_left hh hB0.le]
  rw [ez, mul_zero] at rel
  exfalso
  by_cases h : v ≤ u
  · nlinarith [show 0 < u by omega, mul_le_mul_of_nonneg_left h hj.le]
  · have : u+1 ≤ v := by omega
    nlinarith

private theorem in_tri (X : Finset Z3) (p q y z : Z3) (hp : p ∈ X) (hq : q ∈ X)
    (B r l : ℤ) (hl : 0 ≤ l) (hle : l < B) (hr : 0 ≤ r) (hs : r+l ≤ B)
    (ex : B*z.1 = (B-r-l)*p.1 + r*q.1 + l*y.1)
    (ey : B*z.2.1 = (B-r-l)*p.2.1 + r*q.2.1 + l*y.2.1)
    (ez : B*z.2.2 = (B-r-l)*p.2.2 + r*q.2.2 + l*y.2.2) :
    InConv3 (insert y X) (ofZ3 z) := by
  let C := convexHull ℝ (ofZ3 '' (↑(insert y X : Finset Z3) : Set Z3))
  have hc : Convex ℝ C := convex_convexHull _ _
  have mem (x : Z3) (hx : x ∈ insert y X) : ofZ3 x ∈ C :=
    subset_convexHull ℝ _ ⟨x,hx,rfl⟩
  have b0 : (0:ℝ) < B := by exact_mod_cast (hl.trans_lt hle)
  have k0 : (0:ℝ) < B - (l:ℝ) := sub_pos.mpr (by exact_mod_cast hle)
  have l0 : (0:ℝ) ≤ l := by exact_mod_cast hl
  have r0 : (0:ℝ) ≤ r := by exact_mod_cast hr
  have u0 : (0:ℝ) ≤ B - (r:ℝ) - l := by exact_mod_cast (show 0 ≤ B-r-l by omega)
  have h := hc (mem p (Finset.mem_insert_of_mem hp)) (mem q (Finset.mem_insert_of_mem hq))
    (div_nonneg u0 k0.le) (div_nonneg r0 k0.le) (by field_simp; ring)
  have w := hc h (mem y (Finset.mem_insert_self _ _))
    (div_nonneg k0.le b0.le) (div_nonneg l0 b0.le) (by field_simp; ring)
  have id (i j k t : ℤ) (he : B*t = (B-r-l)*i + r*j + l*k) :
      ((B:ℝ)-l)/B * (((B:ℝ)-r-l)/(B-l:ℝ) * i + (r:ℝ)/(B-l:ℝ) * j) +
        (l:ℝ)/B * k = t := by
    have e : (B:ℝ)*t = ((B:ℝ)-r-l)*i + (r:ℝ)*j + (l:ℝ)*k := by exact_mod_cast he
    field_simp
    linear_combination -e
  apply (hull_iff _ _).mpr
  convert w using 1
  apply Prod.ext
  · exact (id _ _ _ _ ex).symm
  · exact Prod.ext (id _ _ _ _ ey).symm (id _ _ _ _ ez).symm

private def area (p : Z3) (u v : ℤ) (y : Z3) : ℤ :=
  u * (y.2.1 - p.2.1) - v * (y.1 - p.1)

/-- One edge of the base bounds the transverse coordinate of every observer
    in the plane.  Its direction need not be primitive. -/
private theorem edge_range (X : Finset Z3) (p q : Z3)
    (hp : p ∈ base0 X) (hq : q ∈ base0 X)
    (hne : q.1 - p.1 ≠ 0 ∨ q.2.1 - p.2.1 ≠ 0) :
    ∃ M : ℤ, ∀ y ∈ planarObservers X,
      |area p (q.1-p.1) (q.2.1-p.2.1) y| ≤ M := by
  let a := q.1-p.1
  let b := q.2.1-p.2.1
  let g : ℤ := Int.gcd a b
  have hg : 0 < g := by
    have h : Int.gcd a b ≠ 0 := by
      rw [Ne,Int.gcd_eq_zero_iff]
      exact fun e => hne.elim (fun ne => ne e.1) (fun ne => ne e.2)
    dsimp only [g]
    exact_mod_cast Nat.pos_of_ne_zero h
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left a b
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right a b
  change a = g*u at hu
  change b = g*v at hv
  let α := Int.gcdA a b
  let β := Int.gcdB a b
  have hab : u*α+v*β = 1 := by
    have e : g = a*α+b*β := Int.gcd_eq_gcd_ab a b
    rw [hu,hv] at e
    apply mul_left_cancel₀ hg.ne'
    linear_combination -e
  let N := (base0 X).sup (fun z => (area p u v z).natAbs)
  let j := (N:ℤ)+1
  have hj : 0 < j := by dsimp [j]; omega
  have cap (z : Z3) (hz : z ∈ base0 X) : |area p u v z| < j := by
    have ht : (area p u v z).natAbs ≤ N := Finset.le_sup (f := fun x => (area p u v x).natAbs) hz
    rw [abs_lt]; dsimp [j]; omega
  refine ⟨g*(j*(j+1)),?_⟩
  intro y hy
  change |area p a b y| ≤ _
  have relate : area p a b y = g * area p u v y := by
    rw [hu,hv]; unfold area; ring
  rw [relate, abs_mul, abs_of_pos hg]
  apply mul_le_mul_of_nonneg_left _ hg.le
  by_contra! huge
  let B := |area p u v y|
  obtain ⟨s,hs,hd⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ area p u v y = B*s := by
    rcases le_total 0 (area p u v y) with h|h
    · exact ⟨1,Or.inl rfl,by simp [B,abs_of_nonneg h]⟩
    · exact ⟨-1,Or.inr rfl,by simp [B,abs_of_nonpos h]⟩
  let A := α*(y.1-p.1)+β*(y.2.1-p.2.1)
  obtain ⟨l,m,r,hjl,hjl',hr,hrl,hm⟩ := two_rows j A B hj huge
  have hl : 0 < l := hj.trans_le hjl
  have lb : l < B := by
    change j * (j+1) < B at huge
    nlinarith
  let z : Z3 := (p.1 + m*u-l*s*β, p.2.1+m*v+l*s*α,0)
  have az : area p u v z = l*s := by
    dsimp [area,z]
    linear_combination l*s*hab
  have az' : |area p u v z| = l := by
    rw [az,abs_mul,abs_of_pos hl]
    rcases hs with h|h <;> simp [h]
  have hn : z ∉ base0 X := fun hz => by have := cap z hz; omega
  have he : z ≠ y := by
    intro e
    rw [e] at az'
    exact (ne_of_lt lb) az'.symm
  apply he
  refine Or.resolve_left (hy.2.2 z ?_) hn
  have ha : q.1 - p.1 = g*u := hu
  have hb : q.2.1 - p.2.1 = g*v := hv
  have pz := (Finset.mem_filter.mp hp).2
  have qz := (Finset.mem_filter.mp hq).2
  have yz := hy.1
  have gx : y.1-p.1 = A*u - B*s*β := by
    dsimp [area] at hd
    dsimp [A]
    linear_combination -(y.1-p.1)*hab - β*hd
  have gy : y.2.1-p.2.1 = A*v + B*s*α := by
    dsimp [area] at hd
    dsimp [A]
    linear_combination -(y.2.1-p.2.1)*hab + α*hd
  apply in_tri _ _ _ _ _ hp hq (B*g) r (l*g)
  · exact mul_nonneg hl.le hg.le
  · exact mul_lt_mul_of_pos_right lb hg
  · exact hr
  · have e : 1 ≤ g := by omega
    nlinarith [mul_le_mul_of_nonneg_right hrl hg.le]
  · dsimp [z]
    linear_combination g*u*hm - g*l*gx - r*ha
  · dsimp [z]
    linear_combination g*v*hm - g*l*gy - r*hb
  · simp [z,pz,qz,yz]

def BaseSpans (X : Finset Z3) : Prop :=
  ∃ p ∈ base0 X, ∃ q ∈ base0 X, ∃ r ∈ base0 X,
    (q.1-p.1)*(r.2.1-p.2.1) - (q.2.1-p.2.1)*(r.1-p.1) ≠ 0

/-- No assumed finiteness result from the planar literature. -/
theorem planar_finite (X : Finset Z3) (hs : BaseSpans X) :
    (planarObservers X).Finite := by
  obtain ⟨p,hp,q,hq,r,hr,hd⟩ := hs
  have neq (x y z w : ℤ) (h : x*w-y*z ≠ 0) : (x ≠ 0 ∨ y ≠ 0) ∧ (z ≠ 0 ∨ w ≠ 0) := by
    constructor <;> by_contra! e <;> exact h (by rw [e.1,e.2];ring)
  obtain ⟨h1,h2⟩ := neq _ _ _ _ hd
  obtain ⟨M,hM⟩ := edge_range X p q hp hq h1
  obtain ⟨N,hN⟩ := edge_range X p r hp hr h2
  let f (z : Z3) := (area p (q.1-p.1) (q.2.1-p.2.1) z,
    area p (r.1-p.1) (r.2.1-p.2.1) z)
  have hf : (f '' planarObservers X).Finite := by
    apply ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-N) N)).subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨abs_le.mp (hM x hx), abs_le.mp (hN x hx)⟩
  apply hf.of_finite_image
  intro x hx y hy e
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  dsimp [f,area] at ex ey
  refine Prod.ext ?_ (Prod.ext ?_ (hx.1.trans hy.1.symm))
  · apply mul_left_cancel₀ hd
    linear_combination (r.1-p.1)*ex - (q.1-p.1)*ey
  · apply mul_left_cancel₀ hd
    linear_combination (r.2.1-p.2.1)*ex - (q.2.1-p.2.1)*ey

theorem slice_from_cost (X : Finset Z3) (hl : LatticeConvex3 X)
    (hs : BaseSpans X) (hup : rc3 X ≤ planarCount X) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧
      (∀ y : Z3, y ∈ Y ↔ y ∈ planarObservers X) ∧ rc3 X = rcOn3 X Y :=
  slice_certificate X hl (planar_finite X hs) hup

end AuditC10
#print axioms AuditC10.two_rows
#print axioms AuditC10.planar_finite
#print axioms AuditC10.slice_from_cost


/-! Finite observers for every non-hollow lattice set in the actual 3D model. -/
namespace AuditC10
open AHSC10
set_option autoImplicit false
set_option maxHeartbeats 1600000

private noncomputable def fl (x : R3) : Z3 := (⌊x.1⌋, ⌊x.2.1⌋, ⌊x.2.2⌋)

private noncomputable def fr (x : R3) : R3 := x - ofZ3 (fl x)

private theorem fr_small (x : R3) : fr x ∈ Set.Icc (0:R3) (1,1,1) := by
  have f (u : ℝ) : 0 ≤ u - ⌊u⌋ ∧ u - ⌊u⌋ ≤ 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one u]⟩
  exact ⟨⟨(f _).1,(f _).1,(f _).1⟩,⟨(f _).2,(f _).2,(f _).2⟩⟩

/-- A uniform *positive* lower bound on the parameter is essential.
    It is obtained before the variable endpoint is chosen. -/
theorem short_return (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : R3, ∃ t : ℝ, δ ≤ t ∧ t ≤ 1/2 ∧
      ∃ a : Z3, ‖ofZ3 a - t • v‖ < ε/2 := by
  obtain ⟨s,_,hs,hcov⟩ := (isCompact_Icc (a := (0:R3)) (b := ((1,1,1):R3))).finite_cover_balls
    (show 0 < ε/4 by positivity)
  let _ := hs.fintype
  let n := Fintype.card ↥s
  let D : ℝ := 2*((n:ℝ)+1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨1/D, by positivity, ?_⟩
  intro v
  let u (i : Fin (n+1)) := ((i.val:ℝ)/D) • v
  have ex (i : Fin (n+1)) : ∃ a : ↥s, dist (fr (u i)) a.val < ε/4 := by
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hcov (fr_small (u i)))
    obtain ⟨has,hm⟩ := Set.mem_iUnion.mp ha
    exact ⟨⟨a,has⟩,hm⟩
  choose a ha using ex
  obtain ⟨i,j,hij⟩ : ∃ i j, i < j ∧ a i = a j := by
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by
      rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  have gap : dist (fr (u i)) (fr (u j)) < ε/2 := by
    have hi := ha i
    rw [hij.2] at hi
    linarith [dist_triangle_right (fr (u i)) (fr (u j)) (a j).val, ha j]
  let t : ℝ := ((j.val:ℝ)-i.val)/D
  have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij.1)
  have h : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
  refine ⟨t, (div_le_div_iff_of_pos_right hD).mpr (by linarith), ?_, fl (u j)-fl (u i), ?_⟩
  · apply (div_le_iff₀ hD).mpr
    dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · have subZ (x y : Z3) : ofZ3 (x-y) = ofZ3 x - ofZ3 y := by
      ext <;> simp [ofZ3]
    rw [subZ,show t • v = u j - u i by dsimp [t,u]; rw [sub_div,sub_smul]]
    rw [dist_eq_norm] at gap
    unfold fr at gap
    rw [show ofZ3 (fl (u j)) - ofZ3 (fl (u i)) - (u j - u i) =
        u i - ofZ3 (fl (u i)) - (u j - ofZ3 (fl (u j))) by abel]
    exact gap

/-- A ball about an integral point in the actual real hull gives a
    uniform norm bound for every possible observer. -/
theorem bounded_observers (X : Finset Z3) (c : Z3) (ε : ℝ) (hε : 0 < ε)
    (ball : Metric.ball (ofZ3 c) ε ⊆ convexHull ℝ (ofZ3 '' (X : Set Z3))) :
    ∃ R : ℝ, ∀ y : Z3, IsObserver3 X y → ‖ofZ3 y - ofZ3 c‖ ≤ R := by
  obtain ⟨δ,hδ,ret⟩ := short_return ε hε
  obtain ⟨B,hB⟩ := (X.finite_toSet.image (fun z => ‖ofZ3 z - ofZ3 c‖)).bddAbove
  refine ⟨max ε ((B+ε/2)/δ), ?_⟩
  intro y hy
  let v := ofZ3 y - ofZ3 c
  obtain ⟨t,ht,ht',a,herr⟩ := ret v
  have ht0 := hδ.trans_le ht
  have h1 : 0 < 1-t := by linarith
  let e := ofZ3 a - t • v
  let z := c+a
  let w := ofZ3 c + (1-t)⁻¹ • e
  have hw : w ∈ Metric.ball (ofZ3 c) ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    unfold w
    rw [add_sub_cancel_left, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h1),
      inv_mul_lt_iff₀ h1]
    exact herr.trans_le (by nlinarith)
  have hz : ofZ3 z = ofZ3 c + ofZ3 a := by ext <;> simp [z,ofZ3]
  have he : ofZ3 z = (1-t) • w + t • ofZ3 y := by
    rw [hz]
    unfold w
    rw [smul_add, smul_inv_smul₀ h1.ne']
    dsimp [e,v]
    module
  have hz' : z ∈ X ∨ z = y := by
    apply hy.2
    apply (hull_iff _ _).mpr
    rw [he]
    have yy : ofZ3 y ∈ convexHull ℝ (ofZ3 '' (↑(insert y X : Finset Z3) : Set Z3)) :=
      subset_convexHull ℝ _ ⟨y, Finset.mem_insert_self _ _,rfl⟩
    refine convex_convexHull ℝ _ ?_ yy h1.le ht0.le (by ring)
    apply convexHull_mono (Set.image_mono (show (X : Set Z3) ⊆
      (↑(insert y X : Finset Z3) : Set Z3) from fun _ h => Finset.mem_insert_of_mem h))
    exact ball hw
  change ‖v‖ ≤ _
  rcases hz' with h | h
  · apply le_max_of_le_right
    apply (le_div_iff₀ hδ).mpr
    have small : ‖ofZ3 z - ofZ3 c‖ ≤ B := hB (Set.mem_image_of_mem _ h)
    rw [hz,add_sub_cancel_left] at small
    have ht1 := norm_sub_le (ofZ3 a) (ofZ3 a - t • v)
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ht0] at ht1
    nlinarith [norm_nonneg v]
  · apply le_max_of_le_left
    have eq : ofZ3 a = v := by rw [← add_sub_cancel_left (ofZ3 c) (ofZ3 a),← hz,h]
    rw [eq, ← one_smul ℝ v] at herr
    have hsub : (1:ℝ) • v - t • (1:ℝ) • v = (1-t) • v := by module
    rw [hsub,norm_smul,Real.norm_eq_abs,abs_of_pos h1] at herr
    nlinarith [norm_nonneg v]

/-- The non-hollow branch without any classification, relaxation or observer hypothesis. -/
theorem interior_certificate (X : Finset Z3) (hl : LatticeConvex3 X)
    (hi : ∃ c : Z3, ofZ3 c ∈ interior (convexHull ℝ (ofZ3 '' (X : Set Z3)))) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y := by
  classical
  obtain ⟨c,hc⟩ := hi
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R,hR⟩ := bounded_observers X c ε hε hball
  obtain ⟨B,hB⟩ := exists_nat_gt (R + ‖ofZ3 c‖)
  let Y := Box3 B \ X
  have hd : ∀ y ∈ Y, y ∉ X := fun y hy => (Finset.mem_sdiff.mp hy).2
  refine ⟨Y, hd, (finite_obs_conjecture10 X Y hl hd ?_).symm⟩
  intro y hy
  refine Finset.mem_sdiff.mpr ⟨mem_Box3.mpr ?_, hy.1⟩
  have h : ‖ofZ3 y‖ ≤ (B:ℝ) := by
    have u := norm_sub_le (ofZ3 y-ofZ3 c) (-ofZ3 c)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at u
    linarith [hR y hy]
  simp only [ofZ3,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] at h
  exact_mod_cast (show - (B:ℝ) ≤ y.1 ∧ (y.1:ℝ) ≤ B ∧
      -(B:ℝ) ≤ y.2.1 ∧ (y.2.1:ℝ) ≤ B ∧ -(B:ℝ) ≤ y.2.2 ∧ (y.2.2:ℝ) ≤ B from
    ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2⟩)

theorem interior_local (X : Finset Z3) (hl : LatticeConvex3 X)
    (hi : ∃ c : Z3, ofZ3 c ∈ interior (convexHull ℝ (ofZ3 '' (X : Set Z3)))) :
    rcLoc3 X = rc3 X := (exact_question X hl).mp (interior_certificate X hl hi)

end AuditC10
#print axioms AuditC10.short_return
#print axioms AuditC10.bounded_observers
#print axioms AuditC10.interior_certificate
#print axioms AuditC10.interior_local

namespace AuditC10
open AHSC10 Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Four linear forms in two variables cannot each be positive somewhere
    with all the other forms strictly negative. No nondegeneracy required. -/
theorem omit_one {k : ℕ} (hk : 4 ≤ k) (a b : Fin k → ℝ) :
    ∃ e : Fin k, ∀ x y : ℝ, 0 < a e*x + b e*y →
      ∃ i, i ≠ e ∧ 0 ≤ a i*x + b i*y := by
  let F (i : Fin k) (x y : ℝ) := a i*x + b i*y
  by_contra! hh
  have no (i j l m : Fin k) (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m)
      (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m)
      (A B : ℝ) (h : ∀ x y, F l x y = A*F i x y + B*F j x y) : False := by
    rcases le_or_gt 0 A with ha|ha <;> rcases le_or_gt 0 B with hb|hb
    · obtain ⟨x,y,hp,hn⟩ := hh l
      change 0 < F l x y at hp
      rw [h] at hp
      exact (not_lt.mpr (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hn _ hil).le)
        (mul_nonpos_of_nonneg_of_nonpos hb (hn _ hjl).le))) hp
    · obtain ⟨x,y,hp,hn⟩ := hh i
      have hq : F l x y < 0 := hn _ hil.symm
      rw [h] at hq
      exact (not_lt.mpr (add_nonneg (mul_nonneg ha hp.le)
        (mul_nonneg_of_nonpos_of_nonpos hb.le (hn _ hij.symm).le))) hq
    · obtain ⟨x,y,hp,hn⟩ := hh j
      have hq : F l x y < 0 := hn _ hjl.symm
      rw [h] at hq
      exact (not_lt.mpr (add_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le (hn _ hij).le)
        (mul_nonneg hb hp.le))) hq
    · obtain ⟨x,y,_,hn⟩ := hh m
      have hq : F l x y < 0 := hn _ hlm
      rw [h] at hq
      exact (not_lt.mpr (add_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le (hn _ him).le)
        (mul_nonneg_of_nonpos_of_nonpos hb.le (hn _ hjm).le))) hq
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  let m : Fin k := ⟨3, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hil : i ≠ l := by simp [i,l]
  have him : i ≠ m := by simp [i,m]
  have hjl : j ≠ l := by simp [j,l]
  have hjm : j ≠ m := by simp [j,m]
  have hlm : l ≠ m := by simp [l,m]
  by_cases d : a i*b j - a j*b i = 0
  · by_cases ha : a i = 0
    · have hb : b i ≠ 0 := by
        obtain ⟨x,y,hp,_⟩ := hh i
        intro he
        simp [ha,he] at hp
      apply no i l j m hil hij him hjl.symm hlm hjm (b j/b i) 0
      intro x y
      dsimp [F]
      field_simp
      linear_combination -x*d
    · apply no i l j m hil hij him hjl.symm hlm hjm (a j/a i) 0
      intro x y
      dsimp [F]
      field_simp
      linear_combination y*d
  · apply no i j l m hij hil him hjl hjm hlm
      ((a l*b j-a j*b l)/(a i*b j-a j*b i))
      ((a i*b l-a l*b i)/(a i*b j-a j*b i))
    intro x y
    dsimp [F]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      eq_div_iff (show a i*b j-a j*b i ≠ 0 from d)]
    ring

private noncomputable def val2 (a b : ℝ) (w : R3) : ℝ := a*w.1 + b*w.2.1

private noncomputable def shift (p z : Z3) : R3 :=
  ((z.1:ℝ) - p.1,(z.2.1:ℝ) - p.2.1,0)

private noncomputable def planeRow (a b c : ℝ) (p : Z3) : Halfspace3 :=
  ⟨(a,b,0), c + a*p.1 + b*p.2.1⟩

private theorem row_sat (a b c : ℝ) (p z : Z3) :
    (planeRow a b c p).sat (ofZ3 z) ↔ val2 a b (shift p z) ≤ c := by
  dsimp [Halfspace3.sat, planeRow, dot3, ofZ3, val2, shift]
  constructor <;> intro h <;> linarith


/-- Everything needed of the planar separator after a finite perturbation.
    An omitted row only has to be redundant in the recession system. -/
private structure Prepared (X : Finset Z3) (p : Z3) (k : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  c : Fin k → ℝ
  e : Fin k
  pos : ∀ i, 0 < c i
  test : ∀ z : Z3, z.2.2 = 0 →
    ((∀ i, val2 (a i) (b i) (shift p z) ≤ c i) ↔ z ∈ X)
  redundant : ∀ v : R3, (∀ i, i ≠ e → val2 (a i) (b i) v ≤ 0) →
    ∀ i, val2 (a i) (b i) v ≤ 0

private theorem prepare (X : Finset Z3) (hl : LatticeConvex3 X) (hs : (planarObservers X).Finite)
    (p : Z3) (hp : p ∈ base0 X) {k : ℕ} (hk : 4 ≤ k) (P : Fin k → Halfspace3)
    (hx : ∀ x ∈ base0 X, InPoly3 P (ofZ3 x))
    (hy : ∀ y ∈ planarObservers X, ¬InPoly3 P (ofZ3 y)) :
    Nonempty (Prepared X p k) := by
  let a (i : Fin k) := (P i).a.1
  let b (i : Fin k) := (P i).a.2.1
  let c (i : Fin k) := (P i).b - a i*p.1 - b i*p.2.1
  have at_zero (i : Fin k) (z : Z3) (hz : z.2.2 = 0) :
      val2 (a i) (b i) (shift p z) ≤ c i ↔ (P i).sat (ofZ3 z) := by
    dsimp [a,b,c,val2,shift,Halfspace3.sat,dot3,ofZ3]
    rw [hz]
    push_cast
    constructor <;> intro h <;> linarith
  have ok (x : Z3) (h : x ∈ base0 X) (i : Fin k) :
      val2 (a i) (b i) (shift p x) ≤ c i :=
    (at_zero i x (Finset.mem_filter.mp h).2).mpr (hx x h i)
  have cn (i : Fin k) : 0 ≤ c i := by simpa [val2,shift] using ok p hp i
  obtain ⟨e,he⟩ := omit_one hk a b
  let A (t : ℝ) i := a i + t*a e
  let B (t : ℝ) i := b i + t*b e
  let C (t : ℝ) i := c i + t*(c e+1)
  let Q (t : ℝ) (i : Fin k) := planeRow (A t i) (B t i) (C t i) p
  let _ := hs.fintype
  have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y : ↥(planarObservers X), ¬ InPoly3 (Q t) (ofZ3 y.val) := by
    rw [Filter.eventually_all]
    intro y
    obtain ⟨i,hi⟩ := not_forall.mp (hy y.val y.property)
    have hi0 : c i < val2 (a i) (b i) (shift p y.val) :=
      lt_of_not_ge (fun h => hi ((at_zero i _ y.property.1).mp h))
    have loc : ∀ᶠ t in 𝓝 (0:ℝ), C t i < val2 (A t i) (B t i) (shift p y.val) := by
      apply ContinuousAt.eventually_lt
      · dsimp [C]; fun_prop
      · dsimp [val2,A,B]; fun_prop
      · simpa [C,A,B] using hi0
    filter_upwards [loc] with t ht
    exact fun h => ht.not_ge ((row_sat _ _ _ _ _).mp (h i))
  obtain ⟨t,ht,good⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (keep.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨A t,B t,C t,e,?_,?_,?_⟩⟩
  · intro i; exact add_pos_of_nonneg_of_pos (cn i) (mul_pos ht (by linarith [cn e]))
  · have inX (z : Z3) (hz : z ∈ base0 X) : InPoly3 (Q t) (ofZ3 z) := by
      intro i
      apply (row_sat _ _ _ _ _).mpr
      have e1 := ok z hz i
      have e2 := mul_le_mul_of_nonneg_left (ok z hz e) ht.le
      dsimp [A,B,C,val2] at e1 e2 ⊢
      linarith
    have h0 := planar_test X hl (Q t) inX (fun y hy => good ⟨y,hy⟩)
    intro z hz
    exact (forall_congr' (fun i => (row_sat _ _ _ _ _).symm)).trans (h0 z hz)
  · intro v h i
    by_cases eq : i = e
    · subst i
      by_contra! hn
      have he' : 0 < a e*v.1 + b e*v.2.1 := by
        by_contra! hq
        dsimp [val2,A,B] at hn
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hq]
      obtain ⟨j,ne,hj⟩ := he _ _ he'
      have hh := h j ne
      dsimp [val2,A,B] at hh
      nlinarith [mul_pos ht he']
    · exact h i eq


/-- A finite set of lattice points plus strict slack at the centre gives
    a bound on every real linear form, even for irrational coefficients. -/
private theorem plane_upper {X : Finset Z3} {p : Z3} {k : ℕ}
    (D : Prepared X p k) (u v : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : R3,
      (∀ i, val2 (D.a i) (D.b i) w ≤ D.c i) → val2 u v w ≤ M := by
  let good (w : R3) := (∀ i, val2 (D.a i) (D.b i) w < D.c i / 2) ∧ -1 < val2 u v w
  have he : ∀ᶠ w in 𝓝 (0 : R3), good w := by
    apply Filter.Eventually.and
    · rw [Filter.eventually_all]
      intro i
      apply ContinuousAt.eventually_lt
      · unfold val2; fun_prop
      · exact continuousAt_const
      · simpa [val2] using half_pos (D.pos i)
    · apply ContinuousAt.eventually_lt
      · exact continuousAt_const
      · unfold val2; fun_prop
      · simp [val2]
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨δ,hδ,ret⟩ := short_return ε hε
  obtain ⟨b,hb⟩ := (X.finite_toSet.image (fun z => val2 u v (shift p z))).bddAbove
  refine ⟨(|b|+1)/δ, by positivity, ?_⟩
  intro w hw
  obtain ⟨t,ht,ht',z,hz⟩ := ret w
  have ht0 := hδ.trans_le ht
  have hh : good (ofZ3 z - t • w) := by
    apply he
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  let q : Z3 := (p.1+z.1,p.2.1+z.2.1,0)
  have lin (a b : ℝ) :
      val2 a b (ofZ3 z - t • w) = val2 a b (shift p q) - t*val2 a b w := by
    simp [val2,ofZ3,shift,q]
    ring
  have inX : q ∈ X := by
    apply (D.test q rfl).mp
    intro i
    have h := hh.1 i
    rw [lin] at h
    linarith [mul_le_mul_of_nonneg_left (hw i) ht0.le,
      mul_le_mul_of_nonneg_right ht' (D.pos i).le]
  have low := hh.2
  rw [lin] at low
  have high : val2 u v (shift p q) ≤ b := hb (Set.mem_image_of_mem _ inX)
  by_cases hw' : val2 u v w ≤ 0
  · exact hw'.trans (by positivity)
  · apply (le_div_iff₀ hδ).mpr
    linarith [le_abs_self b, mul_le_mul_of_nonneg_right ht (le_of_not_ge hw')]

private theorem no_direction {X : Finset Z3} {p : Z3} {k : ℕ}
    (D : Prepared X p k) (w : R3)
    (hw : ∀ i, i ≠ D.e → val2 (D.a i) (D.b i) w ≤ 0) :
    w.1 = 0 ∧ w.2.1 = 0 := by
  have all := D.redundant w hw
  have every (a b : ℝ) : val2 a b w ≤ 0 := by
    obtain ⟨B,hB,h⟩ := plane_upper D a b
    by_contra! hp
    let s := (B+1)/val2 a b w
    have hs : 0 < s := by dsimp [s]; positivity
    have mul (u v : ℝ) : val2 u v (s • w) = s*val2 u v w := by
      simp [val2]; ring
    have hq := h (s • w) (fun i => by
      rw [mul]
      exact (mul_nonpos_of_nonneg_of_nonpos hs.le (all i)).trans (D.pos i).le)
    rw [mul,show s * val2 a b w = B+1 by unfold s; field_simp] at hq
    linarith
  have ex := every 1 0
  have ex' := every (-1) 0
  have ey := every 0 1
  have ey' := every 0 (-1)
  dsimp [val2] at ex ex' ey ey'
  constructor <;> linarith

def UnitPyramid (X : Finset Z3) (q : Z3) : Prop :=
  q.2.2 = 1 ∧ q ∈ X ∧ ∀ z ∈ X, z.2.2 = 0 ∨ z = q

private noncomputable def offset (p q z : Z3) : R3 :=
  ((z.1:ℝ) - (1-(z.2.2:ℝ))*p.1 - (z.2.2:ℝ)*q.1,
   (z.2.1:ℝ) - (1-(z.2.2:ℝ))*p.2.1 - (z.2.2:ℝ)*q.2.1,0)

private noncomputable def tilt (p q : Z3) (a b c h : ℝ) : Halfspace3 :=
  ⟨(a,b,c + a*((p.1:ℝ)-q.1) + b*((p.2.1:ℝ)-q.2.1) - h),
    c + a*p.1 + b*p.2.1⟩

private theorem tilt_sat (p q z : Z3) (a b c h : ℝ) :
    (tilt p q a b c h).sat (ofZ3 z) ↔
      val2 a b (offset p q z) ≤ (1-(z.2.2:ℝ))*c + z.2.2*h := by
  dsimp [tilt,Halfspace3.sat,ofZ3,dot3,val2,offset]
  constructor <;> intro h0 <;> linarith


/-- Tilt all side planes through the apex. One redundant recession row
    is tilted back far enough to remove every negative integer height. -/
private theorem raise_plane {X : Finset Z3} {p q : Z3} {k : ℕ}
    (hq : UnitPyramid X q) (hk : 4 ≤ k) (D : Prepared X p k) :
    ∃ P : Fin k → Halfspace3, IsRelaxation3 X P := by
  obtain ⟨M,hM,hb⟩ := plane_upper D (-D.a D.e) (-D.b D.e)
  have ce := D.pos D.e
  let K := 2*(M+D.c D.e)+1
  have Kp : 0 < K := by dsimp [K]; positivity
  let h (i : Fin k) := if i = D.e then K else (0:ℝ)
  let P (i : Fin k) := tilt p q (D.a i) (D.b i) (D.c i) (h i)
  have test (z : Z3) : InPoly3 P (ofZ3 z) ↔
      ∀ i, val2 (D.a i) (D.b i) (offset p q z) ≤
        (1-(z.2.2:ℝ))*D.c i + z.2.2*h i :=
    forall_congr' (fun i => tilt_sat p q z (D.a i) (D.b i) (D.c i) (h i))
  refine ⟨P,?_⟩
  intro z
  rw [test]
  by_cases zero : z.2.2 = 0
  · simpa [zero,offset,shift] using D.test z zero
  constructor
  · intro hz
    let w := offset p q z
    rcases lt_or_gt_of_ne zero with hn|hp
    · have neg : (z.2.2 : ℝ) ≤ -1 := by exact_mod_cast (show z.2.2 ≤ -1 by omega)
      have hp : (0 : ℝ) < 1 - z.2.2 := by linarith
      have base : ∀ i, val2 (D.a i) (D.b i) ((1-(z.2.2:ℝ))⁻¹ • w) ≤ D.c i := by
        intro i
        have hi : 0 ≤ h i := by dsimp [h]; split <;> first | exact Kp.le | exact le_rfl
        rw [show val2 (D.a i) (D.b i) ((1-(z.2.2:ℝ))⁻¹ • w) =
          (1-(z.2.2:ℝ))⁻¹ * val2 (D.a i) (D.b i) w by simp [val2];ring,
          inv_mul_le_iff₀ hp]
        exact (hz i).trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
          (by linarith) hi))
      have low := hb _ base
      rw [show val2 (-D.a D.e) (-D.b D.e) ((1-(z.2.2:ℝ))⁻¹ • w) =
          (1-(z.2.2:ℝ))⁻¹ * (-val2 (D.a D.e) (D.b D.e) w) by simp [val2];ring,
          inv_mul_le_iff₀ hp] at low
      have he := hz D.e
      change val2 (D.a D.e) (D.b D.e) w ≤ _ at he
      simp only [h,ite_true,K] at he
      exfalso
      nlinarith [mul_le_mul_of_nonneg_right neg (show 0 ≤ M+D.c D.e by linarith)]
    · have pos : (1:ℝ) ≤ z.2.2 := by exact_mod_cast (show 1 ≤ z.2.2 by omega)
      have rest (i : Fin k) (hi : i ≠ D.e) : val2 (D.a i) (D.b i) w ≤ 0 := by
        have h' := hz i
        simp only [h,ite_eq_right hi,mul_zero,add_zero] at h'
        exact h'.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (D.pos i).le)
      obtain ⟨u,v⟩ := no_direction D w rest
      obtain ⟨i,hi⟩ : ∃ i : Fin k, i ≠ D.e := by
        by_cases e : D.e.val = 0
        · exact ⟨⟨1,by omega⟩, by intro h1; have := congrArg Fin.val h1; simp [e] at this⟩
        · exact ⟨⟨0,by omega⟩,fun h1 => e (congrArg Fin.val h1.symm)⟩
      have h' := hz i
      change val2 _ _ w ≤ _ at h'
      simp only [h,ite_eq_right hi,mul_zero,add_zero,val2,u,v] at h'
      have one : (z.2.2:ℝ) = 1 := by nlinarith [D.pos i]
      have one' : z.2.2 = 1 := by exact_mod_cast one
      simp only [w,offset,one,sub_self,zero_mul,sub_zero,one_mul] at u v
      have eq : z = q := Prod.ext (by exact_mod_cast sub_eq_zero.mp u)
        (Prod.ext (by exact_mod_cast sub_eq_zero.mp v) (one'.trans hq.1.symm))
      exact eq.symm ▸ hq.2.1
  · intro hz i
    have eq := (hq.2.2 z hz).resolve_left zero
    subst z
    have hn : 0 ≤ h i := by dsimp [h]; split <;> first | exact Kp.le | exact le_rfl
    simpa [val2,offset,hq.1] using hn


theorem pyramid_spans (X : Finset Z3) (q : Z3) (hf : FullDim3 X) (hq : UnitPyramid X q) :
    BaseSpans X := by
  obtain ⟨x,hx,y,hy,z,hz,t,ht,hd⟩ := hf
  have bad (u v : Z3) (hu : u ∈ X) (hv : v ∈ X)
      (h : u.2.2 ≠ 0) (h' : v.2.2 ≠ 0) : u = v :=
    ((hq.2.2 u hu).resolve_left h).trans ((hq.2.2 v hv).resolve_left h').symm
  have split (u : Z3) (hu : u ∈ X) (h : u.2.2 ≠ 0) : u.2.2 = 1 := by
    rw [(hq.2.2 u hu).resolve_left h, hq.1]
  have base (u : Z3) (hu : u ∈ X) (h : u.2.2 = 0) : u ∈ base0 X :=
    Finset.mem_filter.mpr ⟨hu,h⟩
  dsimp [det3Z] at hd
  by_cases a : x.2.2 = 0
  · by_cases b : y.2.2 = 0
    · by_cases c : z.2.2 = 0
      · refine ⟨x,base _ hx a,y,base _ hy b,z,base _ hz c,?_⟩
        intro h
        apply hd
        rw [a,b,c]
        linear_combination t.2.2*h
      · have d : t.2.2 = 0 := by
          by_contra ne
          have eq := bad _ _ hz ht c ne
          subst t; exact hd (by ring)
        refine ⟨x,base _ hx a,y,base _ hy b,t,base _ ht d,?_⟩
        intro h
        apply hd
        rw [a,b,d]
        linear_combination -z.2.2*h
    · have c : z.2.2 = 0 := by
        by_contra ne
        have eq := bad _ _ hy hz b ne
        subst z; exact hd (by ring)
      have d : t.2.2 = 0 := by
        by_contra ne
        have eq := bad _ _ hy ht b ne
        subst t; exact hd (by ring)
      refine ⟨x,base _ hx a,z,base _ hz c,t,base _ ht d,?_⟩
      intro h
      apply hd
      rw [a,c,d]
      linear_combination y.2.2*h
  · have b : y.2.2 = 0 := by
      by_contra ne
      have eq := bad _ _ hx hy a ne
      subst y; exact hd (by ring)
    have c : z.2.2 = 0 := by
      by_contra ne
      have eq := bad _ _ hx hz a ne
      subst z; exact hd (by ring)
    have d : t.2.2 = 0 := by
      by_contra ne
      have eq := bad _ _ hx ht a ne
      subst t; exact hd (by ring)
    refine ⟨y,base _ hy b,z,base _ hz c,t,base _ ht d,?_⟩
    intro h
    apply hd
    rw [b,c,d,split x hx a]
    linear_combination -h

/-- Finite witness in exactly the original sense. No planar complexity,
    observer finiteness, perturbability or structural hypothesis is supplied. -/
theorem pyramid_certificate (X : Finset Z3) (q : Z3)
    (hf : FullDim3 X) (hl : LatticeConvex3 X) (hq : UnitPyramid X q) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y := by
  classical
  have hs := pyramid_spans X q hf hq
  have hfin := planar_finite X hs
  obtain ⟨p,hp,_⟩ := hs
  obtain ⟨W,hW,low⟩ := ahs_prop9_no_lt4_sep X hf
  let Y := W ∪ hfin.toFinset
  have dis (y : Z3) (hy : y ∈ Y) : y ∉ X := by
    rcases Finset.mem_union.mp hy with h|h
    · exact hW y h
    · have h' := hfin.mem_toFinset.mp h
      exact fun hx => h'.2.1 (Finset.mem_filter.mpr ⟨hx,h'.1⟩)
  refine ⟨Y,dis,le_antisymm ?_ ?_⟩
  · obtain ⟨k,P,hP⟩ := poly_of_latticeConvex X hl
    apply le_csInf (s := {n : ℕ | ∃ L : Fin n → Halfspace3, Separates3 X Y L})
    · exact ⟨k,P,isRelaxation_imp_separates hP⟩
    rintro n ⟨L,hL⟩
    have hn : 4 ≤ n := by
      by_contra! he
      exact low n he L ⟨hL.1, fun y hy => hL.2 y (Finset.mem_union_left _ hy)⟩
    have hobs (y : Z3) (hy : y ∈ planarObservers X) : ¬InPoly3 L (ofZ3 y) := by
      have h : y ∈ Y := Finset.mem_union_right _ (hfin.mem_toFinset.mpr hy)
      exact hL.2 y h (dis y h)
    obtain ⟨D⟩ := prepare X hl hfin p hp hn L
      (fun x hx => hL.1 x (Finset.mem_filter.mp hx).1) hobs
    exact Nat.sInf_le (s := {n : ℕ | ∃ L : Fin n → Halfspace3, IsRelaxation3 X L})
      (raise_plane hq hn D)
  · obtain ⟨_,hbest,ub⟩ := positive_boxes X hl
    exact (hbest.2 ⟨Y,dis,rfl⟩).trans ub

theorem pyramid_local (X : Finset Z3) (q : Z3)
    (hf : FullDim3 X) (hl : LatticeConvex3 X) (hq : UnitPyramid X q) :
    rcLoc3 X = rc3 X := (exact_question X hl).mp (pyramid_certificate X q hf hl hq)

theorem pyramid_image (U : UnimodMap3) (X : Finset Z3) (q : Z3)
    (hf : FullDim3 X) (hl : LatticeConvex3 X) (hq : UnitPyramid X q) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X.image U.apply) ∧
      rc3 (X.image U.apply) = rcOn3 (X.image U.apply) Y := by
  obtain ⟨Y,hy,eq⟩ := pyramid_certificate X q hf hl hq
  obtain ⟨Z,hz,h⟩ := conj10_of_unimodular U X ⟨Y,hy,eq.symm⟩
  exact ⟨Z,hz,h.symm⟩

end AuditC10
#print axioms AuditC10.omit_one
#print axioms AuditC10.pyramid_spans
#print axioms AuditC10.pyramid_certificate
#print axioms AuditC10.pyramid_local
#print axioms AuditC10.pyramid_image

namespace AuditC10
open AHSC10
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Coefficients, rather than an assumed polyhedral representation. -/
theorem affine_half (f : R3 →ᵃ[ℝ] ℝ) :
    ∃ L : Halfspace3, ∀ z, L.sat z ↔ 0 ≤ f z := by
  let a : R3 := (-f.linear (1,0,0),-f.linear (0,1,0),-f.linear (0,0,1))
  refine ⟨⟨a,f 0⟩,?_⟩
  intro z
  have dec : z.1 • ((1,0,0) : R3) + z.2.1 • ((0,1,0) : R3) +
      z.2.2 • ((0,0,1) : R3) = z := by
    rcases z with ⟨x,y,t⟩
    ext <;> simp
  have eq := congrArg (fun y => f.linear y) dec
  simp only [map_add,map_smul,smul_eq_mul] at eq
  have fe : f z = f.linear z + f 0 := congrFun f.decomp z
  change dot3 a z ≤ f 0 ↔ _
  dsimp [dot3,a]
  constructor <;> intro <;> linarith

theorem tetrahedron_planes (b : AffineBasis (Fin 4) ℝ R3) :
    ∃ P : Fin 4 → Halfspace3, ∀ z, InPoly3 P z ↔
      z ∈ convexHull ℝ (Set.range b) := by
  choose P hP using fun i => affine_half (b.coord i)
  refine ⟨P,?_⟩
  intro z
  constructor
  · intro hz
    have hu : ∑ i, b.coord i z = 1 := b.sum_coord_apply_eq_one z
    have hc := Finset.centerMass_mem_convexHull Finset.univ (s := Set.range b)
      (w := fun i => b.coord i z) (z := ⇑b)
      (fun i _ => (hP i z).mp (hz i)) (by rw [hu]; exact zero_lt_one)
      (fun i _ => Set.mem_range_self (f := ⇑b) i)
    have hz' := b.affineCombination_coord_eq_self z
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hu] at hz'
    simpa only [Finset.centerMass,hu,inv_one,one_smul,hz'] using hc
  · intro hz i
    apply (hP i z).mpr
    have incl : Set.range b ⊆ (b.coord i) ⁻¹' Set.Ici (0:ℝ) := by
      rintro _ ⟨j,rfl⟩
      change (0:ℝ) ≤ b.coord i (b j)
      rw [b.coord_apply]
      split <;> norm_num
    exact convexHull_min incl (Convex.affine_preimage (b.coord i)
      (convex_Ici (𝕜 := ℝ) (0:ℝ))) hz

theorem tetrahedron_certificate (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (b : AffineBasis (Fin 4) ℝ R3)
    (h : convexHull ℝ (ofZ3 '' (X : Set Z3)) = convexHull ℝ (Set.range b)) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y := by
  obtain ⟨P,hP⟩ := tetrahedron_planes b
  have hr : IsRelaxation3 X P := fun z => by
    rw [hP,← h,← hull_iff,hl z]
  obtain ⟨Y,hy,eq,_⟩ := conj10_of_rc_le_4 X hf ⟨P,hr⟩
  exact ⟨Y,hy,eq.symm⟩
end AuditC10
#print axioms AuditC10.affine_half
#print axioms AuditC10.tetrahedron_planes
#print axioms AuditC10.tetrahedron_certificate

namespace AuditC10
open AHSC10
set_option autoImplicit false
set_option maxHeartbeats 1800000

private def vol (a b c : R3) : ℝ :=
   a.1 * (b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1 * (b.1*c.2.2-b.2.2*c.1) +
   a.2.2 * (b.1*c.2.1-b.2.1*c.1)

private theorem full_span (X : Finset Z3) (hf : FullDim3 X) (V : Submodule ℝ R3)
    (hs : ∀ a ∈ X, ∀ b ∈ X, ofZ3 a - ofZ3 b ∈ V) : V = ⊤ := by
  obtain ⟨p,hp,q,hq,r,hr,s,hz,hd⟩ := hf
  let a := ofZ3 q - ofZ3 p
  let b := ofZ3 r - ofZ3 p
  let c := ofZ3 s - ofZ3 p
  have hn : vol a b c ≠ 0 := by
    dsimp [vol,a,b,c,ofZ3]
    dsimp [det3Z] at hd
    exact_mod_cast hd
  apply top_unique
  intro x _
  have eq : vol a b c • x =
      vol x b c • a + vol a x c • b + vol a b x • c := by
    ext <;> simp [vol] <;> ring
  have mem : vol a b c • x ∈ V := by
    rw [eq]
    exact V.add_mem (V.add_mem (V.smul_mem _ (hs q hq p hp))
      (V.smul_mem _ (hs r hr p hp))) (V.smul_mem _ (hs s hz p hp))
  simpa only [inv_smul_smul₀ hn] using V.smul_mem (vol a b c)⁻¹ mem

theorem four_vertices (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (v : Fin 4 → R3)
    (h : convexHull ℝ (ofZ3 '' (X : Set Z3)) = convexHull ℝ (Set.range v)) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y := by
  let S := affineSpan ℝ (Set.range v)
  have ss (x : Z3) (hx : x ∈ X) : ofZ3 x ∈ S := by
    apply convexHull_subset_affineSpan (𝕜 := ℝ) (Set.range v)
    rw [← h]
    exact subset_convexHull ℝ _ ⟨x,hx,rfl⟩
  have dS : S.direction = ⊤ := full_span X hf _ fun x hx y hy =>
    AffineSubspace.vsub_mem_direction (ss x hx) (ss y hy)
  have v0 : v 0 ∈ S := subset_affineSpan ℝ _ (Set.mem_range_self 0)
  have top : S = ⊤ := by
    apply top_unique
    intro z _
    have hv : z -ᵥ v 0 ∈ S.direction := by rw [dS]; trivial
    simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv v0
  have ind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [← dS]
      dsimp only [S]
      rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self 0)]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      by_cases hi : i = (0:Fin 4)
      · subst i
        simp
      exact Submodule.subset_span (Set.mem_range_self (f := fun i : {i : Fin 4 // i ≠ 0} =>
        v i.val -ᵥ v 0) ⟨i,hi⟩)
    · rw [show Fintype.card {i : Fin 4 // i ≠ 0} = 3 by decide]
      norm_num [R3,Module.finrank_prod]
  exact tetrahedron_certificate X hf hl ⟨v,ind,top⟩ h

theorem two_segments (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (a b c d : Z3) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : ∀ x ∈ X, ofZ3 x ∈ segment ℝ (ofZ3 a) (ofZ3 b) ∨
      ofZ3 x ∈ segment ℝ (ofZ3 c) (ofZ3 d)) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y := by
  let v : Fin 4 → R3 := ![ofZ3 a,ofZ3 b,ofZ3 c,ofZ3 d]
  apply four_vertices X hf hl v
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨x,hx,rfl⟩
    have pt (i : Fin 4) : v i ∈ convexHull ℝ (Set.range v) :=
      subset_convexHull ℝ _ (Set.mem_range_self _)
    rcases h x hx with h0|h1
    · exact (convex_convexHull ℝ _).segment_subset (pt 0) (pt 1) h0
    · exact (convex_convexHull ℝ _).segment_subset (pt 2) (pt 3) h1
  · apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨a,ha,rfl⟩
    · exact ⟨b,hb,rfl⟩
    · exact ⟨c,hc,rfl⟩
    · exact ⟨d,hd,rfl⟩
end AuditC10
#print axioms AuditC10.four_vertices
#print axioms AuditC10.two_segments

namespace AuditC10
open AHSC10
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem observer_iff (X : Finset Z3) (y : Z3) :
    IsObserver3 X y ↔ y ∉ X ∧ LatticeConvex3 (insert y X) := by
  refine ⟨fun h => ⟨h.1,fun z => ⟨fun hz => Finset.mem_insert.mpr (h.2 z hz).symm,
    inConv3_mem⟩⟩,?_⟩
  exact fun h => ⟨h.1,fun z hz => (Finset.mem_insert.mp ((h.2 z).mp hz)).symm⟩

theorem observer_transport (X : Finset Z3) (U : UnimodMap3) (y : Z3)
    (hy : IsObserver3 X y) : IsObserver3 (X.image U.apply) (U.apply y) := by
  refine (observer_iff _ _).mpr ⟨?_,?_⟩
  · intro hm
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
    exact hy.1 ((U.apply_inj he) ▸ hx)
  · obtain ⟨k,P,hP⟩ := poly_of_latticeConvex _ ((observer_iff X y).mp hy).2
    have hU := isRelaxation3_unimodular U _ P hP
    rw [Finset.image_insert] at hU
    exact fun z => ⟨fun hz => (hU z).mp (inConv3_poly_mem
      (fun x hx => (hU x).mpr hx) hz),inConv3_mem⟩

theorem observer_slice (X : Finset Z3) (y : Z3)
    (hy : IsObserver3 X y) (hy0 : y.2.2 = 0) : y ∈ planarObservers X := by
  refine ⟨hy0,(observer_iff _ _).mpr ⟨fun h => hy.1 (Finset.mem_filter.mp h).1,?_⟩⟩
  have h := convex_base0 _ ((observer_iff X y).mp hy).2
  rwa [base0,Finset.filter_insert,ite_eq_left hy0] at h

theorem on_one_plane (X : Finset Z3) (U : UnimodMap3)
    (hb : BaseSpans (X.image U.apply)) :
    {y | IsObserver3 X y ∧ (U.apply y).2.2 = 0}.Finite := by
  apply ((planar_finite _ hb).image U.inv.apply).subset
  rintro y ⟨hy,h0⟩
  exact ⟨_,observer_slice _ _ (observer_transport _ U y hy) h0,U.inv_apply _⟩

def TwoPlane (X : Finset Z3) (U : UnimodMap3) : Prop :=
  BaseSpans (X.image U.apply) ∧ ∀ x ∈ X, (U.apply x).2.2 = 0 ∨ (U.apply x).2.2 = 1

private def code (X : Finset Z3) (U : UnimodMap3) : (↥X → Bool) :=
  fun x => decide ((U.apply x.val).2.2 = 0)

private def row (U : UnimodMap3) : R3 →ₗ[ℝ] ℝ where
  toFun z := z.1 * U.c1.2.2 + z.2.1 * U.c2.2.2 + z.2.2 * U.c3.2.2
  map_add' x y := by simp; ring
  map_smul' a x := by simp; ring

private theorem row_eval (U : UnimodMap3) (x : Z3) :
    row U (ofZ3 x) + U.t.2.2 = ((U.apply x).2.2 : ℝ) := by
  simp [row,ofZ3,AffMap3.apply]
  ring

private theorem code_injective_height (X : Finset Z3) (hf : FullDim3 X)
    (U V : UnimodMap3) (hU : TwoPlane X U) (hV : TwoPlane X V)
    (he : code X U = code X V) (y : Z3) : (U.apply y).2.2 = (V.apply y).2.2 := by
  have eq (x : Z3) (hx : x ∈ X) :
      row U (ofZ3 x) + U.t.2.2 = row V (ofZ3 x) + V.t.2.2 := by
    rw [row_eval,row_eval]
    have h := congrFun he ⟨x,hx⟩
    exact (show ((U.apply x).2.2 : ℝ) = ((V.apply x).2.2 : ℝ) by
      have iff : (U.apply x).2.2 = 0 ↔ (V.apply x).2.2 = 0 := by simpa [code] using h
      have u := hU.2 x hx
      have v := hV.2 x hx
      exact_mod_cast (show (U.apply x).2.2 = (V.apply x).2.2 by omega))
  have ker : (row U - row V).ker = ⊤ := by
    apply full_span X hf
    intro a ha b hb
    rw [LinearMap.mem_ker,LinearMap.sub_apply,map_sub,map_sub]
    linarith [eq a ha,eq b hb]
  have roweq (z : Z3) : row U (ofZ3 z) = row V (ofZ3 z) := by
    have h : ofZ3 z ∈ (row U - row V).ker := by rw [ker]; trivial
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp h)
  obtain ⟨p,hp,_⟩ := hf
  have h : ((U.apply y).2.2 : ℝ) = ((V.apply y).2.2 : ℝ) := by
    rw [← row_eval,← row_eval]
    linarith [eq p hp,roweq p,roweq y]
  exact_mod_cast h

def planeExceptions (X : Finset Z3) : Set Z3 :=
  {y | IsObserver3 X y ∧ ∃ U, TwoPlane X U ∧ (U.apply y).2.2 = 0}

theorem planes_finite (X : Finset Z3) (hf : FullDim3 X) : (planeExceptions X).Finite := by
  let F (c : ↥X → Bool) : Set Z3 :=
    {y | IsObserver3 X y ∧ ∃ U, TwoPlane X U ∧ code X U = c ∧ (U.apply y).2.2 = 0}
  have fin (c : ↥X → Bool) : (F c).Finite := by
    by_cases hu : ∃ U, TwoPlane X U ∧ code X U = c
    · obtain ⟨U,hU,rfl⟩ := hu
      apply (on_one_plane X U hU.1).subset
      rintro y ⟨hy,V,hV,he,h0⟩
      exact ⟨hy,(code_injective_height X hf U V hU hV he.symm y).trans h0⟩
    · apply Set.finite_empty.subset
      rintro y ⟨_,V,hV,he,_⟩
      exact (hu ⟨V,hV,he⟩).elim
  apply (Set.finite_iUnion fin).subset
  rintro y ⟨hy,U,hU,h0⟩
  exact Set.mem_iUnion.mpr ⟨_,hy,U,hU,rfl,h0⟩
end AuditC10
#print axioms AuditC10.observer_iff
#print axioms AuditC10.observer_transport
#print axioms AuditC10.observer_slice
#print axioms AuditC10.on_one_plane
#print axioms AuditC10.planes_finite

namespace AuditC10
open AHSC10
set_option autoImplicit false
set_option maxHeartbeats 1200000

def axisEnds (X : Finset Z3) : Finset Z3 :=
  (X.image (fun z => (z.1+1,0,0))) ∪ (X.image (fun z => (z.1-1,0,0)))

/-- No appeal to a lattice area formula. At height one the interval
    has length (B-1)/B and its endpoints are on the 1/B grid. -/
theorem axis_observer (X : Finset Z3) (x : ℤ) (hp : (x,0,0) ∈ X) (hq : (x+1,0,0) ∈ X)
    (haxis : ∀ z ∈ X, z.2.2 = 0 → z.2.1 = 0)
    (z : Z3) (hz : IsObserver3 X z) (hz0 : z.2.2 = 0) :
    z ∈ axisEnds X ∨ z.2.1 = 1 ∨ z.2.1 = -1 := by
  rcases z with ⟨a,b,c⟩
  change c = 0 at hz0
  subst c
  by_cases hb : b = 0
  · subst b
    left
    have ha : a ≠ x := fun h => hz.1 (by rwa [h])
    rcases lt_or_gt_of_ne ha with h|h
    · have ht := in_tri X _ _ (a,0,0) (a+1,0,0) hp hp
        (x-a) 0 (x-a-1) (by omega) (by omega) le_rfl (by omega)
        (by dsimp; ring) (by simp) (by simp)
      have hm := (hz.2 _ ht).resolve_right (by simp)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,by simp⟩)
    · have ht := in_tri X _ _ (a,0,0) (a-1,0,0) hp hp
        (a-x) 0 (a-x-1) (by omega) (by omega) le_rfl (by omega)
        (by dsimp; ring) (by simp) (by simp)
      have hm := (hz.2 _ ht).resolve_right (by simp)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hm,by simp⟩)
  right
  change b = 1 ∨ b = -1
  by_contra! h
  let B := |b|
  have hB : 1 < B := by
    rw [show B = |b| from rfl, lt_abs]
    omega
  obtain ⟨j,hj,hb'⟩ : ∃ j : ℤ, (j = 1 ∨ j = -1) ∧ B*j = b := by
    rcases lt_or_gt_of_ne hb with h'|h'
    · exact ⟨-1,Or.inr rfl,by simp [B,abs_of_neg h']⟩
    · exact ⟨1,Or.inl rfl,by simp [B,abs_of_pos h']⟩
  let w := B*x + a - x
  let r := (-w) % B
  let m := -((-w) / B)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < B := Int.emod_lt_of_pos _ (by omega)
  have eq : B*m = w+r := by
    have hh := Int.emod_add_mul_ediv (-w) B
    dsimp only [m,r]
    rw [mul_neg]
    omega
  have ht := in_tri X _ _ (a,b,0) (m,j,0) hp hq B r 1 (by decide) hB hr (by omega)
    (by dsimp only; rw [eq]; dsimp only [w];ring) (by simpa using hb') (by simp)
  rcases hz.2 _ ht with hx|he
  · have := haxis _ hx rfl
    change j = 0 at this
    omega
  · have he' : j = b := congrArg (fun z : Z3 => z.2.1) he
    omega

end AuditC10
#print axioms AuditC10.axis_observer

namespace AuditC10
open AHSC10
set_option autoImplicit false
set_option maxHeartbeats 1800000

def FiniteWitness (X : Finset Z3) : Prop :=
  ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y

/-- Observers that lie on no two-dimensional side of any width-one slab. -/
def rest (X : Finset Z3) : Set Z3 := {y | IsObserver3 X y ∧ y ∉ planeExceptions X}

theorem from_finite_rest (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (hr : (rest X).Finite) : FiniteWitness X := by
  have fin := hr.union (planes_finite X hf)
  have dis : ∀ y ∈ fin.toFinset, y ∉ X := by
    intro y hy
    rcases fin.mem_toFinset.mp hy with h|h
    · exact h.1.1
    · exact h.1.1
  refine ⟨fin.toFinset,dis,(finite_obs_conjecture10 X _ hl dis ?_).symm⟩
  intro y hy
  by_cases h : y ∈ planeExceptions X
  · exact fin.mem_toFinset.mpr (Or.inr h)
  · exact fin.mem_toFinset.mpr (Or.inl ⟨hy,h⟩)

/-- Normalized segment with a broad, two-dimensional opposite layer. -/
structure LongSlab (X : Finset Z3) (x lo hi : ℤ) : Prop where
  base : (x,0,0) ∈ X
  nextPt : (x+1,0,0) ∈ X
  axis : ∀ z ∈ X, z.2.2 = 0 → z.2.1 = 0
  spread : lo + 2 ≤ hi
  bounds : ∀ z ∈ X, z.2.2 = 1 → lo ≤ z.2.1 ∧ z.2.1 ≤ hi
  lower : ∃ a : ℤ, (a,lo,1) ∈ X
  upper : ∃ a : ℤ, (a,hi,1) ∈ X
  triangle : ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X,
      a.2.2 = 1 ∧ b.2.2 = 1 ∧ c.2.2 = 1 ∧
      (b.1 - a.1) * (c.2.1 - a.2.1) ≠ (c.1 - a.1) * (b.2.1 - a.2.1)

/-- A direction parallel to the bottom line cannot cut any further levels. -/
theorem long_normal {X : Finset Z3} {x lo hi : ℤ} (h : LongSlab X x lo hi)
    (a b t : ℤ) (hw : ∀ z ∈ X, a*z.2.1+b*z.2.2+t = 0 ∨ a*z.2.1+b*z.2.2+t = 1) :
    a = 0 ∧ (b = -1 ∨ b = 0 ∨ b = 1) := by
  obtain ⟨v,hv⟩ := h.upper
  obtain ⟨u,hu⟩ := h.lower
  have h0 := hw _ h.base
  have h1 := hw _ hu
  have h2 := hw _ hv
  simp only [mul_zero,zero_add,mul_one] at h0 h1 h2
  have hh := h.spread
  have ha : a = 0 := by
    by_contra hn
    have h3 : -1 ≤ a*(hi-lo) ∧ a*(hi-lo) ≤ 1 := by rw [mul_sub]; omega
    rcases lt_or_gt_of_ne hn with h'|h'
    · nlinarith [mul_le_mul_of_nonneg_right (show a ≤ -1 by omega)
        (show 0 ≤ hi-lo by omega)]
    · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ a by omega)
        (show 0 ≤ hi-lo by omega)]
  subst a
  simp only [zero_mul,zero_add] at h1
  omega

/-- All off-axis points in two-dimensional support planes and all axial
    end corrections are constructed, not given as a witness list. -/
theorem slab_certificate (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    {x lo hi : ℤ} (h : LongSlab X x lo hi)
    (hr : {y ∈ rest X | y.2.2 ≠ 0}.Finite) : FiniteWitness X := by
  classical
  let F := (hr.union (planes_finite X hf)).union (axisEnds X).finite_toSet
  let Y := F.toFinset \ X
  have dis : ∀ y ∈ Y, y ∉ X := fun _ hy => (Finset.mem_sdiff.mp hy).2
  have plus (i : ℤ) : (i,1,0) ∉ X := fun e => one_ne_zero (h.axis _ e rfl)
  have minus (i : ℤ) : (i,-1,0) ∉ X := fun e => neg_ne_zero.mpr one_ne_zero (h.axis _ e rfl)
  have cov (y : Z3) (hy : IsObserver3 X y) :
      y ∈ Y ∨ (y.2.1 = 1 ∧ y.2.2 = 0) ∨ (y.2.1 = -1 ∧ y.2.2 = 0) := by
    have inc (e : y ∈ F.toFinset) : y ∈ Y := Finset.mem_sdiff.mpr ⟨e,hy.1⟩
    by_cases hz : y.2.2 = 0
    · rcases axis_observer _ _ h.base h.nextPt h.axis y hy hz with a|a|a
      · exact Or.inl (inc (F.mem_toFinset.mpr (Or.inr a)))
      · exact Or.inr (Or.inl ⟨a,hz⟩)
      · exact Or.inr (Or.inr ⟨a,hz⟩)
    · left
      apply inc
      apply F.mem_toFinset.mpr
      by_cases he : y ∈ planeExceptions X
      · exact Or.inl (Or.inr he)
      · exact Or.inl (Or.inl ⟨⟨hy,he⟩,hz⟩)
  obtain ⟨Z,hZ,eq⟩ := case6b_conjecture10 X Y hf hl (poly_of_latticeConvex X hl)
    x h.base lo hi h.spread h.bounds h.lower h.upper h.triangle dis plus minus cov
  exact ⟨Z,hZ,eq.symm⟩
end AuditC10
#print axioms AuditC10.from_finite_rest
#print axioms AuditC10.long_normal
#print axioms AuditC10.slab_certificate

namespace AuditC10
open AHSC10
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem dimension_map (X : Finset Z3) (hf : FullDim3 X) (U : UnimodMap3) :
    FullDim3 (X.image U.apply) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,he⟩ := hf
  refine ⟨_,Finset.mem_image_of_mem U.apply ha,_,Finset.mem_image_of_mem U.apply hb,
    _,Finset.mem_image_of_mem U.apply hc,_,Finset.mem_image_of_mem U.apply hd,?_⟩
  change det3Z (sub3Z (U.apply b) (U.apply a)) (sub3Z (U.apply c) (U.apply a))
    (sub3Z (U.apply d) (U.apply a)) ≠ 0
  rw [sub3Z_apply,sub3Z_apply,sub3Z_apply]
  have eq := det3Z_mul_map U.toAffMap3 (sub3Z b a) (sub3Z c a) (sub3Z d a)
  dsimp only [sub3Z] at eq
  exact ne_of_eq_of_ne eq (mul_ne_zero (by rcases U.hdet with h|h <;> omega) he)

theorem convex_map (X : Finset Z3) (hl : LatticeConvex3 X) (U : UnimodMap3) :
    LatticeConvex3 (X.image U.apply) := by
  obtain ⟨k,P,hP⟩ := poly_of_latticeConvex X hl
  have hU := isRelaxation3_unimodular U _ P hP
  exact fun z => ⟨fun hz => (hU z).mp (inConv3_poly_mem
      (fun x hx => (hU x).mpr hx) hz),inConv3_mem⟩

theorem witness_map (X : Finset Z3) (U : UnimodMap3) :
    FiniteWitness (X.image U.apply) ↔ FiniteWitness X := by
  have push (A : Finset Z3) (V : UnimodMap3) (h : FiniteWitness A) :
      FiniteWitness (A.image V.apply) := by
    obtain ⟨Y,d,e⟩ := h
    obtain ⟨Z,f,r⟩ := conj10_of_unimodular V A ⟨Y,d,e.symm⟩
    exact ⟨Z,f,r.symm⟩
  refine ⟨fun h => ?_,push X U⟩
  have z := push _ U.inv h
  have undo : (X.image U.apply).image U.inv.apply = X := by
    rw [Finset.image_image]
    simp [Function.comp_def,U.inv_apply]
  rwa [undo] at z

/-- Necessary properties, in every unimodular frame, of a failure of the
    exact finite-set statement. No assertion of such a failure. -/
structure Obstruction (X : Finset Z3) : Prop where
  hollow : ∀ c : Z3, ofZ3 c ∉ interior (convexHull ℝ (ofZ3 '' (X : Set Z3)))
  notFour : ¬ ∃ P : Fin 4 → Halfspace3, IsRelaxation3 X P
  notSegments : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
    ¬ ∀ x ∈ X, ofZ3 x ∈ segment ℝ (ofZ3 a) (ofZ3 b) ∨ ofZ3 x ∈ segment ℝ (ofZ3 c) (ofZ3 d)
  notPyramid : ∀ q, ¬ UnitPyramid X q
  infiniteRest : (rest X).Infinite
  offAxis : ∀ x lo hi, LongSlab X x lo hi → {y ∈ rest X | y.2.2 ≠ 0}.Infinite

theorem obstruction (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (bad : ¬ FiniteWitness X) : Obstruction X where
  hollow c h := bad (interior_certificate X hl ⟨c,h⟩)
  notFour h := by
    obtain ⟨Y,d,e,_⟩ := conj10_of_rc_le_4 X hf h
    exact bad ⟨Y,d,e.symm⟩
  notSegments a ha b hb c hc d hd h := bad (two_segments X hf hl a b c d ha hb hc hd h)
  notPyramid q h := bad (pyramid_certificate X q hf hl h)
  infiniteRest h := bad (from_finite_rest X hf hl h)
  offAxis _ _ _ hs hr := bad (slab_certificate X hf hl hs hr)

theorem obstruction_all_frames (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (bad : ¬ FiniteWitness X) (U : UnimodMap3) : Obstruction (X.image U.apply) :=
  obstruction _ (dimension_map X hf U) (convex_map X hl U)
    (fun h => bad ((witness_map X U).mp h))
end AuditC10
#print axioms AuditC10.dimension_map
#print axioms AuditC10.convex_map
#print axioms AuditC10.witness_map
#print axioms AuditC10.obstruction
#print axioms AuditC10.obstruction_all_frames
end

