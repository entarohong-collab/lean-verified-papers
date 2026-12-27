module

public import Interior

@[expose] public section


/- Unconditional reductions in every dimension 3+k.
   Port certificates, a complete NAND layout compiler, a charged
   deterministic unary word machine, and exact H and V conversions.
   Main results: AuditQ20.Representation.strong_all and
   AuditQ20.Representation.journal_question20. -/
set_option Elab.async false

/- Tile port certificates and a compiler for planar Boolean wire programs.
   All arrays use the unchanged seven tile descriptions.
   Local certificates are checked by kernel reduction. -/
noncomputable section
namespace AuditQ20
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Ports
abbrev XY := ℕ × ℕ

def inside (u : XY) : Prop := 0 < u.1 ∧ u.1 < 12 ∧ 0 < u.2 ∧ u.2 < 12

def meets (k : TileKind) (f : TileFace) (u : XY) : Bool :=
  isTight (tileDelta k) f u.1 u.2

def packOK (k : TileKind) (n : ℕ) (D xs : List XY) : Bool :=
  xs.length == n &&
  allList xs (fun u =>
    decide (0 < u.1 ∧ u.1 < 12 ∧ 0 < u.2 ∧ u.2 < 12) || anyList D (· == u)) &&
  allList (tileFaces k) (fun f => decide (countList xs (meets k f) ≤ 1))

def same (f g : TileFace) : Bool :=
  f.sx == g.sx && f.sy == g.sy && f.c == g.c && f.det == g.det

def coverOK (k : TileKind) (n : ℕ) (D : List XY) (fs : List TileFace) : Bool :=
  fs.length == n &&
  allList fs (fun f => anyList (tileFaces k) (same f)) &&
  allNat 13 (fun x => allNat 13 (fun y =>
    anyList D (· == (x,y)) || anyList fs (fun f => meets k f (x,y))))

def toll : TileKind → ℕ
  | .BLANK => 1
  | .STRAIGHT => 20
  | .TURN => 19
  | .CLAUSE_2_OPP => 16
  | .CLAUSE_3 => 22
  | .VARIABLE_A => 30
  | .VARIABLE_B => 30

def interiorPack : TileKind → List XY
  | .BLANK => forced_BLANK.map Prod.snd ++ []
  | .STRAIGHT => forced_STRAIGHT.map Prod.snd ++ [(1,6), (3,6), (5,6), (7,6), (9,6), (11,6)]
  | .TURN => forced_TURN.map Prod.snd ++ [(1,6), (3,6), (5,6), (6,7), (6,9), (6,11)]
  | .CLAUSE_2_OPP => forced_CLAUSE_2_OPP.map Prod.snd ++ [(1,6), (3,6), (5,6), (7,6), (9,6), (11,6)]
  | .CLAUSE_3 => forced_CLAUSE_3.map Prod.snd ++ [(6,1), (6,3), (6,5), (1,6), (3,6), (5,6), (7,6), (9,6), (11,6)]
  | .VARIABLE_A => forced_VARIABLE_A.map Prod.snd ++ [(6,1), (6,3), (7,4), (1,6), (3,6), (5,6), (9,6), (7,8), (6,9), (6,11)]
  | .VARIABLE_B => forced_VARIABLE_B.map Prod.snd ++ [(6,1), (6,3), (7,4), (1,6), (3,6), (5,6), (9,6), (7,8), (6,9), (6,11)]

def excludedPacks : TileKind → List (List XY × List XY)
  | .BLANK => []
  | .STRAIGHT => [([(0,6), (12,6)], forced_STRAIGHT.map Prod.snd ++ [(0,6), (2,6), (4,6), (6,6), (8,6), (10,6), (12,6)])]
  | .TURN => [([(0,6), (6,12)], forced_TURN.map Prod.snd ++ [(0,6), (2,6), (4,6), (6,6), (6,8), (6,10), (6,12)])]
  | .CLAUSE_2_OPP => [([(0,6), (12,6)], forced_CLAUSE_2_OPP.map Prod.snd ++ [(0,6), (2,6), (4,6), (6,6), (8,6), (10,6), (12,6)])]
  | .CLAUSE_3 => [([(0,6), (12,6), (6,0)], forced_CLAUSE_3.map Prod.snd ++ [(6,0), (6,2), (6,4), (0,6), (2,6), (4,6), (6,6), (8,6), (10,6), (12,6)])]
  | .VARIABLE_A => [([(6,0), (0,6)], forced_VARIABLE_A.map Prod.snd ++ [(6,0), (6,2), (7,3), (6,5), (0,6), (2,6), (4,6), (9,6), (7,8), (6,9), (6,11)]), ([(6,0), (6,12)], forced_VARIABLE_A.map Prod.snd ++ [(6,0), (6,2), (7,3), (6,5), (1,6), (3,6), (9,6), (6,7), (7,9), (6,10), (6,12)])]
  | .VARIABLE_B => [([(0,6), (6,12)], forced_VARIABLE_B.map Prod.snd ++ [(6,1), (6,3), (7,4), (0,6), (2,6), (4,6), (9,6), (6,7), (7,9), (6,10), (6,12)]), ([(0,6), (6,0)], forced_VARIABLE_B.map Prod.snd ++ [(6,0), (6,2), (7,3), (8,5), (0,6), (2,6), (4,6), (6,7), (8,7), (6,9), (6,11)])]

def options : TileKind → List (List XY × List TileFace)
  | .BLANK => [([], forced_BLANK.map Prod.fst ++ [])]
  | .STRAIGHT => [([(0,6)], forced_STRAIGHT.map Prod.fst ++ [⟨(-3240), (-120), (-120), 1⟩, ⟨(-2160), (-120), (-2760), 1⟩, ⟨(-960), (-120), (-8040), 1⟩, ⟨1440, (-120), (-22920), 1⟩, ⟨2640, (-120), (-33000), 1⟩, ⟨3840, (-240), (-44880), 1⟩]),
       ([(12,6)], forced_STRAIGHT.map Prod.fst ++ [⟨(-3840), (-240), 1200, 1⟩, ⟨(-2640), (-120), (-1320), 1⟩, ⟨(-1440), (-120), (-5640), 1⟩, ⟨960, (-120), (-19560), 1⟩, ⟨2160, (-120), (-28680), 1⟩, ⟨3240, (-120), (-39000), 1⟩])]
  | .TURN => [([(0,6)], forced_TURN.map Prod.fst ++ [⟨(-11520), 120, (-2040), 1⟩, ⟨(-10800), 120, (-3960), 1⟩, ⟨(-1440), (-4440), (-22920), 1⟩, ⟨(-360), 10320, (-126840), 1⟩, ⟨(-360), 11280, (-135000), 1⟩, ⟨(-240), 12600, (-150000), 1⟩]),
       ([(6,12)], forced_TURN.map Prod.fst ++ [⟨(-12600), (-240), 1200, 1⟩, ⟨(-11280), 120, (-2520), 1⟩, ⟨(-10320), 120, (-5880), 1⟩, ⟨(-360), 1440, (-64680), 1⟩, ⟨(-360), 10800, (-130680), 1⟩, ⟨(-600), 11520, (-135960), 1⟩])]
  | .CLAUSE_2_OPP => [([(0,6)], forced_CLAUSE_2_OPP.map Prod.fst ++ [⟨(-1680), (-360), 1080, 1⟩, ⟨(-960), (-120), (-2280), 1⟩, ⟨(-240), 120, (-6840), 1⟩, ⟨480, (-120), (-9960), 1⟩, ⟨1440, (-120), (-18120), 1⟩, ⟨2520, (-240), (-29040), 1⟩]),
       ([(12,6)], forced_CLAUSE_2_OPP.map Prod.fst ++ [⟨(-2520), (-240), 1200, 1⟩, ⟨(-1440), (-120), (-840), 1⟩, ⟨(-480), (-120), (-4200), 1⟩, ⟨240, 120, (-9720), 1⟩, ⟨960, (-120), (-13800), 1⟩, ⟨1680, (-360), (-19080), 1⟩])]
  | .CLAUSE_3 => [([(0,6)], forced_CLAUSE_3.map Prod.fst ++ [⟨(-240), (-12360), 1200, 1⟩, ⟨(-120), (-11280), (-840), 1⟩, ⟨(-120), (-10320), (-4200), 1⟩, ⟨(-11280), 0, (-1440), 1⟩, ⟨(-10800), 240, (-4080), 1⟩, ⟨(-360), 10200, (-105840), 1⟩, ⟨600, 9960, (-110400), 1⟩, ⟨11040, 240, (-135840), 1⟩, ⟨12480, (-240), (-148560), 1⟩]),
       ([(12,6)], forced_CLAUSE_3.map Prod.fst ++ [⟨(-240), (-12360), 1200, 1⟩, ⟨(-120), (-11280), (-840), 1⟩, ⟨(-120), (-10320), (-4200), 1⟩, ⟨(-12480), (-240), 1200, 1⟩, ⟨(-11040), 240, (-3360), 1⟩, ⟨(-600), 9960, (-103200), 1⟩, ⟨360, 10200, (-110160), 1⟩, ⟨10800, 240, (-133680), 1⟩, ⟨11280, 0, (-136800), 1⟩]),
       ([(6,0)], forced_CLAUSE_3.map Prod.fst ++ [⟨(-360), (-11520), 1080, 1⟩, ⟨(-120), (-10800), (-2280), 1⟩, ⟨120, 9720, (-105840), 1⟩, ⟨(-12480), (-240), 1200, 1⟩, ⟨(-11040), 240, (-3360), 1⟩, ⟨(-600), 9960, (-103200), 1⟩, ⟨600, 9960, (-110400), 1⟩, ⟨11040, 240, (-135840), 1⟩, ⟨12480, (-240), (-148560), 1⟩])]
  | .VARIABLE_A => [([(6,0)], forced_VARIABLE_A.map Prod.fst ++ [⟨3420, (-7820), (-27480), 1⟩, ⟨8760, (-2720), (-72000), 1⟩, ⟨9400, (-720), (-83040), 1⟩, ⟨12040, (-480), (-104880), 1⟩, ⟨(-11760), (-240), 1200, 1⟩, ⟨(-10980), (-180), (-180), 1⟩, ⟨6240, 480, (-71520), 1⟩, ⟨10360, 1440, (-104400), 1⟩, ⟨6000, 5560, (-113880), 1⟩, ⟨(-240), 14260, (-169920), 1⟩]),
       ([(0,6), (6,12)], forced_VARIABLE_A.map Prod.fst ++ [⟨(-240), (-14540), 1200, 1⟩, ⟨6240, (-5000), (-50040), 1⟩, ⟨10440, (-1280), (-88080), 1⟩, ⟨6720, (-480), (-68160), 1⟩, ⟨(-11220), (-180), 300, 1⟩, ⟨(-9480), (-960), 0, 1⟩, ⟨12040, 0, (-107760), 1⟩, ⟨9400, 960, (-93840), 1⟩, ⟨8920, 2880, (-107280), 1⟩, ⟨3780, 7780, (-122760), 1⟩])]
  | .VARIABLE_B => [([(0,6)], forced_VARIABLE_B.map Prod.fst ++ [⟨(-240), (-14280), 1200, 1⟩, ⟨6000, (-5520), (-47280), 1⟩, ⟨8920, (-960), (-79440), 1⟩, ⟨12040, 0, (-107760), 1⟩, ⟨(-11220), (-180), 300, 1⟩, ⟨(-9480), (-1200), 1440, 1⟩, ⟨6720, 480, (-73920), 1⟩, ⟨10360, 1200, (-102240), 1⟩, ⟨6240, 4930, (-109410), 1⟩, ⟨(-240), 14575, (-173700), 1⟩]),
       ([(6,12), (6,0)], forced_VARIABLE_B.map Prod.fst ++ [⟨3720, (-7800), (-29040), 1⟩, ⟨7960, (-3800), (-64200), 1⟩, ⟨9880, (-480), (-88080), 1⟩, ⟨6240, (-480), (-65760), 1⟩, ⟨(-11760), (-240), 1200, 1⟩, ⟨(-10980), (-180), (-180), 1⟩, ⟨12040, 480, (-110640), 1⟩, ⟨9400, 720, (-91680), 1⟩, ⟨8680, 2730, (-104250), 1⟩, ⟨3315, 7855, (-121110), 1⟩])]


def budgetOK (k : TileKind) : Bool :=
  packOK k (toll k) [] (interiorPack k) &&
  allList (excludedPacks k) (fun e => packOK k (toll k + 1) e.1 e.2) &&
  allList (options k) (fun e => coverOK k (toll k) e.1 e.2)

def menu (k : TileKind) : List (List XY) := (options k).map Prod.fst
def bans (k : TileKind) : List (List XY) := (excludedPacks k).map Prod.fst

end Ports

namespace Ports
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem checked (k : TileKind) : budgetOK k = true := by
  cases k <;> decide +kernel
end Ports

namespace Ports

variable {k : TileKind} {fs : Finset TileFace} {xs D : List XY} {n : ℕ}

def covered (k : TileKind) (fs : Finset TileFace) (u : XY) : Prop :=
  ∃ f ∈ fs, meets k f u = true

private theorem count_pos {α : Type} {v : α} {l : List α} {p : α → Bool}
    (hv : v ∈ l) (hp : p v = true) : 0 < countList l p := by
  induction l with
  | nil => simp at hv
  | cons x l ih =>
    rw [countList]
    rcases List.mem_cons.mp hv with rfl|hv
    · simp [hp]
    · have := ih hv
      omega

private theorem count_le (hl : ∀ f ∈ fs, countList xs (meets k f) ≤ 1)
    (hc : ∀ u ∈ xs, covered k fs u) : xs.length ≤ fs.card := by
  classical
  induction xs generalizing fs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨f,hf,hx⟩ := hc x (by simp)
    have ht : countList xs (meets k f) = 0 := by
      have := hl f hf
      rw [countList, ite_eq_left hx] at this
      omega
    have h := ih (fs := fs.erase f) (by
      intro g hg
      have := hl g (Finset.mem_erase.mp hg).2
      rw [countList] at this
      omega) (by
      intro y hy
      obtain ⟨g,hg,hgy⟩ := hc y (List.mem_cons_of_mem _ hy)
      refine ⟨g,Finset.mem_erase.mpr ⟨?_,hg⟩,hgy⟩
      rintro rfl
      have := count_pos hy hgy
      omega)
    rw [Finset.card_erase_of_mem hf] at h
    have := Finset.card_pos.mpr ⟨f,hf⟩
    rw [List.length_cons]
    omega

theorem packing (h : packOK k n D xs = true) (hl : ∀ f ∈ fs, f ∈ tileFaces k)
    (hc : ∀ u, inside u → covered k fs u) (hd : ∀ u ∈ D, covered k fs u) :
    n ≤ fs.card := by
  simp only [packOK, Bool.and_eq_true, beq_iff_eq, allList_iff, Bool.or_eq_true,
    decide_eq_true_eq, anyList_iff] at h
  rw [← h.1.1]
  apply count_le (k := k) (fun f hf => h.2 f (hl f hf))
  intro u hu
  rcases h.1.2 u hu with hi|⟨v,hv,rfl⟩
  · exact hc _ hi
  · exact hd _ hv

private theorem selection (P : XY → Prop) (t : TileKind)
    (h : ∀ E ∈ bans t, ¬ (∀ u ∈ E, P u)) :
    ∃ D ∈ menu t, ∀ u ∈ D, ¬ P u := by
  have econs (x : List XY) (xs : List (List XY)) (Q : List XY → Prop) :
      (∃ D ∈ x :: xs, Q D) ↔ Q x ∨ ∃ D ∈ xs, Q D := by simp
  have enil (Q : List XY → Prop) : (∃ D ∈ ([] : List (List XY)), Q D) ↔ False := by simp
  have fnil {α : Type} (Q : α → Prop) : (∀ x ∈ ([] : List α), Q x) ↔ True := by simp
  cases t <;> simp only [bans, excludedPacks, menu, options, List.map_cons, List.map_nil,
    List.forall_mem_cons, fnil, econs, enil] at * <;> tauto

end Ports

namespace Ports
variable {k : TileKind} {fs : Finset TileFace}

theorem forced_toll (hl : ∀ f ∈ fs, f ∈ tileFaces k)
    (hc : ∀ u, inside u → covered k fs u) : toll k ≤ fs.card ∧
    (fs.card ≤ toll k → ∃ D ∈ menu k, ∀ u ∈ D, ¬ covered k fs u) := by
  have h := checked k
  simp only [budgetOK, Bool.and_eq_true, allList_iff] at h
  refine ⟨packing h.1.1 hl hc (by simp), ?_⟩
  intro hn
  apply selection
  intro E he hu
  obtain ⟨⟨D,xs⟩,hm,rfl⟩ := List.mem_map.mp he
  have hx : toll k + 1 ≤ fs.card := packing (h.1.2 (D,xs) hm) hl hc hu
  omega

theorem available {D : List XY} (hm : D ∈ menu k) :
    ∃ fs : Finset TileFace, fs.card ≤ toll k ∧ (∀ f ∈ fs, f ∈ tileFaces k) ∧
      ∀ x y : ℕ, x < 13 → y < 13 → (x,y) ∉ D → covered k fs (x,y) := by
  classical
  obtain ⟨⟨E,l⟩,he,rfl⟩ := List.mem_map.mp hm
  have h := checked k
  simp only [budgetOK, Bool.and_eq_true, allList_iff] at h
  have ht : coverOK k (toll k) E l = true := h.2 _ he
  simp only [coverOK,Bool.and_eq_true,allList_iff,anyList_iff,allNat_iff,
    Bool.or_eq_true,beq_iff_eq] at ht
  refine ⟨l.toFinset,(List.toFinset_card_le l).trans ht.1.1.le,?_,?_⟩
  · intro f hf
    obtain ⟨g,hg,hh⟩ := ht.1.2 f (List.mem_toFinset.mp hf)
    have heq : f = g := by
      cases f
      cases g
      simpa only [same,Bool.and_eq_true,beq_iff_eq,TileFace.mk.injEq,and_assoc] using hh
    exact heq.symm ▸ hg
  · intro x y hx hy hn
    rcases ht.2 x hx y hy with ⟨u,hu,h⟩|⟨f,hf,h⟩
    · exact (hn (h ▸ hu)).elim
    · exact ⟨f,List.mem_toFinset.mpr hf,h⟩
end Ports

namespace Ports
variable {W H : ℕ}
abbrev Cell (W H : ℕ) := Fin W × Fin H
abbrev Label := TileKind × Sym8
def tag (G : TileGrid W H) (z : Cell W H) : Label := G.cell z.1 z.2
def total (G : TileGrid W H) : ℕ := ∑ z : Cell W H, toll (tag G z).1

def locate (z : Cell W H) (x y : ℕ) : GridPt :=
  ((↑(12*z.1.val+x):ℤ), (↑(12*z.2.val+y):ℤ))

def Offered (G : TileGrid W H) (q : Cell W H → List XY) (w : GridPt) : Prop :=
  ∃ (z : Cell W H) (x y : ℕ), x < 13 ∧ y < 13 ∧ w = locate z x y ∧
    symApply (tag G z).2 x y ∉ q z

def OpenSolution (G : TileGrid W H) : Prop :=
  ∃ q : Cell W H → List XY, (∀ z, q z ∈ menu (tag G z).1) ∧
    ∀ w ∈ rectGrid (12*W) (12*H), Offered G q w

def slice (A : Finset (Pick W H)) (z : Cell W H) : Finset TileFace := by
  classical
  exact (A.filter (fun p => (p.1,p.2.1) = z)).image (fun p => p.2.2)

theorem mem_slice (A : Finset (Pick W H)) (z : Cell W H) (f : TileFace) :
    f ∈ slice A z ↔ (z.1,z.2,f) ∈ A := by
  classical
  rcases z with ⟨i,j⟩
  simp only [slice,Finset.mem_image,Finset.mem_filter,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b,g,⟨ha,rfl,rfl⟩,rfl⟩
    exact ha
  · intro h
    exact ⟨_,_,_,⟨h,rfl,rfl⟩,rfl⟩

theorem charge (A : Finset (Pick W H)) :
    (∑ z : Cell W H, (slice A z).card) ≤ A.card := by
  classical
  calc
    _ ≤ ∑ z : Cell W H, (A.filter (fun p => (p.1,p.2.1) = z)).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = A.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp

private theorem inside_sym (s : Sym8) {x y : ℕ} (h : inside (x,y)) :
    inside (symApply s x y) := by
  cases s <;> simp only [symApply,inside] at * <;> omega

theorem internal {G : TileGrid W H} {A : Finset (Pick W H)}
    (h : ∀ w ∈ rectGrid (12*W) (12*H), ∃ p ∈ A, hits G p w)
    (z : Cell W H) (u : XY) (hu : inside u) :
    covered (tag G z).1 (slice A z) u := by
  rcases u with ⟨r,t⟩
  let s := (tag G z).2
  obtain ⟨x,y,hs⟩ : ∃ x y, symApply (symInv s) r t = (x,y) := ⟨_,_,rfl⟩
  have hxy := inside_sym (symInv s) hu
  rw [hs] at hxy
  simp only [inside] at hxy hu
  have he := symApply_inv (symInv s) (u:=r) (v:=t) (by omega) (by omega)
  dsimp only at he
  rw [hs,symInv_inv] at he
  have hw : locate z x y ∈ rectGrid (12*W) (12*H) := by
    apply Finset.mem_image.mpr
    refine ⟨(12*z.1.val+x,12*z.2.val+y),?_,rfl⟩
    simp only [Finset.mem_product,Finset.mem_range]
    omega
  obtain ⟨⟨i,j,f⟩,ha,a,b,ha',hb',e,eh⟩ := h _ hw
  simp only [locate,Prod.mk.injEq,Nat.cast_inj] at e
  obtain rfl : i = z.1 := Fin.ext (by omega)
  obtain rfl : j = z.2 := Fin.ext (by omega)
  obtain rfl : a = x := by omega
  obtain rfl : b = y := by omega
  refine ⟨f,(mem_slice ..).mpr ha,?_⟩
  change meets _ f (symApply s _ _) = true at eh
  rw [he] at eh
  exact eh
end Ports

namespace Ports
variable {W H : ℕ}
theorem exact_menu (G : TileGrid W H) : MaskCover G (total G) ↔ OpenSolution G := by
  classical
  constructor
  · rintro ⟨A,hA,hL,hC⟩
    have h (z : Cell W H) := forced_toll (fs := slice A z)
      (k := (tag G z).1) (fun f hf => hL _ ((mem_slice ..).mp hf)) (internal hC z)
    have le (z : Cell W H) : (slice A z).card ≤ toll (tag G z).1 := by
      by_contra! hx
      have hm : total G < ∑ u : Cell W H, (slice A u).card :=
        Finset.sum_lt_sum (fun u _ => (h u).1) ⟨z, Finset.mem_univ _, hx⟩
      exact (not_lt_of_ge ((charge A).trans hA)) hm
    choose q hq hno using fun z => (h z).2 (le z)
    refine ⟨q,hq,?_⟩
    intro w hw
    obtain ⟨⟨i,j,f⟩,hp,x,y,hx,hy,he,ht⟩ := hC w hw
    exact ⟨(i,j), x, y, hx, hy, he, fun hmem =>
      hno (i,j) _ hmem ⟨f, (mem_slice ..).mpr hp, ht⟩⟩
  · rintro ⟨q,hq,hw⟩
    choose F ht hl hc using fun z => available (hq z)
    let lift (z : Cell W H) := (F z).image (fun f => (z.1,z.2,f))
    refine ⟨Finset.univ.biUnion lift,?_,?_,?_⟩
    · exact Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun z _ => Finset.card_image_le.trans (ht z))
    · intro p hp
      obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hz
      exact hl z f hf
    · intro w h
      obtain ⟨z,x,y,hx,hy,he,hm⟩ := hw w h
      obtain ⟨hu,hv⟩ := symApply_bounds (tag G z).2 (u:=x) (v:=y) (by omega) (by omega)
      obtain ⟨f,hf,hit⟩ := hc z _ _ (Nat.lt_succ_of_le hu) (Nat.lt_succ_of_le hv) hm
      exact ⟨(z.1,z.2,f),Finset.mem_biUnion.mpr
        ⟨z,Finset.mem_univ _,Finset.mem_image.mpr ⟨f,hf,rfl⟩⟩,x,y,hx,hy,he,hit⟩

theorem exact_lattice (a : Fin W → Fin H → Label) (k : ℕ) :
    let X := {z | z ∈ explicitList a k}
    let b := budget a k (total (pad a))
    let ok := MidMatch (pad a) ∧ OpenSolution (pad a)
    (ok ↔ ∃ L : List (RatHalfspace (3+k)), IsRatRelaxation X L ∧ L.length ≤ b) ∧
    (ok ↔ ∃ L : List (Halfspace (3+k)), IsRelaxation X L ∧ L.length ≤ b) := by
  have h := (explicit_reduction a k (total (pad a))).2.2
  simp only [rawOK, exact_menu] at h
  exact h
end Ports

namespace Ports
abbrev Mark := Option Bool
def blank : Label := (.BLANK,.id)
def loc (t : Label) (a b : ℕ) : XY := symApply t.2 a b
def mid (t : Label) (a b : ℕ) : ℤ :=
  tileDelta t.1 (loc t a b).1 (loc t a b).2
def ink : Mark → ℤ
  | none => 48000
  | some _ => -240

def Assign (t : Label) (l r d u : Mark) (D : List XY) : Prop :=
  D ∈ menu t.1 ∧
  mid t 0 6 = ink l ∧ mid t 12 6 = ink r ∧ mid t 6 0 = ink d ∧ mid t 6 12 = ink u ∧
  (loc t 0 6 ∈ D → l = some true) ∧ (loc t 12 6 ∈ D → r = some false) ∧
  (loc t 6 0 ∈ D → d = some true) ∧ (loc t 6 12 ∈ D → u = some false)

def Rule (t : Label) (l r d u : Mark) : Prop := ∃ D, Assign t l r d u D

def paint (z : ℤ) (b : Bool) : Mark := if z = 48000 then none else some b

theorem midpoint (t : Label) (x y : ℕ)
    (h : x = 0 ∧ y = 6 ∨ x = 12 ∧ y = 6 ∨ x = 6 ∧ y = 0 ∨ x = 6 ∧ y = 12) :
    (mid t x y = 48000 ∨ mid t x y = -240) ∧
    (∀ D ∈ menu t.1, loc t x y ∈ D → mid t x y = -240) := by
  rcases t with ⟨k,s⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases k <;> cases s <;> decide +kernel

theorem only_mid {t : Label} {D : List XY} (hm : D ∈ menu t.1)
    (x y : ℕ) (hx : x < 13) (hy : y < 13) (hc : loc t x y ∈ D) :
    x = 0 ∧ y = 6 ∨ x = 12 ∧ y = 6 ∨ x = 6 ∧ y = 0 ∨ x = 6 ∧ y = 12 := by
  have hm' (k : TileKind) : ∀ E ∈ menu k, ∀ q ∈ E, q = (0,6) ∨ q = (12,6) ∨
      q = (6,0) ∨ q = (6,12) := by cases k <;> decide +kernel
  have he := hm' _ D hm _ hc
  rcases t with ⟨k,s⟩
  cases s <;> simp only [loc, symApply, Prod.mk.injEq] at he <;> omega

theorem off_ink (v : Mark) : 48000 = ink v ↔ v = none := by
  cases v <;> simp [ink]

theorem blank_rule (l r d u : Mark) : Rule blank l r d u ↔
    l = none ∧ r = none ∧ d = none ∧ u = none := by
  constructor
  · rintro ⟨D,_,h1,h2,h3,h4,_⟩
    exact ⟨(off_ink _).mp h1,(off_ink _).mp h2,(off_ink _).mp h3,(off_ink _).mp h4⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨[],?_⟩
    unfold Assign
    decide +kernel

variable {W H : ℕ}
def Network (W H : ℕ) (a : Fin W → Fin H → Label) : Prop :=
  ∃ h v : ℕ → ℕ → Mark,
   (∀ j < H, h 0 j = none ∧ h W j = none) ∧
   (∀ i < W, v i 0 = none ∧ v i H = none) ∧
   ∀ i (hi : i < W) j (hj : j < H),
     Rule (a ⟨i,hi⟩ ⟨j,hj⟩) (h i j) (h (i+1) j) (v i j) (v i (j+1))
end Ports

namespace Ports
variable {W H : ℕ}

private theorem subloc (L : ℕ) (hL : 1 ≤ L) (u : ℤ) (hu : 0 ≤ u) (hv : u ≤ ↑(12*L)) :
    ∃ (i : Fin L) (a : ℕ), a < 13 ∧ u = ↑(12*i.val+a) := by
  let i := min (L-1) (u.toNat/12)
  have hi : i < L := by dsimp [i]; omega
  refine ⟨⟨i,hi⟩,u.toNat-12*i,?_,?_⟩ <;> simp only [i] <;> omega

theorem of_network (G : TileGrid W H) (hg : Network W H G.cell) :
    MidMatch G ∧ OpenSolution G := by
  obtain ⟨h,v,bh,bv,hr⟩ := hg
  choose q hq using hr
  have a (i : Fin W) (j : Fin H) :=
    hq i.val i.isLt j.val j.isLt
  constructor
  · constructor
    · intro x hx y
      exact (a ⟨x,by omega⟩ y).2.2.1.trans (a ⟨x+1,hx⟩ y).2.1.symm
    · intro x y hy
      exact (a x ⟨y,by omega⟩).2.2.2.2.1.trans (a x ⟨y+1,hy⟩).2.2.2.1.symm
  · let Q : Cell W H → List XY := fun z => q _ z.1.isLt _ z.2.isLt
    refine ⟨Q,fun z => (a z.1 z.2).1,?_⟩
    intro w hw
    obtain ⟨hu,hu',hv,hv'⟩ := mem_rectGrid_iff.mp hw
    obtain ⟨i,x,hx,ex⟩ := subloc W G.hW w.1 hu hu'
    obtain ⟨j,y,hy,ey⟩ := subloc H G.hH w.2 hv hv'
    by_cases hd : loc (G.cell i j) x y ∈ Q (i,j)
    · obtain ⟨_,_,_,_,_,hl,hr',hb,ht⟩ := a i j
      rcases only_mid (a i j).1 x y hx hy hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have hc := hl hd
        have hi : i.val > 0 := by
          by_contra! h0
          rw [show i.val = 0 by omega,(bh _ j.isLt).1] at hc
          contradiction
        let t : Fin W := ⟨i.val-1,by omega⟩
        refine ⟨(t,j),12,6,by decide,by decide,?_,?_⟩
        · apply Prod.ext <;> simp only [locate,t] <;> omega
        · intro hbad
          have ho := (a t j).2.2.2.2.2.2.1 hbad
          rw [show t.val+1 = i.val from Nat.sub_add_cancel hi,hc] at ho
          contradiction
      · have hc := hr' hd
        have hi : i.val+1 < W := by
          by_contra! h0
          rw [show i.val+1 = W by omega,(bh _ j.isLt).2] at hc
          contradiction
        let t : Fin W := ⟨i.val+1,hi⟩
        refine ⟨(t,j),0,6,by decide,by decide,?_,?_⟩
        · apply Prod.ext <;> simp only [locate,t] <;> omega
        · intro hbad
          have ho := (a t j).2.2.2.2.2.1 hbad
          rw [show t.val = i.val+1 from rfl,hc] at ho
          contradiction
      · have hc := hb hd
        have hi : j.val > 0 := by
          by_contra! h0
          rw [show j.val = 0 by omega,(bv _ i.isLt).1] at hc
          contradiction
        let t : Fin H := ⟨j.val-1,by omega⟩
        refine ⟨(i,t),6,12,by decide,by decide,?_,?_⟩
        · apply Prod.ext <;> simp only [locate,t] <;> omega
        · intro hbad
          have ho := (a i t).2.2.2.2.2.2.2.2 hbad
          rw [show t.val+1 = j.val from Nat.sub_add_cancel hi,hc] at ho
          contradiction
      · have hc := ht hd
        have hi : j.val+1 < H := by
          by_contra! h0
          rw [show j.val+1 = H by omega,(bv _ i.isLt).2] at hc
          contradiction
        let t : Fin H := ⟨j.val+1,hi⟩
        refine ⟨(i,t),6,0,by decide,by decide,?_,?_⟩
        · apply Prod.ext <;> simp only [locate,t] <;> omega
        · intro hbad
          have ho := (a i t).2.2.2.2.2.2.2.1 hbad
          rw [show t.val = j.val+1 from rfl,hc] at ho
          contradiction
    · exact ⟨(i,j),x,y,hx,hy,Prod.ext ex ey,hd⟩
end Ports

namespace Ports
variable {W H : ℕ}

def receive (t : Label) (D : List XY) (x y : ℕ) : Mark :=
  paint (mid t x y) (decide (loc t x y ∈ D))

private theorem rec_spec {t : Label} {D : List XY} (hm : D ∈ menu t.1)
    (x y : ℕ) (ha : x = 0 ∧ y = 6 ∨ x = 6 ∧ y = 0) :
    mid t x y = ink (receive t D x y) ∧
    (loc t x y ∈ D → receive t D x y = some true) := by
  have hd := midpoint t x y (by tauto)
  constructor
  · rcases hd.1 with h|h <;> simp [receive,paint,h,ink]
  · intro h
    simp [receive,paint,hd.2 D hm h,h]

private theorem east {G : TileGrid W H} {q : Cell W H → List XY}
    (hw : ∀ w ∈ rectGrid (12*W) (12*H), Offered G q w)
    (i : ℕ) (hi : i+1 < W) (j : Fin H) :
    loc (G.cell ⟨i,by omega⟩ j) 12 6 ∈ q (⟨i,by omega⟩,j) →
    loc (G.cell ⟨i+1,hi⟩ j) 0 6 ∉ q (⟨i+1,hi⟩,j) := by
  intro hl hr
  let w : GridPt := ((↑(12*(i+1)):ℤ),(↑(12*j.val+6):ℤ))
  have he : w ∈ rectGrid (12*W) (12*H) := by
    apply mem_rectGrid_iff.mpr
    dsimp only [w]
    omega
  obtain ⟨⟨a,b⟩,x,y,hx,hy,hz,hn⟩ := hw w he
  simp only [w,locate,Prod.mk.injEq,Nat.cast_inj] at hz
  have hb : b = j := Fin.ext (by omega)
  subst b
  obtain rfl : y = 6 := by omega
  by_cases ha : a.val = i
  · have heq : a = ⟨i,by omega⟩ := Fin.ext ha
    have hx' : x = 12 := by omega
    rw [heq,hx'] at hn
    exact hn hl
  · have heq : a = ⟨i+1,hi⟩ := Fin.ext (show a.val = i+1 by omega)
    have hx' : x = 0 := by omega
    rw [heq,hx'] at hn
    exact hn hr

private theorem north {G : TileGrid W H} {q : Cell W H → List XY}
    (hw : ∀ w ∈ rectGrid (12*W) (12*H), Offered G q w)
    (i : Fin W) (j : ℕ) (hj : j+1 < H) :
    loc (G.cell i ⟨j,by omega⟩) 6 12 ∈ q (i,⟨j,by omega⟩) →
    loc (G.cell i ⟨j+1,hj⟩) 6 0 ∉ q (i,⟨j+1,hj⟩) := by
  intro hb ht
  let w : GridPt := ((↑(12*i.val+6):ℤ),(↑(12*(j+1)):ℤ))
  have he : w ∈ rectGrid (12*W) (12*H) := by
    apply mem_rectGrid_iff.mpr
    dsimp only [w]
    omega
  obtain ⟨⟨a,b⟩,x,y,hx,hy,hz,hn⟩ := hw w he
  simp only [w,locate,Prod.mk.injEq,Nat.cast_inj] at hz
  have ha : a = i := Fin.ext (by omega)
  subst a
  obtain rfl : x = 6 := by omega
  by_cases hb' : b.val = j
  · have heq : b = ⟨j,by omega⟩ := Fin.ext hb'
    have hy' : y = 12 := by omega
    rw [heq,hy'] at hn
    exact hn hb
  · have heq : b = ⟨j+1,hj⟩ := Fin.ext (show b.val = j+1 by omega)
    have hy' : y = 0 := by omega
    rw [heq,hy'] at hn
    exact hn ht
end Ports

namespace Ports
variable {W H : ℕ}

private theorem matchR {G : TileGrid W H} {q : Cell W H → List XY}
    (hg : MidMatch G) (hq : ∀ z, q z ∈ menu (tag G z).1)
    (hw : ∀ w ∈ rectGrid (12*W) (12*H), Offered G q w)
    (i : ℕ) (hi : i+1 < W) (j : Fin H) :
    let t := G.cell ⟨i,by omega⟩ j
    let r := receive (G.cell ⟨i+1,hi⟩ j) (q (⟨i+1,hi⟩,j)) 0 6
    mid t 12 6 = ink r ∧ (loc t 12 6 ∈ q (⟨i,by omega⟩,j) → r = some false) := by
  dsimp only
  have h : mid (G.cell ⟨i,by omega⟩ j) 12 6 = mid (G.cell ⟨i+1,hi⟩ j) 0 6 := hg.1 i hi j
  refine ⟨h.trans (rec_spec (t := G.cell _ _) (hq (⟨i+1,hi⟩,j)) 0 6 (by simp)).1,?_⟩
  intro hh
  have he := east hw i hi j hh
  have hm := (midpoint (G.cell ⟨i,by omega⟩ j) 12 6 (by simp)).2 _ (hq _) hh
  simp [receive, paint, ← h, hm, he]

private theorem matchU {G : TileGrid W H} {q : Cell W H → List XY}
    (hg : MidMatch G) (hq : ∀ z, q z ∈ menu (tag G z).1)
    (hw : ∀ w ∈ rectGrid (12*W) (12*H), Offered G q w)
    (i : Fin W) (j : ℕ) (hj : j+1 < H) :
    let t := G.cell i ⟨j,by omega⟩
    let u := receive (G.cell i ⟨j+1,hj⟩) (q (i,⟨j+1,hj⟩)) 6 0
    mid t 6 12 = ink u ∧ (loc t 6 12 ∈ q (i,⟨j,by omega⟩) → u = some false) := by
  dsimp only
  have h : mid (G.cell i ⟨j,by omega⟩) 6 12 = mid (G.cell i ⟨j+1,hj⟩) 6 0 := hg.2 i j hj
  refine ⟨h.trans (rec_spec (t := G.cell _ _) (hq (i,⟨j+1,hj⟩)) 6 0 (by simp)).1,?_⟩
  intro hh
  have he := north hw i j hj hh
  have hm := (midpoint (G.cell i ⟨j,by omega⟩) 6 12 (by simp)).2 _ (hq _) hh
  simp [receive, paint, ← h, hm, he]

def extendLane (a : Fin W → Fin H → Mark) (x y : ℕ) :=
  if h : x+1 < W ∧ y+1 < H then a ⟨x+1,h.1⟩ ⟨y+1,h.2⟩ else none

theorem to_network (a : Fin W → Fin H → Label) (hg : MidMatch (pad a))
    (hs : OpenSolution (pad a)) : Network W H a := by
  obtain ⟨q,hq,hw⟩ := hs
  let g := (pad a).cell
  let h := fun i j => receive (g i j) (q (i,j)) 0 6
  let v := fun i j => receive (g i j) (q (i,j)) 6 0
  have left (i : Fin (W+2)) (j : Fin (H+2)) :
      mid (g i j) 0 6 = ink (h i j) ∧ (loc (g i j) 0 6 ∈ q (i,j) → h i j = some true) :=
    rec_spec (t := g i j) (hq (i,j)) _ _ (by simp)
  have bot (i : Fin (W+2)) (j : Fin (H+2)) :
      mid (g i j) 6 0 = ink (v i j) ∧ (loc (g i j) 6 0 ∈ q (i,j) → v i j = some true) :=
    rec_spec (t := g i j) (hq (i,j)) _ _ (by simp)
  refine ⟨extendLane h,extendLane v,?_,?_,?_⟩
  · intro j hj
    let y : Fin (H+2) := ⟨j+1,by omega⟩
    have hl := (matchR hg hq hw 0 (by omega) y).1
    have hr := (left ⟨W+1,by omega⟩ y).1
    have e : g ⟨0,by omega⟩ y = blank := by simp [g,pad,blank]
    have f : g ⟨W+1,by omega⟩ y = blank := by simp [g,pad,blank]
    unfold extendLane
    rw [dite_eq_left (by omega),dite_eq_left (by omega)]
    exact ⟨(off_ink _).mp ((congrArg (fun t => mid t 12 6) e.symm).trans hl),
      (off_ink _).mp ((congrArg (fun t => mid t 0 6) f.symm).trans hr)⟩
  · intro i hi
    let x : Fin (W+2) := ⟨i+1,by omega⟩
    have hb := (matchU hg hq hw x 0 (by omega)).1
    have ht := (bot x ⟨H+1,by omega⟩).1
    have e : g x ⟨0,by omega⟩ = blank := by simp [g,pad,blank]
    have f : g x ⟨H+1,by omega⟩ = blank := by simp [g,pad,blank]
    unfold extendLane
    rw [dite_eq_left (by omega),dite_eq_left (by omega)]
    exact ⟨(off_ink _).mp ((congrArg (fun t => mid t 6 12) e.symm).trans hb),
      (off_ink _).mp ((congrArg (fun t => mid t 6 0) f.symm).trans ht)⟩
  · intro i hi j hj
    let x : Fin (W+2) := ⟨i+1,by omega⟩
    let y : Fin (H+2) := ⟨j+1,by omega⟩
    have l := left x y
    have r := matchR hg hq hw (i+1) (by omega) y
    have b := bot x y
    have t := matchU hg hq hw x (j+1) (by omega)
    rw [← pad_core a ⟨i,hi⟩ ⟨j,hj⟩]
    unfold extendLane
    rw [dite_eq_left (by omega),dite_eq_left (by omega),dite_eq_left (by omega),dite_eq_left (by omega)]
    exact ⟨q (x,y),hq (x,y),l.1,r.1,b.1,t.1,l.2,r.2,b.2,t.2⟩
end Ports

namespace Ports
variable {W H : ℕ}

def frame (W H : ℕ) (h : ℕ → ℕ → Mark) (i j : ℕ) : Mark :=
  if 1 ≤ i ∧ i ≤ W ∧ 1 ≤ j ∧ j ≤ H then h (i-1) (j-1) else none

theorem pad_network (a : Fin W → Fin H → Label) (ha : Network W H a) :
    Network (W+2) (H+2) (pad a).cell := by
  obtain ⟨h,v,hh,hv,hr⟩ := ha
  refine ⟨frame W H h, frame W H v,?_,?_,?_⟩
  · intro j _
    simp [frame]
  · intro i _
    simp [frame]
  · intro i hi j hj
    dsimp only [pad]
    split
    · rename_i hc
      have eh : frame W H h (i+1) j = h (i-1+1) (j-1) := by
        unfold frame
        split
        · rw [Nat.add_sub_cancel,Nat.sub_add_cancel hc.1]
        · rw [show i-1+1 = W by omega,(hh (j-1) (by omega)).2]
      have ev : frame W H v i (j+1) = v (i-1) (j-1+1) := by
        unfold frame
        split
        · rw [Nat.add_sub_cancel,Nat.sub_add_cancel hc.2.2.1]
        · rw [show j-1+1 = H by omega,(hv (i-1) (by omega)).2]
      rw [eh,ev]
      simp only [frame,ite_eq_left hc]
      exact hr (i-1) (by omega) (j-1) (by omega)
    · rename_i hc
      apply (blank_rule ..).mpr
      simp only [frame,ite_eq_right hc,true_and]
      constructor
      · split
        · rw [show i+1-1 = 0 by omega,(hh (j-1) (by omega)).1]
        · rfl
      · split
        · rw [show j+1-1 = 0 by omega,(hv (i-1) (by omega)).1]
        · rfl

theorem network_iff (a : Fin W → Fin H → Label) :
    Network W H a ↔ rawOK a (total (pad a)) := by
  rw [rawOK,exact_menu]
  exact ⟨fun ha => of_network _ (pad_network a ha),fun ⟨u,v⟩ => to_network a u v⟩
end Ports

namespace Ports
abbrev Line := List Label
abbrev Tape := List Mark
abbrev Panel := List Line

inductive Row : Line → Mark → Mark → Tape → Tape → Prop
  | nil (c : Mark) : Row [] c c [] []
  | cons {a : Label} {l m r b t : Mark} {as : Line} {B T : Tape} :
      Rule a l m b t → Row as m r B T → Row (a :: as) l r (b :: B) (t :: T)

inductive Run : Panel → Tape → Tape → Prop
  | nil (w : Tape) : Run [] w w
  | cons {l : Line} {p : Panel} {a b c : Tape} :
      Row l none none a b → Run p b c → Run (l :: p) a c

def Flat (w : ℕ) (p : Panel) := ∀ l ∈ p, l.length = w
def pixel (p : Panel) (x y : ℕ) : Label := (((p[y]?).getD [])[x]?).getD blank
def atBit (a : Tape) (i : ℕ) : Mark := (a[i]?).getD none

def samples (f : ℕ → Mark) (w : ℕ) := (List.range w).map f

theorem sample_len (f : ℕ → Mark) (w : ℕ) : (samples f w).length = w := by
  simp [samples]

theorem sample_at (f : ℕ → Mark) {w i : ℕ} (h : i < w) :
    atBit (samples f w) i = f i := by
  unfold atBit
  rw [List.getElem?_eq_getElem (by rwa [sample_len])]
  simp [samples]

theorem samples_none (f : ℕ → Mark) (w : ℕ) (hf : ∀ i < w, f i = none) :
    samples f w = List.replicate w none := by
  apply List.ext_getElem
  · simp [samples]
  · intro i hi hj
    simp only [sample_len] at hi
    simp [samples,hf i hi]

theorem Row.lengths {l : Line} {u v : Mark} {a b : Tape} (h : Row l u v a b) :
    a.length = l.length ∧ b.length = l.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem of_row {l : Line} {u v : Mark} {a b : Tape} (h : Row l u v a b) :
    ∃ f : ℕ → Mark, f 0 = u ∧ f l.length = v ∧ ∀ i (hi : i < l.length),
      Rule l[i] (f i) (f (i+1)) (atBit a i) (atBit b i) := by
  induction h with
  | nil c => exact ⟨fun _ => c,rfl,rfl,by simp⟩
  | @cons t u m v h k l a b ht _ ih =>
    obtain ⟨f,hm,hv,hf⟩ := ih
    refine ⟨fun i => Nat.casesOn i u f,rfl,hv,?_⟩
    rintro (_|i) hi
    · simpa [hm,atBit] using (show Rule t u (f 0) h k by rwa [hm])
    · exact hf i (by simpa using hi)

theorem mk_row {l : Line} {a b : Tape} (ha : a.length = l.length)
    (hb : b.length = l.length) (f : ℕ → Mark) (hf : ∀ i (hi : i < l.length),
      Rule l[i] (f i) (f (i+1)) (atBit a i) (atBit b i)) : Row l (f 0) (f l.length) a b := by
  induction l generalizing a b f with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at ha hb
    subst a b
    exact .nil _
  | cons x l ih =>
    cases a with
    | nil => simp at ha
    | cons y ys =>
      cases b with
      | nil => simp at hb
      | cons z zs =>
        exact .cons (hf 0 (by simp))
          (ih (a:=ys) (b:=zs) (by simpa using ha) (by simpa using hb)
            (fun i => f (i+1)) (fun i hi => hf (i+1) (by simpa using hi)))
end Ports

namespace Ports
variable {W : ℕ}
theorem of_run {p : Panel} {a b : Tape} (hw : Flat W p) (s : Run p a b) :
    ∃ h v : ℕ → ℕ → Mark,
     (∀ j < p.length, h 0 j = none ∧ h W j = none) ∧
     (∀ i < W, v i 0 = atBit a i ∧ v i p.length = atBit b i) ∧
     ∀ i < W, ∀ j < p.length,
       Rule (pixel p i j) (h i j) (h (i+1) j) (v i j) (v i (j+1)) := by
  induction s with
  | nil w =>
    exact ⟨fun _ _ => none,fun i _ => atBit w i,by simp,by simp,by simp⟩
  | @cons l p a b c ht _ ih =>
    obtain ⟨f,h0,hW,hf⟩ := of_row ht
    obtain ⟨h,v,bh,bv,hr⟩ := ih (fun u hu => hw u (by simp [hu]))
    have hl := hw l (by simp)
    refine ⟨fun i j => Nat.casesOn j (f i) (h i),fun i j => Nat.casesOn j (atBit a i) (v i),
      ?_, fun i hi => ⟨rfl,(bv i hi).2⟩, ?_⟩
    · rintro (_|j) hj
      · exact ⟨h0,hl ▸ hW⟩
      · exact bh j (by simpa using hj)
    · intro i hi
      rintro (_|j) hj
      · have hi' : i < l.length := by omega
        have hh := hf i hi'
        rw [← (bv i hi).1] at hh
        simpa [pixel, List.getElem?_eq_getElem hi'] using hh
      · exact hr i hi j (by simpa using hj)

theorem mk_run {p : Panel} (hw : Flat W p) (h v : ℕ → ℕ → Mark)
    (bh : ∀ j < p.length, h 0 j = none ∧ h W j = none)
    (hr : ∀ i < W, ∀ j < p.length,
       Rule (pixel p i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    Run p (samples (fun i => v i 0) W) (samples (fun i => v i p.length) W) := by
  induction p generalizing h v with
  | nil => exact .nil _
  | cons l p ih =>
    have hl := hw l (by simp)
    have h₁ := mk_row (l:=l) ((sample_len (fun i => v i 0) W).trans hl.symm)
      ((sample_len (fun i => v i 1) W).trans hl.symm) (fun i => h i 0) (by
        intro i hi
        have hi' : i < W := by omega
        rw [sample_at _ hi',sample_at _ hi']
        simpa [pixel, List.getElem?_eq_getElem hi] using hr i hi' 0 (by simp))
    obtain ⟨hl',hr'⟩ := bh 0 (by simp)
    rw [hl,hl',hr'] at h₁
    exact .cons h₁ (ih (fun u hu => hw u (by simp [hu])) (fun i j => h i (j+1))
      (fun i j => v i (j+1)) (fun j hj => bh (j+1) (by simpa using hj))
      (fun i hi j hj => hr i hi (j+1) (by simpa using hj)))

def board (W : ℕ) (p : Panel) (i : Fin W) (j : Fin p.length) : Label := pixel p i j

theorem panel_iff {p : Panel} (hw : Flat W p) :
    Run p (List.replicate W none) (List.replicate W none) ↔
    rawOK (board W p) (total (pad (board W p))) := by
  rw [← network_iff]
  constructor
  · intro h
    obtain ⟨h,v,bh,bv,hr⟩ := of_run hw h
    refine ⟨h,v,bh,?_,hr⟩
    intro i hi
    simpa [atBit,List.getElem?_eq_getElem (show i < (List.replicate W (none : Mark)).length by simpa)]
      using bv i hi
  · rintro ⟨h,v,bh,bv,hr⟩
    have r := mk_run hw h v bh hr
    rwa [samples_none _ _ (fun i hi => (bv i hi).1),samples_none _ _ (fun i hi => (bv i hi).2)] at r
end Ports

namespace Ports
def vert : Label := (.STRAIGHT,.r90)
def horiz : Label := (.STRAIGHT,.id)
def tr : Label := (.TURN,.fx)
def tl : Label := (.TURN,.id)
def br : Label := (.TURN,.r180)
def bl : Label := (.TURN,.fy)
def fork : Label := (.VARIABLE_A,.fx)
def joiner : Label := (.CLAUSE_3,.r90)

def ruleTest (t : Label) (l r d u : Mark) : Bool :=
  anyList (menu t.1) (fun D => decide (
    mid t 0 6 = ink l ∧ mid t 12 6 = ink r ∧ mid t 6 0 = ink d ∧ mid t 6 12 = ink u ∧
    (loc t 0 6 ∈ D → l = some true) ∧ (loc t 12 6 ∈ D → r = some false) ∧
    (loc t 6 0 ∈ D → d = some true) ∧ (loc t 6 12 ∈ D → u = some false)))

instance ruleDec (t : Label) (l r d u : Mark) : Decidable (Rule t l r d u) :=
  decidable_of_iff (ruleTest t l r d u = true)
    (by simp only [ruleTest, anyList_iff, decide_eq_true_eq, Rule, Assign])

def gap (x y : Mark) : Prop := x = y ∨ x = some false ∧ y = some true
instance gapDec (x y : Mark) : Decidable (gap x y) := by unfold gap; infer_instance

set_option maxRecDepth 6000 in
theorem vertical : ∀ l r b t : Mark,
    Rule vert l r b t ↔ l = none ∧ r = none ∧ b ≠ none ∧ gap t b := by decide +kernel

set_option maxRecDepth 6000 in
theorem horizontal : ∀ l r b t : Mark,
    Rule horiz l r b t ↔ b = none ∧ t = none ∧ l ≠ none ∧ gap r l := by decide +kernel

def pairRule (u v : Label) (b c s t : Mark) : Prop :=
  ∃ m : Mark, Rule u none m b s ∧ Rule v m none c t

instance pairDec (u v : Label) (b c s t : Mark) : Decidable (pairRule u v b c s t) := by
  unfold pairRule
  infer_instance

set_option maxRecDepth 6000 in
theorem fanning : ∀ b : Bool, ∀ s t : Mark,
    pairRule fork tl (some b) none s t ↔ gap s (some b) ∧ gap t (some b) := by decide +kernel

set_option maxRecDepth 6000 in
theorem joining : ∀ b c : Bool, ∀ s t : Mark,
    pairRule joiner bl (some b) (some c) s t ↔ gap s (some (b || c)) ∧ t = none := by decide +kernel

set_option maxRecDepth 6000 in
theorem seed : ∀ s t : Mark,
    pairRule tr tl none none s t ↔ ∃ b : Bool, gap s (some b) ∧ gap t (some (!b)) := by decide +kernel

set_option maxRecDepth 6000 in
theorem checkBit : ∀ b c : Bool, ∀ s t : Mark,
    pairRule br bl (some b) (some c) s t ↔ (b || c) = true ∧ s = none ∧ t = none := by decide +kernel
end Ports

namespace Ports
def fades : Tape → Tape → Prop := List.Forall₂ gap

theorem gap.refl (a : Mark) : gap a a := Or.inl rfl
theorem gap.trans : ∀ {x y z : Mark}, gap x y → gap y z → gap x z := by
  decide +kernel
theorem fades.refl (a : Tape) : fades a a := by
  induction a with
  | nil => exact .nil
  | cons x _ ih => exact .cons (gap.refl x) ih

theorem fades.trans {x y z : Tape} (u : fades x y) (v : fades y z) : fades x z := by
  induction u generalizing z with
  | nil => exact v
  | cons h _ ih =>
    cases v with
    | cons h' h'' => exact .cons (gap.trans h h') (ih h'')

theorem fades.append {x y z w : Tape} (u : fades x y) (v : fades z w) :
    fades (x ++ z) (y ++ w) := by
  induction u with
  | nil => exact v
  | cons h _ ih => exact .cons h ih

theorem Rule.raise {l r b b' u : Mark} {t : Label}
    (s : Rule t l r b u) (hb : gap b b') : Rule t l r b' u := by
  rcases hb with rfl | ⟨rfl,rfl⟩
  · exact s
  · obtain ⟨D,a,c,d,e,f,g,h,_,j⟩ := s
    exact ⟨D,a,c,d,e,f,g,h,fun _ => rfl,j⟩

theorem Row.raise {l : Line} {u v : Mark} {a a' b : Tape}
    (s : Row l u v a b) (h : fades a a') : Row l u v a' b := by
  induction s generalizing a' with
  | nil => cases h; exact .nil _
  | cons r _ ih =>
    cases h with
    | cons b c => exact .cons (r.raise b) (ih c)

theorem Run.raise {p : Panel} {a a' b : Tape} (s : Run p a b) (h : fades a a') :
    ∃ b', Run p a' b' ∧ fades b b' := by
  cases s with
  | nil => exact ⟨_,.nil _,h⟩
  | cons r rs => exact ⟨_,.cons (r.raise h) rs,fades.refl _⟩

theorem Run.append {p q : Panel} {a b c : Tape}
    (v : Run p a b) (w : Run q b c) : Run (p ++ q) a c := by
  induction v with
  | nil => exact w
  | cons r _ ih => exact .cons r (ih w)

theorem Run.split {p q : Panel} {a c : Tape}
    (h : Run (p ++ q) a c) : ∃ b, Run p a b ∧ Run q b c := by
  induction p generalizing a with
  | nil => exact ⟨_,.nil _,h⟩
  | cons l p ih =>
    cases h with
    | cons r rs =>
      obtain ⟨b,v,w⟩ := ih rs
      exact ⟨b,.cons r v,w⟩

theorem Row.append {u v w : Mark} {p q : Line} {a b c d : Tape}
    (h : Row p u v a c) (g : Row q v w b d) :
    Row (p ++ q) u w (a ++ b) (c ++ d) := by
  induction h with
  | nil => exact g
  | cons ht _ ih => exact .cons ht (ih g)

theorem Row.split {u w : Mark} {p q : Line} {a b d : Tape} (ha : a.length = p.length)
    (h : Row (p ++ q) u w (a ++ b) d) :
    ∃ v d₁ d₂, d = d₁ ++ d₂ ∧ Row p u v a d₁ ∧ Row q v w b d₂ := by
  induction p generalizing u a d with
  | nil =>
    simp at ha
    subst a
    exact ⟨_,[],_,rfl,.nil _,h⟩
  | cons t p ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases h with
      | cons ht hs =>
        obtain ⟨v,d₁,d₂,rfl,h1,h2⟩ := ih (by simpa using ha) hs
        exact ⟨v,_ :: d₁,d₂,rfl,.cons ht h1,h2⟩
end Ports

namespace Ports
abbrev Bits := List Bool
def pins (x : Bits) : Tape := x.map some
def idle (n : ℕ) : Tape := List.replicate n none
def port (w : ℕ) (x : Bits) : Tape := pins x ++ idle (w - x.length)

def passes (n : ℕ) := List.replicate n vert
def filler (n : ℕ) := List.replicate n blank

theorem idle_succ (n : ℕ) : idle (n+1) = none :: idle n := List.replicate_succ
theorem idle_end (n : ℕ) : idle (n+1) = idle n ++ [none] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [idle_succ n] at ih; rw [idle_succ, idle_succ n]; exact congrArg (none :: ·) ih

theorem fill_row (n : ℕ) : Row (filler n) none none (idle n) (idle n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    simp only [filler,List.replicate_succ,idle_succ]
    exact .cons ((blank_rule ..).mpr ⟨rfl,rfl,rfl,rfl⟩) ih

theorem fill_out {n : ℕ} {m : Mark} {y : Tape} (h : Row (filler n) m none (idle n) y) :
    m = none ∧ y = idle n := by
  induction n generalizing m y with
  | zero =>
    change Row [] _ _ [] _ at h
    cases h
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [filler,List.replicate_succ,idle_succ] at h
    cases h with
    | cons hc ht =>
      obtain ⟨rfl,_,_,rfl⟩ := (blank_rule ..).mp hc
      exact ⟨rfl,by rw [(ih ht).2,idle_succ]⟩

theorem pass_row (x : Bits) : Row (passes x.length) none none (pins x) (pins x) := by
  induction x with
  | nil => exact .nil _
  | cons b x ih =>
    simp only [passes,List.length_cons,List.replicate_succ,pins,List.map_cons]
    exact .cons ((vertical ..).mpr ⟨rfl,rfl,by simp,gap.refl _⟩) ih

theorem pass_out {x : Bits} {m : Mark} {y : Tape} (h : Row (passes x.length) none m (pins x) y) :
    m = none ∧ fades y (pins x) := by
  induction x generalizing y with
  | nil =>
    change Row [] _ _ [] _ at h
    cases h
    exact ⟨rfl,.nil⟩
  | cons b x ih =>
    simp only [passes,List.length_cons,List.replicate_succ,pins,List.map_cons] at h
    cases h with
    | cons hc ht =>
      obtain ⟨_,rfl,_,hd⟩ := (vertical ..).mp hc
      exact ⟨(ih ht).1,.cons hd (ih ht).2⟩

def keepLeft (p : Panel) := p.map (vert :: ·)
def keepRight (p : Panel) := p.map (· ++ [vert])

theorem left_run {p : Panel} {a c : Tape} (h : Run p a c) (b : Bool) :
    Run (keepLeft p) (some b :: a) (some b :: c) := by
  induction h with
  | nil => exact .nil _
  | cons t _ ih =>
    exact .cons (.cons ((vertical ..).mpr ⟨rfl,rfl,by simp,gap.refl _⟩) t) ih

theorem left_out {p : Panel} {a y : Tape} {b : Mark}
    (h : Run (keepLeft p) (b :: a) y) :
    ∃ c t, y = t :: c ∧ gap t b ∧ Run p a c := by
  induction p generalizing b a with
  | nil =>
    cases h
    exact ⟨_,_,rfl,gap.refl _,.nil _⟩
  | cons l p ih =>
    cases h with
    | cons t s =>
      cases t with
      | cons r u =>
        obtain ⟨_,rfl,_,hg⟩ := (vertical ..).mp r
        obtain ⟨c,t,rfl,ht,hc⟩ := ih s
        exact ⟨c,t,rfl,ht.trans hg,.cons u hc⟩
end Ports

namespace Ports

theorem right_run {p : Panel} {a c : Tape} (h : Run p a c) (b : Bool) :
    Run (keepRight p) (a ++ [some b]) (c ++ [some b]) := by
  induction h with
  | nil => exact .nil _
  | cons t _ ih =>
    exact .cons (t.append (.cons ((vertical ..).mpr ⟨rfl,rfl,by simp,gap.refl _⟩) (.nil _))) ih

theorem right_out {p : Panel} {a y : Tape} {b : Mark} (hf : Flat a.length p)
    (h : Run (keepRight p) (a ++ [b]) y) :
    ∃ c t, y = c ++ [t] ∧ gap t b ∧ Run p a c := by
  induction p generalizing a b with
  | nil =>
    cases h
    exact ⟨_,_,rfl,gap.refl _,.nil _⟩
  | cons l p ih =>
    have le := hf l (by simp)
    cases h with
    | cons hr s =>
      obtain ⟨v,d,e,rfl,hu,hv⟩ := Row.split (a:=a) (b:=[b]) le.symm hr
      cases hv with
      | cons r u =>
        cases u
        obtain ⟨rfl,_,_,hg⟩ := (vertical ..).mp r
        have hd : Flat d.length p := by
          rw [hu.lengths.2,le]
          exact fun x hx => hf x (by simp [hx])
        obtain ⟨c,t,rfl,ht,hc⟩ := ih hd s
        exact ⟨c,t,rfl,ht.trans hg,.cons hu hc⟩

def stretch (x y : Label) (n : ℕ) : Line :=
  x :: (List.replicate n horiz ++ [y])

theorem stretch_pass (n : ℕ) (b : Bool) :
    Row (List.replicate n horiz) (some b) (some b) (idle n) (idle n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ,idle_succ]
    exact .cons ((horizontal ..).mpr ⟨rfl,rfl,by simp,gap.refl _⟩) ih

theorem stretch_out {n : ℕ} {z : Tape} {m v : Mark}
    (h : Row (List.replicate n horiz) m v (idle n) z) :
    z = idle n ∧ gap v m := by
  induction n generalizing m z with
  | zero =>
    cases h
    exact ⟨rfl,gap.refl _⟩
  | succ n ih =>
    rw [List.replicate_succ,idle_succ] at h
    cases h with
    | cons r s =>
      obtain ⟨_,rfl,_,hg⟩ := (horizontal ..).mp r
      exact ⟨by rw [(ih s).1,idle_succ],(ih s).2.trans hg⟩

theorem stretch_run {a b : Label} {l r x y : Mark} {m : Bool}
    (h₁ : Rule a none (some m) l x) (h₂ : Rule b (some m) none r y) (n : ℕ) :
    Row (stretch a b n) none none (l :: (idle n ++ [r])) (x :: (idle n ++ [y])) :=
  .cons h₁ ((stretch_pass n m).append (.cons h₂ (.nil _)))

theorem stretch_inv {a b : Label} {l r : Mark} {z : Tape} {n : ℕ}
    (h : Row (stretch a b n) none none (l :: (idle n ++ [r])) z) :
    ∃ m v x y, z = x :: (idle n ++ [y]) ∧ Rule a none m l x ∧
      gap v m ∧ Rule b v none r y := by
  cases h with
  | cons r₁ s =>
    obtain ⟨v,d,e,rfl,hu,hv⟩ := Row.split (a:=idle n) (b:=[r]) (p:=List.replicate n horiz)
      (by simp [idle]) s
    cases hv with
    | cons r₂ r₃ =>
      cases r₃
      obtain ⟨rfl,hg⟩ := stretch_out hu
      exact ⟨_,_,_,_,rfl,r₁,hg,r₂⟩
end Ports

namespace Ports
def shifts (l : Line) (x y : Tape) : Prop :=
  Row l none none x y ∧ ∀ z, Row l none none x z → fades z y

theorem shifts.withLeft {l : Line} {u v : Tape} (h : shifts l u v) (x : Bits) :
    shifts (passes x.length ++ l) (pins x ++ u) (pins x ++ v) := by
  refine ⟨(pass_row x).append h.1,?_⟩
  intro z hz
  obtain ⟨m,a,b,rfl,h₁,h₂⟩ := Row.split (a:=pins x) (b:=u) (p:=passes x.length)
    (by simp [pins,passes]) hz
  obtain ⟨rfl,he⟩ := pass_out h₁
  exact he.append (h.2 b h₂)

def moveLine (fwd : Bool) : ℕ → Line
  | 0 => [vert]
  | n+1 => if fwd then stretch br tl n else stretch tr bl n

theorem toRight (n : ℕ) (b : Bool) :
    shifts (moveLine true n) (some b :: idle n) (idle n ++ [some b]) := by
  cases n with
  | zero =>
    exact ⟨pass_row [b],fun _ h => (pass_out (x:=[b]) h).2⟩
  | succ n =>
    rw [moveLine,ite_eq_left rfl,idle_end]
    have he : idle n ++ [none] = none :: idle n := (idle_end n).symm.trans (idle_succ n)
    rw [show (idle n ++ [none]) ++ [some b] = none :: (idle n ++ [some b]) by rw [he]; rfl]
    have ha : ∀ b : Bool, Rule br none (some b) (some b) none ∧
        Rule tl (some b) none none (some b) := by decide +kernel
    refine ⟨stretch_run (ha b).1 (ha b).2 n, ?_⟩
    intro z hz
    obtain ⟨m,v,x,y,rfl,hg,he,hf⟩ := stretch_inv hz
    have hb : ∀ (m v x y : Mark) (b : Bool), Rule br none m (some b) x →
        gap v m → Rule tl v none none y → x = none ∧ gap y (some b) := by decide +kernel
    obtain ⟨rfl,h⟩ := hb _ _ _ _ _ hg he hf
    exact .cons (gap.refl _) ((fades.refl _).append (.cons h .nil))

theorem toLeft (n : ℕ) (b : Bool) :
    shifts (moveLine false n) (idle n ++ [some b]) (some b :: idle n) := by
  cases n with
  | zero =>
    exact ⟨pass_row [b],fun _ h => (pass_out (x:=[b]) h).2⟩
  | succ n =>
    rw [moveLine,ite_eq_right (by decide : ¬false = true),idle_end]
    have he : idle n ++ [none] = none :: idle n := (idle_end n).symm.trans (idle_succ n)
    rw [show (idle n ++ [none]) ++ [some b] = none :: (idle n ++ [some b]) by rw [he]; rfl]
    have ha : ∀ b : Bool, Rule tr none (some (!b)) none (some b) ∧
        Rule bl (some (!b)) none (some b) none := by decide +kernel
    refine ⟨stretch_run (ha b).1 (ha b).2 n, ?_⟩
    intro z hz
    obtain ⟨m,v,x,y,rfl,hg,he,hf⟩ := stretch_inv hz
    have hb : ∀ (m v x y : Mark) (b : Bool), Rule tr none m none x →
        gap v m → Rule bl v none (some b) y → gap x (some b) ∧ y = none := by decide +kernel
    obtain ⟨h,rfl⟩ := hb _ _ _ _ _ hg he hf
    exact .cons h (fades.refl _)
end Ports

namespace Ports

/-- Finite planar programs. The indices count individual Boolean wires. -/
inductive Plan : ℕ → ℕ → Type
  | copy : Plan 1 2
  | merge : Plan 2 1
  | init : Plan 0 2
  | test : Plan 2 0
  | id (n : ℕ) : Plan n n
  | seq {m n k : ℕ} (a : Plan m n) (b : Plan n k) : Plan m k
  | left {m n : ℕ} (a : Plan m n) : Plan (m+1) (n+1)
  | right {m n : ℕ} (a : Plan m n) : Plan (m+1) (n+1)

namespace Plan
variable {m n k : ℕ}

def acts {m n : ℕ} : Plan m n → Bits → Bits → Prop
  | copy, x, y => ∃ b, x = [b] ∧ y = [b,b]
  | merge, x, y => ∃ b c, x = [b,c] ∧ y = [b || c]
  | init, x, y => x = [] ∧ ∃ b, y = [b,!b]
  | test, x, y => ∃ b c, x = [b,c] ∧ (b || c) = true ∧ y = []
  | id _, x, y => x = y
  | seq a b, x, y => ∃ v, a.acts x v ∧ b.acts v y
  | left a, x, y => ∃ b u v, x = b :: u ∧ y = b :: v ∧ a.acts u v
  | right a, x, y => ∃ b u v, x = u ++ [b] ∧ y = v ++ [b] ∧ a.acts u v

def areaCost {m n : ℕ} : Plan m n → ℕ
  | copy | merge | init | test => 2
  | id n => n
  | seq a b => a.areaCost + b.areaCost
  | left a => a.areaCost + 1
  | right a => a.areaCost + 1

def width {m n : ℕ} : Plan m n → ℕ
  | copy | merge | init | test => 2
  | id n => n
  | seq a b => max a.width b.width
  | left a => a.width + 1
  | right a => a.width + 1

def pairLine (a b : Label) (w : ℕ) : Panel := [[a,b] ++ filler (w-2)]

def draw {m n : ℕ} : Plan m n → ℕ → Panel
  | copy, w => pairLine fork tl w
  | merge, w => pairLine joiner bl w
  | init, w => pairLine tr tl w
  | test, w => pairLine br bl w
  | id _, _ => []
  | seq a b, w => a.draw w ++ b.draw w
  | left a, w => keepLeft (a.draw (w-1))
  | @right m n a, w =>
    (passes m ++ moveLine true (w-1-m)) ::
    (keepRight (a.draw (w-1)) ++ [passes n ++ moveLine false (w-1-n)])

theorem sizes (d : Plan m n) : m ≤ d.width ∧ n ≤ d.width ∧ d.width ≤ d.areaCost := by
  induction d <;> simp only [width,areaCost] <;> omega

theorem height (d : Plan m n) (w : ℕ) : (d.draw w).length ≤ 2*d.areaCost := by
  induction d generalizing w with
  | left _ ih | right _ ih =>
    have hh := ih (w-1)
    simp only [draw,areaCost,List.length_cons,List.length_append, keepLeft, keepRight,
      List.length_nil,List.length_map]
    omega
  | seq _ _ i j =>
    have := i w
    have := j w
    simp only [draw,areaCost,List.length_append]
    omega
  | _ => simp [draw,areaCost,pairLine]

theorem stretched (fwd : Bool) (n : ℕ) : (moveLine fwd n).length = n+1 := by
  cases n <;> cases fwd <;> simp [moveLine,stretch]

theorem flat (d : Plan m n) (w : ℕ) (hw : d.width ≤ w) : Flat w (d.draw w) := by
  induction d generalizing w with
  | left a ih =>
    rw [width] at hw
    intro l hl
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    rw [List.length_cons, ih (w-1) (by omega) _ hu]
    omega
  | @right m n a ih =>
    have hp := a.sizes
    rw [width] at hw
    intro l hl
    simp only [draw, List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|h|rfl
    · simp only [passes,List.length_append,List.length_replicate,stretched]
      omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rw [List.length_append, ih (w-1) (by omega) _ hu, List.length_singleton]
      omega
    · simp only [passes,List.length_append,List.length_replicate,stretched]
      omega
  | seq a b i j =>
    rw [width,max_le_iff] at hw
    intro l hl
    exact (List.mem_append.mp hl).elim (i _ hw.1 _) (j _ hw.2 _)
  | id => simp [draw,Flat]
  | _ =>
    simp [Flat,width,draw,pairLine,filler] at *
    omega
end Plan
end Ports

namespace Ports

theorem port_one (b : Bool) {w : ℕ} (hw : 2 ≤ w) :
    port w [b] = some b :: none :: idle (w-2) := by
  simp only [port,pins,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    List.cons_append,List.nil_append]
  rw [show w-(0+1) = w-2+1 by omega,idle_succ]

theorem port_zero {w : ℕ} (hw : 2 ≤ w) :
    port w [] = none :: none :: idle (w-2) := by
  change idle w = _
  have e := idle_succ (w-2+1)
  rw [idle_succ (w-2),show w-2+1+1 = w by omega] at e
  exact e

theorem port_last (x : Bits) (w : ℕ) (b : Bool) :
    port (w+1) (x ++ [b]) = pins x ++ (some b :: idle (w-x.length)) := by
  simp [port,pins]

theorem port_first (x : Bits) (w : ℕ) (b : Bool) :
    port (w+1) (b :: x) = some b :: port w x := by simp [port,pins]

theorem port_length {x : Bits} {w : ℕ} (hw : x.length ≤ w) :
    (port w x).length = w := by simp [port,pins,idle,Nat.add_sub_of_le hw]

theorem port_erase (x : Bits) (w : ℕ) : port w x = pins x ++ idle (w-x.length) := rfl

theorem pair_run {a b : Label} {c d t u : Mark} (h : pairRule a b c d t u) (w : ℕ) :
    Run (Plan.pairLine a b w) (c :: d :: idle (w-2)) (t :: u :: idle (w-2)) := by
  obtain ⟨m,e,f⟩ := h
  exact .cons (.cons e (.cons f (fill_row _))) (.nil _)

theorem pair_inv {a b : Label} {c d : Mark} {w : ℕ} {y : Tape}
    (h : Run (Plan.pairLine a b w) (c :: d :: idle (w-2)) y) :
    ∃ t u, y = t :: u :: idle (w-2) ∧ pairRule a b c d t u := by
  cases h with
  | cons hr s =>
    cases s
    cases hr with
    | cons r t =>
      cases t with
      | cons r' t' =>
        obtain ⟨rfl,rfl⟩ := fill_out t'
        exact ⟨_,_,rfl,_,r,r'⟩

theorem shifts.pre {p : Panel} {l : Line} {a b c : Tape}
    (hh : shifts l a b) (h : Run (l :: p) a c) : ∃ d, Run p b d ∧ fades c d := by
  cases h with
  | cons r s => exact s.raise (hh.2 _ r)

theorem tail_row {p : Panel} {l : Line} {a b : Tape}
    (h : Run (p ++ [l]) a b) : ∃ d, Run p a d ∧ Row l none none d b := by
  obtain ⟨d,h₁,h₂⟩ := Run.split h
  cases h₂ with
  | cons r s =>
    cases s
    exact ⟨_,h₁,r⟩

end Ports

namespace Ports
namespace Plan
variable {m n k : ℕ}

theorem length_out (a : Plan m n) {x y : Bits} (hx : x.length = m)
    (h : a.acts x y) : y.length = n := by
  induction a generalizing x y with
  | copy => obtain ⟨b,rfl,rfl⟩ := h; rfl
  | merge => obtain ⟨b,c,rfl,rfl⟩ := h; rfl
  | init => obtain ⟨rfl,b,rfl⟩ := h; rfl
  | test => obtain ⟨b,c,rfl,_,rfl⟩ := h; rfl
  | id => rw [acts] at h; rwa [← h]
  | seq a b i j => obtain ⟨v,h₁,h₂⟩ := h; exact j (i hx h₁) h₂
  | left a i =>
    obtain ⟨b,u,v,rfl,rfl,h⟩ := h
    rw [List.length_cons,i (by simpa using hx) h]
  | right a i =>
    obtain ⟨b,u,v,rfl,rfl,h⟩ := h
    rw [List.length_append,i (by simpa using hx) h]
    rfl

theorem right_draw (a : Plan m n) (w : ℕ) :
    (right a).draw (w+1) =
    (passes m ++ moveLine true (w-m)) ::
    (keepRight (a.draw w) ++ [passes n ++ moveLine false (w-n)]) := by
  simp [draw]

theorem left_draw (a : Plan m n) (w : ℕ) :
    (left a).draw (w+1) = keepLeft (a.draw w) := by simp [draw]

theorem complete (a : Plan m n) {w : ℕ} (hw : a.width ≤ w)
    {x y : Bits} (hx : x.length = m) (h : a.acts x y) :
    Run (a.draw w) (port w x) (port w y) := by
  induction a generalizing x y w with
  | copy =>
    obtain ⟨b,rfl,rfl⟩ := h
    rw [port_one b hw]
    exact pair_run ((fanning ..).mpr ⟨gap.refl _,gap.refl _⟩) w
  | merge =>
    obtain ⟨b,c,rfl,rfl⟩ := h
    rw [port_one _ hw]
    exact pair_run ((joining ..).mpr ⟨gap.refl _,rfl⟩) w
  | init =>
    obtain ⟨rfl,b,rfl⟩ := h
    rw [port_zero hw]
    exact pair_run ((seed ..).mpr ⟨b,gap.refl _,gap.refl _⟩) w
  | test =>
    obtain ⟨b,c,rfl,he,rfl⟩ := h
    rw [port_zero hw]
    exact pair_run ((checkBit ..).mpr ⟨he,rfl,rfl⟩) w
  | id =>
    rw [acts] at h
    rw [draw,h]
    exact .nil _
  | seq a b i j =>
    obtain ⟨v,hu,hv⟩ := h
    rw [width,max_le_iff] at hw
    exact (i hw.1 hx hu).append (j hw.2 (a.length_out hx hu) hv)
  | left a i =>
    obtain ⟨b,u,v,rfl,rfl,h⟩ := h
    rw [width] at hw
    cases w with
    | zero => omega
    | succ w =>
      rw [left_draw,port_first,port_first]
      exact left_run (i (by omega) (by simpa using hx) h) b
  | right a i =>
    obtain ⟨b,u,v,rfl,rfl,h⟩ := h
    rw [width] at hw
    cases w with
    | zero => omega
    | succ w =>
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hx
      have hy := a.length_out hx h
      rw [right_draw,port_last,port_last]
      simp only [← hx,← hy]
      refine Run.cons ((toRight _ b).withLeft u).1 ?_
      rw [← List.append_assoc]
      have hh := right_run (i (w:=w) (by omega) hx h) b
      exact hh.append (.cons (by rw [port_erase,List.append_assoc]; exact
        ((toLeft _ b).withLeft v).1) (.nil _))
end Plan
end Ports

namespace Ports
namespace Plan
variable {m n : ℕ}

private theorem parts2 {x : Bits} (hx : x.length = 2) : ∃ b c, x = [b,c] := by
  rcases x with _|⟨b,x⟩
  · simp at hx
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show x.length = 1 by simpa using hx)
  exact ⟨b,c,rfl⟩

private theorem lastBit {x : Bits} (h : x ≠ []) : ∃ u b, x = u ++ [b] :=
  ⟨_,_,(List.dropLast_append_getLast h).symm⟩

theorem sound (a : Plan m n) {w : ℕ} (hw : a.width ≤ w)
    {x : Bits} {z : Tape} (hx : x.length = m) (h : Run (a.draw w) (port w x) z) :
    ∃ y, a.acts x y ∧ fades z (port w y) := by
  induction a generalizing x z w with
  | copy =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hx
    rw [port_one b hw, draw] at h
    obtain ⟨s,t,rfl,hs⟩ := pair_inv h
    have ht := (fanning ..).mp hs
    exact ⟨[b,b],⟨b,rfl,rfl⟩,.cons ht.1 (.cons ht.2 (fades.refl _))⟩
  | merge =>
    obtain ⟨b,c,rfl⟩ := parts2 hx
    rw [draw] at h
    obtain ⟨s,t,rfl,hs⟩ := pair_inv (c:=some b) (d:=some c) h
    obtain ⟨ht,rfl⟩ := (joining ..).mp hs
    exact ⟨[b || c],⟨b,c,rfl,rfl⟩,by rw [port_one _ hw]; exact .cons ht (fades.refl _)⟩
  | init =>
    obtain rfl := List.length_eq_zero_iff.mp hx
    rw [port_zero hw,draw] at h
    obtain ⟨s,t,rfl,hs⟩ := pair_inv h
    obtain ⟨b,h₁,h₂⟩ := (seed ..).mp hs
    exact ⟨[b,!b],⟨rfl,b,rfl⟩,.cons h₁ (.cons h₂ (fades.refl _))⟩
  | test =>
    obtain ⟨b,c,rfl⟩ := parts2 hx
    rw [draw] at h
    obtain ⟨s,t,rfl,hs⟩ := pair_inv (c:=some b) (d:=some c) h
    obtain ⟨he,rfl,rfl⟩ := (checkBit ..).mp hs
    exact ⟨[],⟨b,c,rfl,he,rfl⟩,by rw [port_zero hw]; exact fades.refl _⟩
  | id =>
    rw [draw] at h
    cases h
    exact ⟨x,rfl,fades.refl _⟩
  | seq a b i j =>
    rw [draw] at h
    rw [width,max_le_iff] at hw
    obtain ⟨v,h₁,h₂⟩ := h.split
    obtain ⟨s,he,hs⟩ := i hw.1 hx h₁
    obtain ⟨t,ht,hu⟩ := h₂.raise hs
    obtain ⟨y,hg,hy⟩ := j hw.2 (a.length_out hx he) ht
    exact ⟨y,⟨s,he,hg⟩,hu.trans hy⟩
  | left a i =>
    rw [width] at hw
    cases w with
    | zero => omega
    | succ w =>
      cases x with
      | nil => simp at hx
      | cons b u =>
        rw [left_draw,port_first] at h
        obtain ⟨c,t,rfl,hg,hr⟩ := left_out h
        obtain ⟨y,hy,hf⟩ := i (by omega) (by simpa using hx) hr
        exact ⟨b::y,⟨b,u,y,rfl,rfl,hy⟩,by rw [port_first]; exact .cons hg hf⟩
  | right a i =>
    rw [width] at hw
    cases w with
    | zero => omega
    | succ w =>
      obtain ⟨u,b,rfl⟩ := lastBit
        (show x ≠ [] by intro e; simp [e] at hx)
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hx
      rw [right_draw,port_last] at h
      simp only [← hx] at h
      obtain ⟨d,hd,hg⟩ := ((toRight (w-u.length) b).withLeft u).pre h
      rw [← List.append_assoc] at hd
      obtain ⟨e,he,hr⟩ := tail_row hd
      have ha := a.flat w (by omega)
      have hs : Flat (port w u).length (a.draw w) := by
        rw [port_length (by have := a.sizes; omega)]
        exact ha
      obtain ⟨c,t,rfl,ht,hc⟩ := right_out (a:=port w u) hs he
      obtain ⟨y,hy,hf⟩ := i (by omega) hx hc
      have hn := a.length_out hx hy
      have hm := hr.raise (hf.append (.cons ht .nil))
      simp only [← hn] at hm
      rw [port_erase,List.append_assoc] at hm
      refine ⟨y ++ [b],⟨b,u,y,rfl,rfl,hy⟩,?_⟩
      rw [port_last]
      exact hg.trans (((toLeft _ b).withLeft y).2 _ hm)
end Plan
end Ports

namespace Ports
namespace Plan

def array (d : Plan 0 0) := board d.width (d.draw d.width)

theorem network (d : Plan 0 0) :
    d.acts [] [] ↔ rawOK d.array (total (pad d.array)) := by
  rw [array,← panel_iff (d.flat _ le_rfl)]
  constructor
  · exact fun h => d.complete le_rfl rfl h
  · intro h
    obtain ⟨y,hy,_⟩ := d.sound (w:=d.width) le_rfl (x:=[]) rfl h
    have he := List.length_eq_zero_iff.mp (d.length_out rfl hy)
    exact he ▸ hy

theorem to_lattice (d : Plan 0 0) (k : ℕ) :
    let X := {z | z ∈ explicitList d.array k}
    let b := budget d.array k (total (pad d.array))
    (d.acts [] [] ↔ ∃ L : List (RatHalfspace (3+k)), IsRatRelaxation X L ∧ L.length ≤ b) ∧
    (d.acts [] [] ↔ ∃ L : List (Halfspace (3+k)), IsRelaxation X L ∧ L.length ≤ b) := by
  rw [network]
  exact (explicit_reduction d.array k (total (pad d.array))).2.2
end Plan
end Ports

end AuditQ20
end



/- Reduction of general finite NAND straight-line programs to both 
   relaxation decision problems, in each fixed dimension 3+k.
   The ordering, fanout, output and polarities are all generated. -/
noncomputable section
namespace AuditQ20
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Ports
namespace Plan
variable {m n k : ℕ}
theorem do_left (a : Plan m n) (b : Bool) (u y : Bits) :
    a.left.acts (b :: u) y ↔ ∃ z, a.acts u z ∧ y = b :: z := by
  rw [acts]
  constructor
  · rintro ⟨d,v,w,he,rfl,g⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ⟨_,g,rfl⟩
  · rintro ⟨z,h,rfl⟩
    exact ⟨_,_,_,rfl,rfl,h⟩

theorem do_right (a : Plan m n) (b : Bool) (u y : Bits) :
    a.right.acts (u ++ [b]) y ↔ ∃ z, a.acts u z ∧ y = z ++ [b] := by
  rw [acts]
  constructor
  · rintro ⟨d,v,w,he,rfl,g⟩
    obtain rfl : u = v := List.append_inj_left' he rfl
    obtain rfl : b = d := (List.cons.inj (List.append_inj_right' he rfl)).1
    exact ⟨_,g,rfl⟩
  · rintro ⟨z,h,rfl⟩
    exact ⟨_,_,_,rfl,rfl,h⟩

theorem do_seq (a : Plan m n) (d : Plan n k) (x y : Bits) :
    (a.seq d).acts x y ↔ ∃ v, a.acts x v ∧ d.acts v y := by rw [acts]
theorem do_copy (b : Bool) (y : Bits) : copy.acts [b] y ↔ y = [b,b] := by simp [acts]
theorem do_merge (b c : Bool) (y : Bits) : merge.acts [b,c] y ↔ y = [b || c] := by cases b <;> cases c <;> simp [acts]
theorem do_init (y : Bits) : init.acts [] y ↔ ∃ b : Bool, y = [b,!b] := by simp [acts]
theorem do_test (b c : Bool) (y : Bits) :
    test.acts [b,c] y ↔ (b || c) = true ∧ y = [] := by cases b <;> cases c <;> simp [acts]

def pair (b : Bool) : Bits := [b,!b]

/-- Insert a free pair, duplicate both coordinates, and check both outer seams. -/
def flip : Plan 2 2 :=
  init.left.right.seq <|
  copy.left.right.right.seq <|
  copy.left.left.left.right.seq <|
  test.right.right.right.right.seq test.left.left

end Plan
end Ports

namespace Ports
namespace Plan
theorem rt1 {m n : ℕ} (a : Plan m n) (b : Bool) (z : Bits) :
    a.right.acts [b] z ↔ ∃ u, a.acts [] u ∧ z = u ++ [b] :=
  do_right a b [] z
theorem rt2 {m n : ℕ} (a : Plan m n) (b c : Bool) (z : Bits) :
    a.right.acts [b,c] z ↔ ∃ u, a.acts [b] u ∧ z = u ++ [c] :=
  do_right a c [b] z
theorem rt3 {m n : ℕ} (a : Plan m n) (b c d : Bool) (z : Bits) :
    a.right.acts [b,c,d] z ↔ ∃ u, a.acts [b,c] u ∧ z = u ++ [d] :=
  do_right a d [b,c] z
theorem rt4 {m n : ℕ} (a : Plan m n) (b c d e : Bool) (z : Bits) :
    a.right.acts [b,c,d,e] z ↔ ∃ u, a.acts [b,c,d] u ∧ z = u ++ [e] :=
  do_right a e [b,c,d] z
theorem rt5 {m n : ℕ} (a : Plan m n) (b c d e f : Bool) (z : Bits) :
    a.right.acts [b,c,d,e,f] z ↔ ∃ u, a.acts [b,c,d,e] u ∧ z = u ++ [f] :=
  do_right a f [b,c,d,e] z
theorem rt6 {m n : ℕ} (a : Plan m n) (b c d e f g : Bool) (z : Bits) :
    a.right.acts [b,c,d,e,f,g] z ↔ ∃ u, a.acts [b,c,d,e,f] u ∧ z = u ++ [g] :=
  do_right a g [b,c,d,e,f] z
theorem rt7 {m n : ℕ} (a : Plan m n) (b c d e f g h : Bool) (z : Bits) :
    a.right.acts [b,c,d,e,f,g,h] z ↔ ∃ u, a.acts [b,c,d,e,f,g] u ∧ z = u ++ [h] :=
  do_right a h [b,c,d,e,f,g] z
end Plan
end Ports

namespace Ports
namespace Plan

theorem do_flip (b : Bool) (z : Bits) : flip.acts [b,!b] z ↔ z = [!b,b] := by
  cases b <;> simp [flip, do_seq, do_left,rt2,rt3,rt4,rt5,rt6,do_init,do_test,do_copy]

end Plan
end Ports

namespace Ports
namespace Plan
def dup : Plan 2 4 :=
  copy.right.seq <| copy.left.left.seq flip.left.right
def pick : Plan 1 2 :=
  init.left.seq <| copy.left.right.seq test.right.right
def widen : Plan 2 4 :=
  copy.right.seq <| copy.right.right.seq flip.left.left
def endcaps : Plan 6 2 := test.right.right.right.right.seq test.left.left
theorem do_dup (b : Bool) (z : Bits) :
    dup.acts [b,!b] z ↔ z = [b,!b,b,!b] := by
  simp [dup,do_seq,do_left,rt2,rt4,do_copy,do_flip]

theorem do_widen (b : Bool) (z : Bits) :
    widen.acts [b,!b] z ↔ z = [b,b,!b,b] := by
  simp [widen,do_seq,do_left,rt2,rt3,do_copy,do_flip]

theorem do_pick (b : Bool) (z : Bits) :
    pick.acts [b] z ↔ ∃ d : Bool, (b || d) = true ∧ z = [d,!d] := by
  cases b <;> simp [pick,do_seq,do_left,rt3,rt4,do_copy,do_init,do_test]

theorem do_endcaps (a b c d e f : Bool) (z : Bits) :
    endcaps.acts [a,b,c,d,e,f] z ↔
      (a || b) = true ∧ (e || f) = true ∧ z = [c,d] := by
  simp [endcaps,do_seq,do_left,rt3,rt4,rt5,rt6,do_test,and_assoc]

end Plan
end Ports

namespace Ports
namespace Plan

def nandPlan : Plan 4 2 :=
  flip.left.left.seq <| merge.left.right.seq <| pick.left.right.seq <|
    flip.left.right.seq <| widen.left.right.seq endcaps

theorem do_widen_rev (b : Bool) (z : Bits) :
    widen.acts [!b,b] z ↔ z = [!b,!b,b,!b] := by simpa using do_widen (!b) z

theorem do_NAND (a b : Bool) (z : Bits) :
    nandPlan.acts [a,!a,b,!b] z ↔ z = [!(a && b),a && b] := by
  simp only [nandPlan,do_seq,do_left,rt3,rt4,do_flip,do_merge,do_pick,
    exists_eq_left,List.cons_append,List.nil_append]
  constructor
  · rintro ⟨_,⟨_,⟨_,⟨d,h,rfl⟩,rfl⟩,rfl⟩,g⟩
    simp only [rt4,do_left,do_flip,do_widen_rev,exists_eq_left,List.cons_append,List.nil_append,do_endcaps] at g
    cases a <;> cases b <;> cases d <;> simp_all
  · rintro rfl
    refine ⟨_,⟨_,⟨_,⟨a && b,by cases a <;> cases b <;> decide,rfl⟩,rfl⟩,rfl⟩,?_⟩
    simp only [rt4,do_left,do_flip,do_widen_rev,exists_eq_left,List.cons_append,List.nil_append,do_endcaps]
    cases a <;> cases b <;> decide

end Plan
end Ports

namespace Ports
namespace Plan
theorem rt8 {m n : ℕ} (a : Plan m n) (b c d e f g h i : Bool) (z : Bits) :
    a.right.acts [b,c,d,e,f,g,h,i] z ↔ ∃ u, a.acts [b,c,d,e,f,g,h] u ∧ z = u ++ [i] :=
  do_right a i [b,c,d,e,f,g,h] z
end Plan
end Ports

namespace Ports
namespace Plan

def negAnd (a b : Bool) := !(a && b)
theorem nand_exact (a b : Bool) (z : Bits) :
    nandPlan.acts [a,!a,b,!b] z ↔ z = [negAnd a b,!negAnd a b] := by
  simpa [negAnd] using do_NAND a b z

def parity : Plan 4 2 :=
  dup.right.right.seq <| dup.left.left.left.left.seq <|
  nandPlan.left.left.right.right.seq <| dup.left.left.right.right.seq <|
  nandPlan.right.right.right.right.seq <| nandPlan.left.left.seq nandPlan

theorem do_parity (a b : Bool) (z : Bits) :
    parity.acts [a,!a,b,!b] z ↔ z = [a ^^ b,!(a ^^ b)] := by
  simp only [parity,do_seq,do_left,rt3,rt4,rt5,rt6,rt7,rt8,
    do_dup,nand_exact,exists_eq_left,List.cons_append,List.nil_append]
  cases a <;> cases b <;> rfl

def controlFirst : Plan 4 4 := dup.right.right.seq parity.left.left
def controlLast : Plan 4 4 := dup.left.left.seq parity.right.right
def cross : Plan 4 4 := controlFirst.seq (controlLast.seq controlFirst)

theorem do_first (a b : Bool) (z : Bits) :
    controlFirst.acts [a,!a,b,!b] z ↔ z = [a,!a,a ^^ b,!(a ^^ b)] := by
  simp only [controlFirst,do_seq,rt3,rt4,do_left,do_dup,do_parity,
    exists_eq_left,List.cons_append,List.nil_append]

theorem do_last (a b : Bool) (z : Bits) :
    controlLast.acts [a,!a,b,!b] z ↔ z = [a ^^ b,!(a ^^ b),b,!b] := by
  simp only [controlLast,do_seq,rt5,rt6,do_left,do_dup,do_parity,
    exists_eq_left,List.cons_append,List.nil_append]

theorem do_cross (a b : Bool) (z : Bits) :
    cross.acts [a,!a,b,!b] z ↔ z = [b,!b,a,!a] := by
  simp only [cross,do_seq,do_first,do_last,exists_eq_left]
  cases a <;> cases b <;> rfl

end Plan
end Ports

namespace Ports
namespace Plan
variable {m n : ℕ}

def retype {p q : ℕ} (a : Plan m n) (hm : m = p) (hn : n = q) : Plan p q :=
  hm ▸ hn ▸ a

theorem re_act {p q : ℕ} (a : Plan m n) (hm : m = p) (hn : n = q) :
    (a.retype hm hn).acts = a.acts := by subst p q; rfl

theorem re_cost {p q : ℕ} (a : Plan m n) (hm : m = p) (hn : n = q) :
    (a.retype hm hn).areaCost = a.areaCost := by subst p q; rfl

def trailing (a : Plan m n) : (k : ℕ) → Plan (k+m) (k+n)
  | 0 => a.retype (by omega) (by omega)
  | k+1 => (a.trailing k).right.retype (by omega) (by omega)

theorem trailing_cost (a : Plan m n) (k : ℕ) :
    (a.trailing k).areaCost = a.areaCost + k := by
  induction k with
  | zero => rw [trailing,re_cost,Nat.add_zero]
  | succ k ih => rw [trailing,re_cost,areaCost,ih, Nat.add_assoc]

theorem trailing_act (a : Plan m n) (x y t : Bits) {k : ℕ} (ht : t.length = k) :
    (a.trailing k).acts (x ++ t) y ↔ ∃ z, a.acts x z ∧ y = z ++ t := by
  induction k generalizing t y with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp ht
    simp [trailing,re_act]
  | succ k ih =>
    obtain ⟨v,b,rfl⟩ : ∃ v b, t = v ++ [b] :=
      ⟨_,_, (List.dropLast_append_getLast (show t ≠ [] by intro e; simp [e] at ht)).symm⟩
    have hv : v.length = k := by simpa using ht
    rw [trailing,re_act,← List.append_assoc,do_right]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (ih z v hv).mp hz
      exact ⟨u,hu,List.append_assoc ..⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u ++ v,(ih _ v hv).mpr ⟨_,hu,rfl⟩,(List.append_assoc ..).symm⟩

def discard : Plan 1 0 := init.left.seq (merge.left.seq test)
def requireBit : Plan 2 0 := copy.right.seq (test.right.seq discard)

theorem do_discard (b : Bool) (z : Bits) : discard.acts [b] z ↔ z = [] := by
  cases b <;> simp [discard,do_seq,do_left,do_merge,do_init,do_test]

theorem do_requireBit (b : Bool) (z : Bits) :
    requireBit.acts [b,!b] z ↔ b = true ∧ z = [] := by
  cases b <;> simp [requireBit,do_seq,rt2,rt3,do_copy,do_test,do_discard]

end Plan
end Ports

namespace Ports
namespace Plan

@[reducible] def wires : ℕ → ℕ
  | 0 => 0
  | n+1 => wires n + 2

theorem wires_eq (n : ℕ) : wires n = 2*n := by
  induction n <;> simp [wires, *,Nat.mul_succ]

def code : Bits → Bits
  | [] => []
  | b :: bs => b :: (!b) :: code bs

theorem length_code (x : Bits) : (code x).length = wires x.length := by
  induction x <;> simp [code,wires, *]

def pull : {n : ℕ} → (i : Fin n) → Plan (wires n) (wires n + 2)
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (dup.trailing (wires n)) (fun j =>
      ((pull j).left.left).seq (cross.trailing (wires n))) i

theorem pull_head (n : ℕ) : pull (0 : Fin (n+1)) = dup.trailing (wires n) := by
  rw [pull]; rfl

theorem pull_next {n : ℕ} (j : Fin n) :
    pull j.succ = ((pull j).left.left).seq (cross.trailing (wires n)) := by
  rw [pull]; rfl

theorem pull_act (x : Bits) {n : ℕ} (hx : x.length = n) (i : Fin n) (y : Bits) :
    (pull i).acts (code x) y ↔ y = code (x[i.val]'(hx.symm ▸ i.isLt) :: x) := by
  induction x generalizing n i y with
  | nil => subst n; exact Fin.elim0 i
  | cons b x ih =>
    subst n
    have hn := length_code x
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [pull_head]
      simp only [code,Fin.val_zero,List.getElem_cons_zero]
      refine (trailing_act dup [b,!b] y (code x) hn).trans ?_
      simp [do_dup]
    · rw [pull_next,do_seq]
      simp only [code,Fin.val_succ,List.getElem_cons_succ,do_left,ih rfl,
        exists_eq_left]
      refine (trailing_act cross [b,!b,x[j.val],!x[j.val]] y (code x) hn).trans ?_
      simp [do_cross]

def drain : (n : ℕ) → Plan (wires n) 0
  | 0 => id 0
  | n+1 => (test.trailing (wires n)).seq (drain n)

theorem drain_act (x : Bits) {n : ℕ} (hx : x.length = n) (y : Bits) :
    (drain n).acts (code x) y ↔ y = [] := by
  subst n
  induction x with
  | nil => simp [drain,acts,code,eq_comm]
  | cons b x ih =>
    rw [List.length_cons, drain, do_seq, code]
    have he (z : Bits) : (test.trailing (wires x.length)).acts (b::(!b)::code x) z ↔ z = code x := by
      refine (trailing_act test [b,!b] z (code x) (length_code x)).trans ?_
      cases b <;> simp [do_test]
    simp only [he,exists_eq_left,ih]

end Plan
end Ports

namespace Ports
namespace Plan

def pinTrue : Plan 0 2 := init.seq (dup.seq requireBit.right.right)
def pin : Mark → Plan 0 2
  | none => init
  | some true => pinTrue
  | some false => pinTrue.seq flip

def permits (a : Mark) (b : Bool) := a = none ∨ a = some b

theorem pin_action (a : Mark) (y : Bits) :
    (pin a).acts [] y ↔ ∃ b, permits a b ∧ y = [b,!b] := by
  have ht (z : Bits) : pinTrue.acts [] z ↔ z = [true,false] := by
    simp only [pinTrue,do_seq,do_init]
    constructor
    · rintro ⟨_,⟨b,rfl⟩,h⟩
      simp only [do_dup,exists_eq_left,rt4,rt3,do_requireBit] at h
      rcases h with ⟨_,⟨_,⟨rfl,rfl⟩,rfl⟩,rfl⟩
      rfl
    · rintro rfl
      exact ⟨_,⟨true,rfl⟩,_,(do_dup true _).mpr rfl,
        (rt4 _ _ _ _ _ _).mpr ⟨_,(rt3 _ _ _ _ _).mpr
          ⟨[],(do_requireBit _ _).mpr ⟨rfl,rfl⟩,rfl⟩,rfl⟩⟩
  have hf (z : Bits) : flip.acts [true,false] z ↔ z = [false,true] := do_flip true _
  rcases a with _|(_|_) <;> simp [pin,permits,ht,hf,do_seq,do_init]

def prepare : (s : Tape) → Plan 0 (wires s.length)
  | [] => id 0
  | a :: s => (prepare s).seq ((pin a).trailing (wires s.length))

theorem prepare_action (s : Tape) (y : Bits) : (prepare s).acts [] y ↔
    ∃ x, List.Forall₂ permits s x ∧ y = code x := by
  induction s generalizing y with
  | nil => simp [prepare,acts,code,eq_comm]
  | cons a s ih =>
    rw [prepare,do_seq]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨x,hx,rfl⟩ := (ih v).mp hv
      have he : (code x).length = wires s.length := by rw [length_code,hx.length_eq]
      obtain ⟨u,hu,rfl⟩ := (trailing_act (pin a) [] y (code x) he).mp h
      obtain ⟨b,hb,rfl⟩ := (pin_action ..).mp hu
      exact ⟨b :: x,.cons hb hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      cases hx with
      | @cons a b s x hb hx =>
        have he : (code x).length = wires s.length := by rw [length_code,hx.length_eq]
        exact ⟨_,(ih _).mpr ⟨_,hx,rfl⟩,(trailing_act _ [] _ (code x) he).mpr
          ⟨_,(pin_action ..).mpr ⟨_,hb,rfl⟩,rfl⟩⟩

end Plan
end Ports

namespace Ports
open Plan
inductive Gates : ℕ → Type
  | output {n} (i : Fin n) : Gates n
  | nand {n} (i j : Fin n) (tail : Gates (n+1)) : Gates n

namespace Gates

def gates {n : ℕ} : Gates n → ℕ
  | output _ => 0
  | nand _ _ g => g.gates + 1

def eval {n : ℕ} : Gates n → Bits → Bool
  | output i, x => (x[i.val]?).getD false
  | nand i j g, x =>
    g.eval (negAnd ((x[i.val]?).getD false) ((x[j.val]?).getD false) :: x)

def build {n : ℕ} : Gates n → Plan (wires n) 0
  | @output n i => (pull i).seq <| (requireBit.trailing (wires n)).seq (drain n)
  | @nand n i j g => (pull j).seq <| (pull i.succ).seq <|
    (nandPlan.trailing (wires n)).seq g.build

theorem builds {n : ℕ} (g : Gates n) (x : Bits) (hx : x.length = n) (z : Bits) :
    g.build.acts (code x) z ↔ g.eval x = true ∧ z = [] := by
  induction g generalizing x with
  | @output n i =>
    have hn := (length_code x).trans (congrArg wires hx)
    rw [build,eval,List.getElem?_eq_getElem (show i.val < x.length by omega)]
    simp only [do_seq,pull_act x hx,exists_eq_left,code,Option.getD_some]
    have h (b : Bool) (y : Bits) :
        (requireBit.trailing (wires n)).acts (b::(!b)::code x) y ↔ b = true ∧ y = code x := by
      refine (trailing_act requireBit [b,!b] _ (code x) hn).trans ?_
      simp [do_requireBit]
    simp only [h,and_assoc, exists_and_left,exists_eq_left,drain_act x hx]
  | @nand n i j g ih =>
    have hn := (length_code x).trans (congrArg wires hx)
    rw [build,eval,List.getElem?_eq_getElem (show i.val < x.length by omega),
      List.getElem?_eq_getElem (show j.val < x.length by omega)]
    have hp (b : Bool) (y : Bits) := pull_act (b::x)
      (show (b::x).length = n+1 by simp [hx]) i.succ y
    simp only [do_seq,pull_act x hx,hp,exists_eq_left,Fin.val_succ,List.getElem_cons_succ,
      Option.getD_some]
    have hc (b c : Bool) (y : Bits) :
        (nandPlan.trailing (wires n)).acts (code (b::c::x)) y ↔
        y = code (negAnd b c::x) := by
      refine (trailing_act nandPlan [b,!b,c,!c] _ (code x) hn).trans ?_
      simp only [nand_exact,exists_eq_left,code,List.cons_append,List.nil_append]
    simp only [hc,exists_eq_left]
    exact ih _ (by simp [hx])

def close (s : Tape) (g : Gates s.length) : Plan 0 0 := (prepare s).seq g.build

def Sat (s : Tape) (g : Gates s.length) : Prop := ∃ x, List.Forall₂ permits s x ∧ g.eval x = true

theorem close_iff (s : Tape) (g : Gates s.length) :
    (close s g).acts [] [] ↔ Sat s g := by
  rw [close,do_seq]
  constructor
  · rintro ⟨y,hp,hg⟩
    obtain ⟨x,hx,rfl⟩ := (prepare_action ..).mp hp
    exact ⟨_,hx,((g.builds _ hx.length_eq.symm _).mp hg).1⟩
  · rintro ⟨x,hx,hg⟩
    exact ⟨_,(prepare_action ..).mpr ⟨_,hx,rfl⟩,(g.builds _ hx.length_eq.symm _).mpr ⟨hg,rfl⟩⟩

end Gates
end Ports

namespace Ports
namespace Plan

theorem costs :
    dup.areaCost = 34 ∧ cross.areaCost = 1884 ∧ nandPlan.areaCost = 117 ∧
    requireBit.areaCost = 14 ∧ ∀ a, (pin a).areaCost ≤ 100 := by decide +kernel

theorem pull_cost {n : ℕ} (i : Fin n) (b : ℕ) (hn : n ≤ b) :
    (pull i).areaCost ≤ n * (1900 + 2*b) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hnw := wires_eq n
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [pull_head,trailing_cost,costs.1,Nat.succ_mul _ (1900 + 2*b)]
      omega
    · rw [pull_next,areaCost,trailing_cost,costs.2.1,areaCost,areaCost,Nat.succ_mul _ (1900 + 2*b)]
      have := ih j (by omega)
      omega

theorem drain_cost (n b : ℕ) (hn : n ≤ b) :
    (drain n).areaCost ≤ n * (1900 + 2*b) := by
  induction n with
  | zero => simp [drain,areaCost]
  | succ n ih =>
    have hnw := wires_eq n
    rw [drain,areaCost,trailing_cost,areaCost,Nat.succ_mul _ (1900 + 2*b)]
    have := ih (by omega)
    omega

theorem prepare_cost (s : Tape) (b : ℕ) (hn : s.length ≤ b) :
    (prepare s).areaCost ≤ s.length * (1900 + 2*b) := by
  induction s with
  | nil => simp [prepare,areaCost]
  | cons a s ih =>
    have hnw := wires_eq s.length
    rw [prepare,areaCost,trailing_cost,List.length_cons,Nat.succ_mul _ (1900 + 2*b)]
    rw [List.length_cons] at hn
    have := ih (by omega)
    have := costs.2.2.2.2 a
    omega
end Plan

namespace Gates
open Plan

def blockPrice (b : ℕ) := (2*b+1) * (1900 + 2*b)
def polynomial (b : ℕ) := b * (1900 + 2*b) + b * blockPrice b

theorem build_cost {n : ℕ} (g : Gates n) (b : ℕ) (h : n + g.gates + 1 ≤ b) :
    g.build.areaCost ≤ (g.gates + 1) * blockPrice b := by
  have e : blockPrice b = 2 * (b * (1900 + 2*b)) + (1900 + 2*b) := by unfold blockPrice; ring
  induction g with
  | @output n i =>
    have hnw := wires_eq n
    rw [gates] at h
    rw [build,areaCost,areaCost,trailing_cost,costs.2.2.2.1,gates,Nat.zero_add,one_mul,e]
    have p := pull_cost i b (by omega)
    have q := drain_cost n b (by omega)
    have u := Nat.mul_le_mul_right (1900 + 2*b) (show n ≤ b by omega)
    omega
  | @nand n i j g ih =>
    have hnw := wires_eq n
    rw [gates] at h
    have hg := ih (by omega)
    rw [build,areaCost,areaCost,areaCost,trailing_cost,costs.2.2.1,gates,Nat.succ_mul _ (blockPrice b)]
    have p := (pull_cost j b (by omega)).trans
      (Nat.mul_le_mul_right _ (show n ≤ b by omega))
    have q := (pull_cost i.succ b (by omega)).trans
      (Nat.mul_le_mul_right _ (show n+1 ≤ b by omega))
    omega

def size (s : Tape) (g : Gates s.length) := s.length + g.gates + 1

theorem close_cost (s : Tape) (g : Gates s.length) :
    (close s g).areaCost ≤ polynomial (size s g) := by
  rw [close,areaCost,polynomial]
  exact Nat.add_le_add
    ((prepare_cost _ _ (by unfold size; omega)).trans
      (Nat.mul_le_mul_right _ (by unfold size; omega)))
    ((build_cost _ _ le_rfl).trans (Nat.mul_le_mul_right _ (by unfold size; omega)))
end Gates
end Ports

namespace Ports

structure Problem where
  mask : Tape
  scheme : Gates mask.length

def Problem.size (a : Problem) := Gates.size a.mask a.scheme
def Problem.sat (a : Problem) := Gates.Sat a.mask a.scheme
def Problem.plan (a : Problem) := Gates.close a.mask a.scheme

structure Instance (k : ℕ) where
  points : List (Fin (3+k) → ℤ)
  limit : ℕ

variable {k : ℕ}
namespace Instance

def domain (I : Instance k) := {z | z ∈ I.points}
def realYes (I : Instance k) :=
  ∃ L : List (Halfspace (3+k)), IsRelaxation I.domain L ∧ L.length ≤ I.limit
def ratYes (I : Instance k) :=
  ∃ L : List (RatHalfspace (3+k)), IsRatRelaxation I.domain L ∧ L.length ≤ I.limit

def proper (I : Instance k) : Prop :=
  I.points.Nodup ∧ I.domain.Finite ∧ vectorSpan ℝ (intVecToReal '' I.domain) = ⊤ ∧
  (∀ z : Fin (3+k) → ℤ, intVecToReal z ∈ convexHull ℝ (intVecToReal '' I.domain) ↔ z ∈ I.domain) ∧
  (∃ z ∈ I.domain, intVecToReal z ∈ interior (convexHull ℝ (intVecToReal '' I.domain))) ∧
  (∃ L : List (RatHalfspace (3+k)), IsRatRelaxation I.domain L) ∧
  (∀ L : List (Halfspace (3+k)), IsRelaxation I.domain L →
    ∃ P : List (RatHalfspace (3+k)), IsRatRelaxation I.domain P ∧ P.length ≤ L.length)
end Instance

def produce {W H : ℕ} (a : Fin W → Fin H → Label) (k : ℕ) : Instance k :=
  ⟨explicitList a k, budget a k (total (pad a))⟩

def reduce (k : ℕ) (a : Problem) : Instance k := produce a.plan.array k

theorem produce_proper {W H : ℕ} (a : Fin W → Fin H → Label) (k : ℕ) :
    (produce a k).proper := by
  let G := compileGrid a
  have he : (produce a k).domain = lifted G k := Set.ext (search_spec G k).2.2
  have hi : ∃ z ∈ (produce a k).domain, intVecToReal z ∈
      interior (convexHull ℝ (intVecToReal '' (produce a k).domain)) := explicit_interior a k
  rw [he] at hi
  obtain ⟨hf,hs,hc,hr⟩ := output_valid a k
  rw [Instance.proper,he]
  refine ⟨(search_spec G k).1,hf,hs,hc,hi,hr,?_⟩
  intro L hL
  obtain ⟨hm,hb⟩ := compiled_valid a
  obtain ⟨C,hc',hle⟩ := (assembled_tiles_rc_exact_all_dims G hm
      (φmin := -58200) (φmax := roof (W+2) (H+2)) (N := topZ (W+2) (H+2))
      (fun w hw => (phi_bound _ w hw).1) (fun w hw => (phi_bound _ w hw).2)
      (by unfold topZ;omega) k).1 L hL
  have h := (framed_threshold G hm
      (φmin := -58200) (φmax := roof (W+2) (H+2)) (N := topZ (W+2) (H+2))
      (fun w hw => (phi_bound _ w hw).1) (fun w hw => (phi_bound _ w hw).2)
      (by unfold topZ;omega) hb k C.card).1.mp ⟨C,hc',le_rfl⟩
  obtain ⟨P,hP,hpl⟩ := h
  exact ⟨P,hP,hpl.trans hle⟩

theorem reduction (a : Problem) (k : ℕ) :
    (reduce k a).proper ∧ (a.sat ↔ (reduce k a).ratYes) ∧ (a.sat ↔ (reduce k a).realYes) := by
  refine ⟨produce_proper a.plan.array k,?_⟩
  have he : a.sat ↔ a.plan.acts [] [] := (Gates.close_iff ..).symm
  obtain ⟨h₁,h₂⟩ := a.plan.to_lattice k
  exact ⟨he.trans h₁,he.trans h₂⟩

end Ports

namespace Ports
variable {W H k : ℕ}

def extent (n : ℕ) := 2 * Gates.polynomial n + 2
def radiusCap (r : ℕ) := 12*r + 3078720 * (r^2+r^2) + 212405
def bound (k n : ℕ) := 2 * (radiusCap (extent n) + k)
def pointCap (k n : ℕ) := (2 * bound k n + 1)^(3+k)
def limitCap (k n : ℕ) := 5 + 2*k + 30*extent n*extent n

theorem total_bound (G : TileGrid W H) : total G ≤ 30*W*H := by
  have h (t : TileKind) : toll t ≤ 30 := by cases t <;> decide
  refine (Finset.sum_le_card_nsmul Finset.univ (fun z => toll (tag G z).1)
    30 (fun _ _ => h _)).trans ?_
  simp only [Finset.card_univ,Cell,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

theorem extent_bound (a : Problem) :
    a.plan.width + 2 ≤ extent a.size ∧
    (a.plan.draw a.plan.width).length + 2 ≤ extent a.size := by
  have h : a.plan.areaCost ≤ Gates.polynomial a.size := Gates.close_cost _ _
  have hh := a.plan.height a.plan.width
  have hw := a.plan.sizes.2.2
  unfold extent
  omega

theorem bounded_radius {r : ℕ} (hw : W ≤ r) (hh : H ≤ r) : radius W H ≤ radiusCap r := by
  have he : (W:ℤ)^2 + (H:ℤ)^2 ≤ (r:ℤ)^2 + (r:ℤ)^2 := by gcongr
  apply max_le
  · unfold radiusCap
    omega
  · rw [Int.toNat_le]
    unfold topZ roof radiusCap
    push_cast
    omega

def small (I : Instance k) (n : ℕ) :=
  I.limit ≤ limitCap k n ∧ I.points.length ≤ pointCap k n ∧
    ∀ x ∈ I.points, ∀ i, |x i| ≤ (bound k n : ℤ)

theorem produce_small (a : Fin W → Fin H → Label) (k n : ℕ)
    (h₁ : W+2 ≤ extent n) (h₂ : H+2 ≤ extent n) :
    small (produce a k) n := by
  have he := bounded_radius h₁ h₂
  refine ⟨?_,?_,?_⟩
  · simp only [produce,budget,limitCap]
    split
    · apply Nat.add_le_add_left
      exact (total_bound _).trans (by gcongr)
    · exact Nat.zero_le _
  · apply (search_spec (compileGrid a) k).2.1.trans
    apply Nat.pow_le_pow_left
    unfold bound
    omega
  · intro x hx i
    have h := lift_box _ k x ((search_spec (compileGrid a) k).2.2 x |>.mp hx) i
    unfold bound
    omega

theorem explicit_size (a : Problem) (k : ℕ) : small (reduce k a) a.size :=
  produce_small _ _ _ (extent_bound a).1 (extent_bound a).2

end Ports

end AuditQ20
end


namespace AuditQ20.Machine
set_option autoImplicit false
set_option maxHeartbeats 1200000

section

/-- Polynomial bounds with natural coefficients. -/
inductive Cap
  | c (n : ℕ)
  | X
  | add (p q : Cap)
  | mul (p q : Cap)

instance : Add Cap := ⟨Cap.add⟩
instance : Mul Cap := ⟨Cap.mul⟩

def Cap.atN : Cap → ℕ → ℕ
  | .c n, _ => n
  | .X, x => x
  | .add p q, x => p.atN x + q.atN x
  | .mul p q, x => p.atN x * q.atN x

theorem Cap.mono (p : Cap) {n m : ℕ} (h : n ≤ m) : p.atN n ≤ p.atN m := by
  induction p with
  | c => exact le_rfl
  | X => exact h
  | add _ _ i j => exact Nat.add_le_add i j
  | mul _ _ i j => exact Nat.mul_le_mul i j

theorem iterate_cap (p : Cap) (k : ℕ) : ∃ q : Cap, ∀ n, q.atN n = p.atN n ^ k := by
  induction k with
  | zero => exact ⟨.c 1,fun _ => by simp [Cap.atN]⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨.mul q p,fun n => by rw [Cap.atN,hq,pow_succ]⟩

/-- A binary data tree with unary signed integer leaves. -/
inductive W
  | num : ℤ → W
  | pair : W → W → W

namespace W
def sz : W → ℕ
  | .num a => a.natAbs + 1
  | .pair x y => x.sz + y.sz + 1

def int : W → ℤ
  | .num a => a
  | .pair _ _ => 0

def L : W → W
  | .pair l _ => l
  | .num _ => .num 0

def R : W → W
  | .pair _ r => r
  | .num _ => .num 0

def atom : W → Bool
  | .num _ => true
  | .pair _ _ => false

def flag (b : Bool) : W := .num (if b then 1 else 0)
def nat (n : ℕ) : W := .num (n : ℤ)
def list : List W → W
  | [] => .num 0
  | x :: xs => .pair x (list xs)

def append : W → W → W
  | .num _, y => y
  | .pair a b, y => .pair a (append b y)

def length : W → ℕ
  | .num _ => 0
  | .pair _ r => length r + 1

def look : W → ℕ → W
  | .pair l _, 0 => l
  | .pair _ r, n+1 => look r n
  | .num _, _ => .num 0

theorem int_le (x : W) : x.int.natAbs ≤ x.sz := by cases x <;> simp [sz,int]
theorem pos (x : W) : 0 < x.sz := by cases x <;> simp [sz]
theorem ll (x : W) : x.L.sz ≤ x.sz := by cases x <;> simp [L,sz]; omega
theorem rr (x : W) : x.R.sz ≤ x.sz := by cases x <;> simp [R,sz]; omega
theorem len (x : W) : x.length ≤ x.sz := by
  induction x with
  | num => simp [length]
  | pair l r _ h => rw [length,sz]; omega
theorem app (x y : W) : (append x y).sz ≤ x.sz + y.sz := by
  induction x with
  | num => simp [append]
  | pair l r _ h => rw [append,sz,sz]; omega
theorem lookup (x : W) (n : ℕ) : (look x n).sz ≤ x.sz := by
  induction x generalizing n with
  | num => cases n <;> simp [look,sz]
  | pair l r _ h =>
    cases n with
    | zero => rw [look,sz]; omega
    | succ n => rw [look,sz]; have := h n; omega

theorem list_append (x y : List W) : (list x).append (list y) = list (x ++ y) := by
  induction x <;> simp [list,append, *]
theorem list_len (x : List W) : (list x).length = x.length := by
  induction x <;> simp [list,length, *]
theorem list_look (x : List W) (i : ℕ) :
    (list x).look i = (x[i]?).getD (num 0) := by
  induction x generalizing i <;> cases i <;> simp [list,look, *]
end W
end

section

/-- Closed instruction set. No operation takes a function argument. -/
inductive Op
  | const (x : W)
  | copy | fst | snd | atom | len
  | plus | minus | times | quot | rem | lt | eq | cat | item

def Op.run : Op → W → W
  | .const v, _ => v
  | .copy, u => u
  | .fst, u => u.L
  | .snd, u => u.R
  | .atom, u => .flag u.atom
  | .len, u => .nat u.length
  | .plus, u => .num (u.L.int + u.R.int)
  | .minus, u => .num (u.L.int - u.R.int)
  | .times, u => .num (u.L.int * u.R.int)
  | .quot, u => .num (u.L.int / u.R.int)
  | .rem, u => .num (u.L.int % u.R.int)
  | .lt, u => .flag (decide (u.L.int < u.R.int))
  | .eq, u => .flag (decide (u.L.int = u.R.int))
  | .cat, u => u.L.append u.R
  | .item, u => u.L.look u.R.int.toNat

inductive C
  | prim (o : Op)
  | seq (a b : C)
  | both (a b : C)
  | branch (test yes no : C)
  | fold (prep post : C)

/-- The charge counts calls and the full unary sizes of the read and
    written words. A single arithmetic operation can be carried out in
    polynomial time in this charge. Lists are ordinary trees. -/
def fee (x y : W) := x.sz + y.sz + 1

inductive Exec : C → W → W → ℕ → Prop
  | prim (o : Op) (x : W) : Exec (.prim o) x (o.run x) (fee x (o.run x))
  | seq {a b : C} {x y z : W} {s t : ℕ} :
      Exec a x y s → Exec b y z t → Exec (.seq a b) x z (s+t+fee x z)
  | both {a b : C} {x y z : W} {s t : ℕ} :
      Exec a x y s → Exec b x z t → Exec (.both a b) x (.pair y z) (s+t+fee x (.pair y z))
  | branch {a b c : C} {e : Bool} {x y : W} {s t : ℕ} :
      Exec a x (.flag e) s → Exec (if e then b else c) x y t →
      Exec (.branch a b c) x y (s+t+fee x y)
  | leaf {p q : C} {x y : W} {s t : ℕ} :
      Exec p x (.list []) s → Exec q (.pair x (.list [])) y t →
      Exec (.fold p q) x y (s+t+fee x y)
  | one {p q : C} {x y l u : W} {s t a : ℕ} :
      Exec p x (.list [l]) s → Exec (.fold p q) l u a →
      Exec q (.pair x (.list [u])) y t → Exec (.fold p q) x y (s+t+fee x y+a)
  | two {p q : C} {x y l r u v : W} {s t a b : ℕ} :
      Exec p x (.list [l,r]) s → Exec (.fold p q) l u a → Exec (.fold p q) r v b →
      Exec q (.pair x (.list [u,v])) y t → Exec (.fold p q) x y (s+t+fee x y+a+b)

theorem Exec.cost {p : C} {x y : W} {t : ℕ} (h : Exec p x y t) : fee x y ≤ t := by
  cases h <;> omega

theorem Exec.input {p : C} {x y : W} {t : ℕ} (h : Exec p x y t) : x.sz ≤ t := by
  have := h.cost
  unfold fee at this
  omega

theorem Exec.output {p : C} {x y : W} {t : ℕ} (h : Exec p x y t) : y.sz ≤ t := by
  have := h.cost
  unfold fee at this
  omega

variable {I J : Type}
def Poly (n b : I → ℕ) : Prop := ∃ p : Cap, ∀ i, b i ≤ p.atN (n i)
def Fast (n : I → ℕ) (x y : I → W) : Prop :=
  ∃ c : C, ∃ p : Cap, ∀ i, ∃ t, Exec c (x i) (y i) t ∧ t ≤ p.atN (n i)
end

section

theorem Cap.compose (p q : Cap) : ∃ r, ∀ i, Cap.atN r i = p.atN (q.atN i) := by
  induction p with
  | c k => exact ⟨.c k,fun _ => rfl⟩
  | X => exact ⟨q,fun _ => rfl⟩
  | add p u i j =>
    obtain ⟨x,h⟩ := i
    obtain ⟨y,g⟩ := j
    exact ⟨.add x y, fun k => by rw [Cap.atN,h,g,Cap.atN]⟩
  | mul p u i j =>
    obtain ⟨x,h⟩ := i
    obtain ⟨y,g⟩ := j
    exact ⟨.mul x y, fun k => by rw [Cap.atN,h,g,Cap.atN]⟩

variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}
theorem Poly.base (n : I → ℕ) : Poly n n := ⟨.X,fun _ => le_rfl⟩
theorem Poly.con (n : I → ℕ) (k : ℕ) : Poly n (fun _ => k) := ⟨.c k,fun _ => le_rfl⟩
theorem Poly.le (h : Poly n a) (hb : ∀ i, b i ≤ a i) : Poly n b := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun i => (hb i).trans (hp i)⟩
theorem Poly.add (h : Poly n a) (g : Poly n b) : Poly n (fun i => a i + b i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨.add p q,fun i => Nat.add_le_add (hp i) (hq i)⟩
theorem Poly.mul (h : Poly n a) (g : Poly n b) : Poly n (fun i => a i * b i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨.mul p q,fun i => Nat.mul_le_mul (hp i) (hq i)⟩
theorem Poly.pow (h : Poly n a) (k : ℕ) : Poly n (fun i => a i ^ k) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := iterate_cap p k
  exact ⟨q,fun i => by rw [hq]; exact Nat.pow_le_pow_left (hp i) _⟩
theorem Poly.subst (h : Poly n a) (f : J → I) :
    Poly (fun j => n (f j)) (fun j => a (f j)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun j => hp _⟩

theorem Fast.cap_in (h : Fast n x y) : Poly n (fun i => (x i).sz) := by
  obtain ⟨_,p,hp⟩ := h
  refine ⟨p,fun i => ?_⟩
  obtain ⟨t,e,he⟩ := hp i
  exact e.input.trans he

theorem Fast.cap (h : Fast n x y) : Poly n (fun i => (y i).sz) := by
  obtain ⟨_,p,hp⟩ := h
  refine ⟨p,fun i => ?_⟩
  obtain ⟨t,e,he⟩ := hp i
  exact e.output.trans he

theorem Fast.subst (h : Fast n x y) (f : J → I) :
    Fast (fun j => n (f j)) (fun j => x (f j)) (fun j => y (f j)) := by
  obtain ⟨e,p,hp⟩ := h
  exact ⟨e,p,fun j => hp _⟩

theorem Fast.eq (h : Fast n x y) (he : ∀ i, y i = z i) : Fast n x z := by
  rwa [← funext he]

theorem Fast.rebase (h : Fast a x y) (h' : Poly n a) : Fast n x y := by
  obtain ⟨e,p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  obtain ⟨r,hr⟩ := p.compose q
  refine ⟨e,r,fun i => ?_⟩
  obtain ⟨t,he,ht⟩ := hp i
  exact ⟨t,he,by rw [hr]; exact ht.trans (p.mono (hq i))⟩

theorem Fast.thenDo (h : Fast n x y) (g : Fast n y z) : Fast n x z := by
  obtain ⟨c,p,hp⟩ := h
  obtain ⟨d,q,hq⟩ := g
  refine ⟨.seq c d,.add (.mul (.c 2) (.add p q)) (.c 1),fun i => ?_⟩
  obtain ⟨s,f,hs⟩ := hp i
  obtain ⟨t,u,ht⟩ := hq i
  refine ⟨_,.seq f u,?_⟩
  have := f.input
  have := u.output
  simp only [Cap.atN,fee]
  omega

theorem Fast.pair (h : Fast n x y) (g : Fast n x z) :
    Fast n x (fun i => W.pair (y i) (z i)) := by
  obtain ⟨c,p,hp⟩ := h
  obtain ⟨d,q,hq⟩ := g
  refine ⟨.both c d,.add (.mul (.c 3) (.add p q)) (.c 2),fun i => ?_⟩
  obtain ⟨s,f,hs⟩ := hp i
  obtain ⟨t,u,ht⟩ := hq i
  refine ⟨_,.both f u,?_⟩
  have := f.input
  have := f.output
  have := u.output
  simp only [Cap.atN,fee,W.sz]
  omega
end

section

def Op.scale : Op → ℕ
  | .const v => v.sz
  | _ => 0

theorem W.flag_size (b : Bool) : (W.flag b).sz ≤ 2 := by cases b <;> decide
theorem W.nat_size (n : ℕ) : (W.nat n).sz = n+1 := by simp [W.sz,W.nat]

theorem Op.bound (o : Op) (v : W) :
    (o.run v).sz ≤ o.scale + (v.sz+2)*(v.sz+2) := by
  have h₁ := v.ll
  have h₂ := v.rr
  have h₃ := v.L.int_le
  have h₄ := v.R.int_le
  have h₅ : v.sz * v.sz + 4*v.sz + 4 = (v.sz+2)*(v.sz+2) := by ring
  have hb (b) := W.flag_size b
  rw [← h₅]
  cases o with
  | const u => exact Nat.le_add_right _ _
  | copy => rw [run]; omega
  | fst => rw [run]; omega
  | snd => rw [run]; omega
  | atom | lt | eq => exact (hb _).trans (by omega)
  | len => rw [run,W.nat_size]; have := v.len; omega
  | plus => rw [run,W.sz]; have := Int.natAbs_add_le v.L.int v.R.int; omega
  | minus => rw [run,W.sz]; have := Int.natAbs_sub_le v.L.int v.R.int; omega
  | times =>
    rw [run,W.sz,Int.natAbs_mul]
    have := Nat.mul_le_mul (h₃.trans h₁) (h₄.trans h₂)
    omega
  | quot => rw [run,W.sz]; have := Int.natAbs_ediv_le_natAbs v.L.int v.R.int; omega
  | rem =>
    rw [run,W.sz]
    by_cases h : v.R.int = 0
    · rw [h,Int.emod_zero]; omega
    · have := Int.emod_lt v.L.int h
      have := Int.emod_nonneg v.L.int h
      omega
  | cat => exact (W.app _ _).trans (by omega)
  | item => exact (W.lookup _ _).trans (by omega)

variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

theorem Fast.prim (h : Poly n (fun i => (x i).sz)) (o : Op) :
    Fast n x (fun i => o.run (x i)) := by
  have ht := (Poly.con n o.scale).add (((h.add (Poly.con _ 2))).mul (h.add (Poly.con _ 2)))
  obtain ⟨p,hp⟩ := (h.add ht).add (Poly.con _ 1)
  refine ⟨.prim o,p,fun i => ⟨_,.prim _ _,?_⟩⟩
  exact le_trans (Nat.add_le_add (Nat.add_le_add le_rfl (o.bound (x i))) le_rfl) (hp i)

theorem Fast.use (h : Fast n x y) (o : Op) :
    Fast n x (fun i => o.run (y i)) := h.thenDo (Fast.prim h.cap o)

theorem Fast.input (h : Poly n (fun i => (x i).sz)) : Fast n x x :=
  Fast.prim h .copy

theorem Fast.konst (h : Fast n x y) (c : W) : Fast n x (fun _ => c) :=
  Fast.prim h.cap_in (.const c)

theorem Fast.L (h : Fast n x y) : Fast n x (fun i => (y i).L) := h.use .fst
theorem Fast.R (h : Fast n x y) : Fast n x (fun i => (y i).R) := h.use .snd

theorem Fast.branch {p : I → Bool} (h : Fast n x (fun i => .flag (p i)))
    (hy : Fast (fun j : {i // p i = true} => n j.val) (fun j => x j.val) (fun j => y j.val))
    (hn : Fast (fun j : {i // p i = false} => n j.val) (fun j => x j.val) (fun j => y j.val)) :
    Fast n x y := by
  obtain ⟨c,q,hq⟩ := h
  obtain ⟨u,r,hr⟩ := hy
  obtain ⟨v,s,hs⟩ := hn
  refine ⟨.branch c u v,.add (.mul (.c 2) (.add q (.add r s))) (.c 1),fun i => ?_⟩
  obtain ⟨a,ha,ea⟩ := hq i
  dsimp only at ha
  have := ha.input
  cases e : p i with
  | false =>
    obtain ⟨b,hb,eb⟩ := hs ⟨i,e⟩
    dsimp only at hb eb
    rw [e] at ha
    refine ⟨_,.branch (b:=u) (c:=v) ha hb,?_⟩
    have := hb.output
    simp only [Cap.atN,fee]
    omega
  | true =>
    obtain ⟨b,hb,eb⟩ := hr ⟨i,e⟩
    dsimp only at hb eb
    rw [e] at ha
    refine ⟨_,.branch (b:=u) (c:=v) ha hb,?_⟩
    have := hb.output
    simp only [Cap.atN,fee]
    omega
end

section
variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

/-- One pair of programs works for all invocations. The natural rank
    charges every occurrence of every child, including duplicate calls. -/
theorem Fast.tree (children : I → List I) (rank : I → ℕ)
    (hk : Poly n rank)
    (hdec : ∀ i, (children i).length ≤ 2 ∧ (∀ j ∈ children i, n j ≤ n i) ∧
      ((children i).map rank).sum + 1 ≤ rank i)
    (pre : Fast n x (fun i => W.list ((children i).map x)))
    (post : Fast n (fun i => W.pair (x i) (W.list ((children i).map y))) y) :
    Fast n x y := by
  obtain ⟨p,hp⟩ := hk
  obtain ⟨prep,r,hr⟩ := pre
  obtain ⟨out,s,hs⟩ := post
  let unit : Cap := .add (.mul (.c 2) (.add r s)) (.c 1)
  refine ⟨.fold prep out,.mul p unit,fun i => ?_⟩
  suffices h : ∀ b, ∀ j, n j ≤ n i → rank j ≤ b →
      ∃ t, Exec (.fold prep out) (x j) (y j) t ∧ t ≤ rank j * unit.atN (n i) by
    obtain ⟨t,he,ht⟩ := h _ i le_rfl le_rfl
    exact ⟨t,he,ht.trans (Nat.mul_le_mul_right _ (hp i))⟩
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro j hj hb
    obtain ⟨u,h₁,hu⟩ := hr j
    obtain ⟨v,h₂,hv⟩ := hs j
    have hf : u + v + fee (x j) (y j) ≤ unit.atN (n i) := by
      have := h₁.input
      have := h₂.output
      have := hu.trans (r.mono hj)
      have := hv.trans (s.mono hj)
      simp only [fee,unit,Cap.atN]
      omega
    obtain ⟨hl,hn,hd⟩ := hdec j
    have hmul := Nat.mul_le_mul_right (unit.atN (n i)) hd
    dsimp only at h₁ h₂
    rcases e : children j with _|⟨a,_|⟨c,_|⟨d,t⟩⟩⟩ <;>
      simp only [e,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,
        List.length_nil,List.length_cons,Nat.add_zero] at h₁ h₂ hl hn hd hmul
    · exact ⟨_,.leaf h₁ h₂,hf.trans (by simpa using hmul)⟩
    · obtain ⟨t,ht,et⟩ := ih (rank a) (by omega) a (le_trans (hn _ (by simp)) hj) le_rfl
      rw [Nat.add_mul,one_mul] at hmul
      exact ⟨_,.one h₁ ht h₂,by omega⟩
    · obtain ⟨t,ht,et⟩ := ih (rank a) (by omega) a (le_trans (hn _ (by simp)) hj) le_rfl
      obtain ⟨f,hh,ef⟩ := ih (rank c) (by omega) c (le_trans (hn _ (by simp)) hj) le_rfl
      rw [Nat.add_mul,Nat.add_mul,one_mul] at hmul
      exact ⟨_,.two h₁ ht hh h₂,by omega⟩
    · omega
end

section
variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

theorem Fast.congIn (h : Fast n x y) {x' : I → W} (he : ∀ i, x i = x' i) :
    Fast n x' y := by rwa [← funext he]

theorem Fast.useAt {m : J → ℕ} {a b : J → W} (h : Fast n x y)
    (g : Fast m a b) (f : I → J) (ha : ∀ i, y i = a (f i)) (hb : Poly n (fun i => m (f i))) :
    Fast n x (fun i => b (f i)) :=
  (h.eq ha).thenDo ((g.subst f).rebase hb)

theorem Fast.cond {p : I → Bool} (h : Fast n x (fun i => .flag (p i)))
    (u : Fast n x y) (v : Fast n x z) :
    Fast n x (fun i => if p i then y i else z i) := by
  refine h.branch ?_ ?_
  · exact (u.subst Subtype.val).eq (fun j => by rw [ite_eq_left j.property])
  · exact (v.subst Subtype.val).eq (fun j => by rw [ite_eq_right (by simp [j.property])])

theorem Fast.not {p : I → Bool} (h : Fast n x (fun i => .flag (p i))) :
    Fast n x (fun i => .flag (!p i)) :=
  (h.cond (h.konst (.flag false)) (h.konst (.flag true))).eq fun i => by cases p i <;> rfl

theorem Fast.and {p q : I → Bool} (h : Fast n x (fun i => .flag (p i)))
    (g : Fast n x (fun i => .flag (q i))) :
    Fast n x (fun i => .flag (p i && q i)) :=
  (h.cond g (h.konst (.flag false))).eq fun i => by cases p i <;> rfl

theorem Fast.isLeaf (h : Fast n x y) : Fast n x (fun i => W.flag (y i).atom) := h.use .atom
theorem Fast.cat (h : Fast n x y) (g : Fast n x z) :
    Fast n x (fun i => W.append (y i) (z i)) := (h.pair g).use .cat
theorem Fast.len (h : Fast n x y) :
    Fast n x (fun i => W.nat (y i).length) := h.use .len
theorem Fast.item (h : Fast n x y) (g : Fast n x (fun i => .nat (a i))) :
    Fast n x (fun i => (y i).look (a i)) :=
  ((h.pair g).use .item).eq fun i => by simp [Op.run,W.L,W.R,W.nat,W.int]

theorem Fast.numCap (h : Fast n x (fun i => .nat (a i))) : Poly n a :=
  h.cap.le fun i => by rw [W.nat_size]; omega

theorem Fast.plus (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .nat (a i + b i)) :=
  ((h.pair g).use .plus).eq fun i => by simp [Op.run,W.L,W.R,W.nat,W.int]

theorem Fast.times (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .nat (a i * b i)) :=
  ((h.pair g).use .times).eq fun i => by simp [Op.run,W.L,W.R,W.nat,W.int]

theorem Fast.lt (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .flag (decide (a i < b i))) :=
  ((h.pair g).use .lt).eq fun i => by simp [Op.run,W.L,W.R,W.nat,W.int]

theorem Fast.same (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .flag (decide (a i = b i))) :=
  ((h.pair g).use .eq).eq fun i => by simp [Op.run,W.L,W.R,W.nat,W.int]

theorem Fast.minus (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .nat (a i - b i)) := by
  refine ((h.lt g).cond (h.konst (.nat 0)) ((h.pair g).use .minus)).eq fun i => ?_
  simp only [Op.run,W.L,W.R,W.nat,W.int,decide_eq_true_eq]
  split <;> congr 1 <;> omega

theorem Fast.inc (h : Fast n x (fun i => .nat (a i))) (k : ℕ) :
    Fast n x (fun i => .nat (a i + k)) := h.plus (h.konst (.nat k))

theorem Fast.dec (h : Fast n x (fun i => .nat (a i))) (k : ℕ) :
    Fast n x (fun i => .nat (a i - k)) := h.minus (h.konst (.nat k))

theorem Fast.singleton (h : Fast n x y) : Fast n x (fun i => W.list [y i]) :=
  h.pair (h.konst (.num 0))
theorem Fast.double (h : Fast n x y) (g : Fast n x z) : Fast n x (fun i => W.list [y i,z i]) :=
  h.pair g.singleton

theorem W.pair_sz (x y : W) : (W.pair x y).sz = x.sz + y.sz + 1 := rfl
theorem Poly.pair (h : Poly n (fun i => (x i).sz)) (g : Poly n (fun i => (y i).sz)) :
    Poly n (fun i => (W.pair (x i) (y i)).sz) := (h.add g).add (Poly.con _ 1)
end

section
variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

theorem Poly.val (h : Poly n (fun i => (x i).sz)) :
    Poly n (fun i => (x i).length) := h.le fun i => (x i).len

theorem Poly.nat (h : Poly n a) : Poly n (fun i => (W.nat (a i)).sz) :=
  (h.add (Poly.con _ 1)).le fun _ => (W.nat_size _).le

theorem Poly.childList {c : I → List I} (h : Poly n (fun i => (y i).sz))
    (hc : ∀ i, (c i).length ≤ 2 ∧ ∀ j ∈ c i, n j ≤ n i) :
    Poly n (fun i => (W.list ((c i).map y)).sz) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.add (.add p p) (.c 3),fun i => ?_⟩
  have ⟨hl,hh⟩ := hc i
  have hs (j) (hj : j ∈ c i) := (hp j).trans (p.mono (hh j hj))
  rcases e : c i with _|⟨j,_|⟨k,_|⟨l,ls⟩⟩⟩ <;>
    simp only [e,List.length_nil,List.length_cons,List.map_nil,List.map_cons,W.list,W.sz,
      List.mem_cons,List.not_mem_nil,or_false,Cap.atN] at hs hl ⊢
  · omega
  · have := hs j rfl
    omega
  · have := hs j (by simp)
    have := hs k (by simp)
    omega
  · omega

theorem Fast.fold (c : I → List I) (rank : I → ℕ) (hk : Poly n rank)
    (hdec : ∀ i, (c i).length ≤ 2 ∧ (∀ j ∈ c i, n j ≤ n i) ∧
      ((c i).map rank).sum + 1 ≤ rank i)
    (hin : Poly n (fun i => (x i).sz)) (hout : Poly n (fun i => (y i).sz))
    (pre : Fast n x x → Fast n x (fun i => W.list ((c i).map x)))
    (post : ∀ (z : I → W), Fast n z x → Fast n z (fun i => W.list ((c i).map y)) →
        Fast n z y) : Fast n x y := by
  refine Fast.tree c rank hk hdec (pre (Fast.input hin)) ?_
  have r := Fast.input (hin.pair (hout.childList (c:=c) (fun i =>
    ⟨(hdec i).1,(hdec i).2.1⟩)))
  exact post _ r.L r.R

theorem Fast.split {p : I → Bool} (h : Fast n x (fun i => .flag (p i)))
    (casesT : ∀ (J : Type) (f : J → I), (∀ j, p (f j) = true) →
       Fast (fun j => n (f j)) (fun j => x (f j)) (fun j => y (f j)))
    (casesF : ∀ (J : Type) (f : J → I), (∀ j, p (f j) = false) →
       Fast (fun j => n (f j)) (fun j => x (f j)) (fun j => y (f j))) :
    Fast n x y := h.branch (casesT _ _ (fun i => i.property)) (casesF _ _ (fun i => i.property))
end

section
variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

abbrev Stage {I : Type} (r : I → ℕ) := {z : I × ℕ // z.2 ≤ r z.1}
def prior (r : I → ℕ) (j : Stage r) : List (Stage r) :=
  if j.val.2 = 0 then [] else [⟨(j.val.1,j.val.2-1),Nat.le_trans (Nat.sub_le ..) j.property⟩]

theorem Fast.loop (r : I → ℕ) (f : I → ℕ → W)
    (hr : Fast n x (fun i => W.nat (r i)))
    (hs : Poly (fun j : Stage r => n j.val.1) (fun j => (f j.val.1 j.val.2).sz))
    (h0 : Fast n x (fun i => f i 0))
    (step : ∀ {J : Type} (pi : J → I) (z : J → W) (j : J → ℕ),
      (∀ t, j t < r (pi t)) →
      Fast (fun t => n (pi t)) z (fun t => x (pi t)) →
      Fast (fun t => n (pi t)) z (fun t => W.nat (j t)) →
      Fast (fun t => n (pi t)) z (fun t => f (pi t) (j t)) →
      Fast (fun t => n (pi t)) z (fun t => f (pi t) (j t+1))) :
    Fast n x (fun i => f i (r i)) := by
  let π := fun j : Stage r => j.val.1
  let t := fun j : Stage r => j.val.2
  let a := fun j => W.pair (x (π j)) (.nat (t j))
  let u := fun j => f (π j) (t j)
  have ht : Poly (fun j => n (π j)) t := (hr.numCap.subst π).le fun j => j.property
  suffices h : Fast (fun j => n (π j)) a u by
    exact ((Fast.input hr.cap_in).pair hr).thenDo (h.subst (fun i => ⟨(i,r i),le_rfl⟩))
  refine Fast.fold (prior r) (fun j => t j + 1) (ht.add (Poly.con _ 1)) ?_
    ((hr.cap_in.subst π).pair ht.nat) hs ?_ ?_
  · intro j
    simp only [prior,t,π]
    split <;> simp
    omega
  · intro g
    have g1 : Fast _ a (fun j => W.nat (t j)) := g.R
    have gc := g1.same (g1.konst (.nat 0))
    refine (gc.cond (g.konst (.list [])) (g.L.pair (g1.dec 1)).singleton).eq ?_
    intro j
    dsimp only [t,prior]
    split <;> simp_all only [decide_eq_true_eq] <;> rfl
  · intro z gx gy
    have gz : Fast _ z (fun j => W.nat (t j)) := gx.R
    have gc := gz.same (gz.konst (.nat 0))
    apply gc.split
    · intro J l h
      have hz := (gx.L.subst l).thenDo (h0.subst (fun j => π (l j)))
      exact hz.eq fun j => by
        have hj := of_decide_eq_true (h j)
        change f _ 0 = f _ (t (l j))
        rw [hj]
    · intro J l h
      have hn (j : J) : t (l j) ≠ 0 := of_decide_eq_false (h j)
      have hv (j : J) : t (l j)-1 < r (π (l j)) := by
        have hh : t (l j) ≤ r (π (l j)) := (l j).property
        have := hn j
        omega
      have hp : Fast (fun j => n (π (l j))) (fun j => z (l j))
          (fun j => f (π (l j)) (t (l j)-1)) := by
        refine (gy.L.subst l).eq fun j => ?_
        simp only [prior,ite_eq_right (show (l j).val.2 ≠ 0 from hn j)]
        rfl
      exact (step (fun j => π (l j)) _ _ hv (gx.L.subst l) ((gz.subst l).dec 1) hp).eq
        fun j => by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hn j))]
end

section
variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

theorem W.list_max (l : List W) (M : ℕ) (h : ∀ u ∈ l, u.sz ≤ M) :
    (list l).sz ≤ l.length * (M+1) + 1 := by
  induction l with
  | nil => simp [list,sz]
  | cons v l ih =>
    have := h v (by simp)
    have := ih (fun u hu => h u (by simp [hu]))
    rw [list,sz,List.length_cons,Nat.succ_mul]
    omega

abbrev BoundIdx (r : I → ℕ) := {z : I × ℕ // z.2 < r z.1}

theorem Fast.tab (g : I → ℕ → W) (h : Fast n x (fun i => .nat (a i)))
    (v : Fast (fun j : BoundIdx a => n j.val.1)
      (fun j => W.pair (x j.val.1) (W.nat j.val.2))
      (fun j => g j.val.1 j.val.2)) :
    Fast n x (fun i => W.list ((List.range (a i)).map (g i))) := by
  refine Fast.loop a (fun i t => W.list ((List.range t).map (g i))) h ?_
    (h.konst (.list [])) ?_
  · obtain ⟨p,hp⟩ := v.cap
    obtain ⟨q,hq⟩ := h.numCap
    refine ⟨.add (.mul q (.add p (.c 1))) (.c 1),?_⟩
    rintro ⟨⟨i,t⟩,ht⟩
    dsimp only [Cap.atN] at *
    refine (W.list_max _ (p.atN (n i)) ?_).trans ?_
    · intro u hu
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
      exact hp ⟨(i,k),(List.mem_range.mp hk).trans_le ht⟩
    · rw [List.length_map,List.length_range]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (ht.trans (hq i))) le_rfl
  · intro J f z j hj hx hz hs
    have hv := (hx.pair hz).thenDo (v.subst (fun t => ⟨(f t,j t),hj t⟩))
    exact (hs.cat hv.singleton).eq fun i => by
      rw [W.list_append,List.range_succ,List.map_append]
      rfl

theorem Fast.from_entries {v : I → List W} (h : Fast n x (fun i => .nat (v i).length))
    (entry : ∀ {J : Type} (pi : J → I) (z : J → W) (j : J → ℕ)
      (hj : ∀ t, j t < (v (pi t)).length),
      Fast (fun t => n (pi t)) z (fun t => x (pi t)) →
      Fast (fun t => n (pi t)) z (fun t => W.nat (j t)) →
      Fast (fun t => n (pi t)) z (fun t => (v (pi t))[j t]'(hj t))) :
    Fast n x (fun i => W.list (v i)) := by
  let r := fun i => (v i).length
  let π := fun j : BoundIdx r => j.val.1
  let j := fun t : BoundIdx r => t.val.2
  have cap : Poly (fun t => n (π t)) j := (h.numCap.subst π).le fun t => t.property.le
  have g := Fast.input ((h.cap_in.subst π).pair cap.nat)
  have u := entry π _ j (fun t => t.property) g.L g.R
  let f (i : I) (k : ℕ) := ((v i)[k]?).getD (W.num 0)
  refine (Fast.tab f h (u.eq (fun t => ?_))).eq fun i => ?_
  · dsimp only [f]
    rw [List.getElem?_eq_getElem t.property]
    rfl
  · congr 1
    apply List.ext_getElem
    · simp
    · intro i hi h
      simp [f, List.getElem?_eq_getElem h]

theorem Fast.replicate (h : Fast n x (fun i => .nat (a i))) (g : Fast n x y) :
    Fast n x (fun i => .list (List.replicate (a i) (y i))) := by
  apply Fast.from_entries (h.eq fun i => by rw [List.length_replicate])
  intro J f z j hj hx _
  exact (hx.thenDo (g.subst f)).eq (fun i => by rw [List.getElem_replicate])

theorem Fast.map {l : I → List W} (h : Fast n x (fun i => .list (l i))) (f : W → W)
    (hf : ∀ {J : Type} {k : J → ℕ} {z u : J → W}, Fast k z u → Fast k z (fun t => f (u t))) :
    Fast n x (fun i => .list ((l i).map f)) := by
  apply Fast.from_entries (h.len.eq fun i => by rw [List.length_map,W.list_len])
  intro J pi z j hj hx ht
  refine (hf ((hx.thenDo (h.subst pi)).item ht)).eq fun i => ?_
  have hl := hj i
  rw [List.length_map] at hl
  rw [W.list_look, List.getElem?_eq_getElem hl,List.getElem_map]
  rfl
end

section

theorem Exec.unique {c : C} {u v w : W} {t s : ℕ} (h : Exec c u v t)
    (g : Exec c u w s) : v = w ∧ t = s := by
  induction h generalizing w s with
  | prim => cases g; exact ⟨rfl,rfl⟩
  | seq _ _ i j =>
    cases g with
    | seq a b =>
      obtain ⟨rfl,rfl⟩ := i a
      obtain ⟨rfl,rfl⟩ := j b
      exact ⟨rfl,rfl⟩
  | both _ _ i j =>
    cases g with
    | both a b =>
      obtain ⟨rfl,rfl⟩ := i a
      obtain ⟨rfl,rfl⟩ := j b
      exact ⟨rfl,rfl⟩
  | @branch a b c e x y k l _ _ i j =>
    cases g with
    | @branch _ _ _ d _ _ _ _ h₁ h₂ =>
      obtain ⟨ed,rfl⟩ := i h₁
      obtain rfl : e = d := by cases e <;> cases d <;> simp [W.flag] at *
      obtain ⟨rfl,rfl⟩ := j h₂
      exact ⟨rfl,rfl⟩
  | leaf _ _ i j =>
    cases g with
    | leaf a b =>
      obtain ⟨_,rfl⟩ := i a
      obtain ⟨rfl,rfl⟩ := j b
      exact ⟨rfl,rfl⟩
    | one a _ _ | two a _ _ _ => cases (i a).1
  | one _ _ _ i j k =>
    cases g with
    | leaf a _ | two a _ _ _ => cases (i a).1
    | one a b d =>
      obtain ⟨e,rfl⟩ := i a
      cases e
      obtain ⟨rfl,rfl⟩ := j b
      obtain ⟨rfl,rfl⟩ := k d
      exact ⟨rfl,rfl⟩
  | two _ _ _ _ i j k l =>
    cases g with
    | leaf a _ | one a _ _ => cases (i a).1
    | two a b d e =>
      obtain ⟨he,rfl⟩ := i a
      cases he
      obtain ⟨rfl,rfl⟩ := j b
      obtain ⟨rfl,rfl⟩ := k d
      obtain ⟨rfl,rfl⟩ := l e
      exact ⟨rfl,rfl⟩
end

section
variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

variable {d e : I → ℤ} {u v : I → Bool}
theorem Fast.flag_and {P Q : I → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Fast n x (fun i => .flag (decide (P i))))
    (g : Fast n x (fun i => .flag (decide (Q i)))) :
    Fast n x (fun i => .flag (decide (P i ∧ Q i))) :=
  (h.and g).eq fun i => by simp

theorem Fast.sumFin (f : ∀ i, Fin (a i) → ℕ)
    (h : Fast n x (fun i => .nat (a i)))
    (entry : ∀ {K : Type} (pi : K → I) (z : K → W) (j : ∀ t, Fin (a (pi t))),
      Fast (fun t => n (pi t)) z (fun t => x (pi t)) →
      Fast (fun t => n (pi t)) z (fun t => W.nat (j t).val) →
      Fast (fun t => n (pi t)) z (fun t => .nat (f (pi t) (j t)))) :
    Fast n x (fun i => .nat (∑ j, f i j)) := by
  let S (i : I) (k : ℕ) := if h : k < a i then f i ⟨k,h⟩ else 0
  let L (i : I) (l : ℕ) := ∑ k ∈ Finset.range l, S i k
  have he (i : I) : L i (a i) = ∑ j, f i j := by
    rw [show L i (a i) = _ from (Fin.sum_univ_eq_sum_range (S i) (a i)).symm]
    simp only [S,dite_eq_left (Fin.isLt _), Fin.eta]
  let π := fun j : BoundIdx a => j.val.1
  have cap : Poly (fun t => n (π t)) (fun t : BoundIdx a => t.val.2) :=
    (h.numCap.subst π).le fun t => t.property.le
  have g := Fast.input ((h.cap_in.subst π).pair cap.nat)
  obtain ⟨p,hp⟩ := (entry π _ (fun t => ⟨_,t.property⟩) g.L g.R).numCap
  have bp : Poly n (fun i => p.atN (n i)) := ⟨p,fun _ => le_rfl⟩
  suffices u : Fast n x (fun i => W.nat (L i (a i))) from u.eq fun i => by rw [he]
  refine Fast.loop a (fun i l => W.nat (L i l)) h ?_ ?_ ?_
  · let ρ := fun t : Stage a => t.val.1
    apply Poly.nat
    refine ((h.numCap.mul bp).subst ρ).le fun t => ?_
    have hs : t.val.2 ≤ a (ρ t) := t.property
    refine (Finset.sum_le_card_nsmul _ _ (p.atN (n (ρ t))) (fun k hk => ?_)).trans ?_
    · have hk' := lt_of_lt_of_le (Finset.mem_range.mp hk) hs
      rw [show S (ρ t) k = _ from dite_eq_left hk']
      exact hp ⟨(ρ t,k),hk'⟩
    · rw [Finset.card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hs
  · exact (h.konst (.nat 0)).eq fun i => by simp [L]
  · intro K pi z j hj hx ht hv
    have g := entry pi z (fun t => ⟨_,hj t⟩) hx ht
    refine (hv.plus g).eq fun t => ?_
    simp only [L,Finset.sum_range_succ,S,dite_eq_left (hj t)]

theorem Fast.allFin (f : ∀ i, Fin (a i) → Bool)
    (h : Fast n x (fun i => .nat (a i)))
    (entry : ∀ {K : Type} (pi : K → I) (z : K → W) (j : ∀ t, Fin (a (pi t))),
      Fast (fun t => n (pi t)) z (fun t => x (pi t)) →
      Fast (fun t => n (pi t)) z (fun t => W.nat (j t).val) →
      Fast (fun t => n (pi t)) z (fun t => .flag (f (pi t) (j t)))) :
    Fast n x (fun i => .flag (decide (∀ j, f i j = true))) := by
  have u : Fast n x (fun i => .nat (∑ j, if f i j then (0:ℕ) else 1)) := by
    refine h.sumFin (fun i j => if f i j then 0 else 1) ?_
    intro K pi z j hx hj
    exact ((entry pi z j hx hj).cond (hj.konst (.nat 0))
      (hj.konst (.nat 1))).eq fun t => by cases f (pi t) (j t) <;> rfl
  refine (u.same (h.konst (.nat 0))).eq fun i => ?_
  simp
end

section
variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

variable {d e : I → ℤ}
theorem Fast.ringZ (h : Fast n x (fun i => .nat (a i))) :
    Fast n x (fun i => .num (a i)) := h
theorem Fast.zadd (h : Fast n x (fun i => .num (d i))) (g : Fast n x (fun i => .num (e i))) :
    Fast n x (fun i => .num (d i + e i)) := (h.pair g).use .plus
theorem Fast.zsub (h : Fast n x (fun i => .num (d i))) (g : Fast n x (fun i => .num (e i))) :
    Fast n x (fun i => .num (d i - e i)) := (h.pair g).use .minus
theorem Fast.zmul (h : Fast n x (fun i => .num (d i))) (g : Fast n x (fun i => .num (e i))) :
    Fast n x (fun i => .num (d i * e i)) := (h.pair g).use .times
theorem Fast.zdiv (h : Fast n x (fun i => .num (d i))) (g : Fast n x (fun i => .num (e i))) :
    Fast n x (fun i => .num (d i / e i)) := (h.pair g).use .quot
theorem Fast.zmod (h : Fast n x (fun i => .num (d i))) (g : Fast n x (fun i => .num (e i))) :
    Fast n x (fun i => .num (d i % e i)) := (h.pair g).use .rem
theorem Fast.zlt (h : Fast n x (fun i => .num (d i))) (g : Fast n x (fun i => .num (e i))) :
    Fast n x (fun i => .flag (decide (d i < e i))) := (h.pair g).use .lt
theorem Fast.zeq (h : Fast n x (fun i => .num (d i))) (g : Fast n x (fun i => .num (e i))) :
    Fast n x (fun i => .flag (decide (d i = e i))) := (h.pair g).use .eq

theorem Fast.zle (h : Fast n x (fun i => .num (d i))) (g : Fast n x (fun i => .num (e i))) :
    Fast n x (fun i => .flag (decide (d i ≤ e i))) :=
  (g.zlt h).not.eq fun _ => by congr 1; exact Bool.eq_iff_iff.mpr (by simp)
theorem Fast.leN (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .flag (decide (a i ≤ b i))) :=
  (g.lt h).not.eq fun _ => by congr 1; exact Bool.eq_iff_iff.mpr (by simp)
theorem Fast.znat (h : Fast n x (fun i => .num (d i))) :
    Fast n x (fun i => .nat (d i).toNat) := by
  refine ((h.zlt (h.konst (.num 0))).cond (h.konst (.nat 0)) h).eq fun i => ?_
  simp only [W.nat]
  split <;> congr 1 <;> simp_all only [decide_eq_true_eq] <;> omega

theorem Fast.ndiv (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .nat (a i / b i)) :=
  (h.ringZ.zdiv g.ringZ).eq fun _ => by rw [W.nat,Int.natCast_ediv]
theorem Fast.nmod (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .nat (a i % b i)) :=
  (h.ringZ.zmod g.ringZ).eq fun _ => by rw [W.nat,Int.natCast_emod]

theorem Fast.nmin (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .nat (min (a i) (b i))) :=
  ((h.leN g).cond h g).eq fun _ => by simp [min_def]; split <;> rfl
theorem Fast.nmax (h : Fast n x (fun i => .nat (a i))) (g : Fast n x (fun i => .nat (b i))) :
    Fast n x (fun i => .nat (max (a i) (b i))) :=
  ((h.leN g).cond g h).eq fun _ => by simp [max_def]; split <;> rfl
theorem Fast.npow (h : Fast n x (fun i => .nat (a i))) (k : ℕ) :
    Fast n x (fun i => .nat (a i ^ k)) := by
  induction k with
  | zero => exact (h.konst (.nat 1)).eq fun _ => by simp
  | succ k ih => exact (ih.times h).eq fun _ => by rw [pow_succ]
end

section
variable {I J : Type} {n a b : I → ℕ} {x y z : I → W}

theorem W.subSize {u v : List W} (h : u.Sublist v) : (W.list u).sz ≤ (W.list v).sz := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [list,pair_sz]; omega
  | cons_cons _ _ ih => rw [list,list,pair_sz,pair_sz]; omega

theorem Fast.tuple {d : ℕ} (f : I → Fin d → W)
    (h : ∀ j, Fast n x (fun i => f i j)) (hs : Poly n (fun i => (x i).sz)) :
    Fast n x (fun i => W.list (List.ofFn (f i))) := by
  induction d with
  | zero => exact ((Fast.input hs).konst (.num 0)).eq fun _ => by rw [List.ofFn_zero]; rfl
  | succ d ih =>
    exact ((h 0).pair (ih (fun i j => f i j.succ) (fun j => h j.succ))).eq
      fun _ => by rw [List.ofFn_succ]; rfl

theorem Fast.filtered {α : Type} (F : ∀ i, Fin (a i) → α)
    (enc : α → W) (P : I → α → Bool) (h : Fast n x (fun i => .nat (a i)))
    (entry : ∀ {K : Type} (pi : K → I) (z : K → W) (j : ∀ t, Fin (a (pi t))),
      Fast (fun t => n (pi t)) z (fun t => x (pi t)) →
      Fast (fun t => n (pi t)) z (fun t => .nat (j t).val) →
      Fast (fun t => n (pi t)) z (fun t => enc (F (pi t) (j t))) ∧
      Fast (fun t => n (pi t)) z (fun t => .flag (P (pi t) (F (pi t) (j t))))) :
    Fast n x (fun i => W.list (((List.ofFn (F i)).filter (P i)).map enc)) := by
  let L i := List.ofFn (F i)
  have full : Fast n x (fun i => W.list ((L i).map enc)) := by
    refine Fast.from_entries (h.eq fun i => by simp only [L,List.length_map,List.length_ofFn]) ?_
    intro K pi z j hj hx ht
    have hj' (t) : j t < a (pi t) := by
      simpa only [L,List.length_map,List.length_ofFn] using hj t
    exact (entry pi z (fun t => ⟨_,hj' t⟩) hx ht).1.eq fun t => by
      rw [List.getElem_map]; unfold L; rw [List.getElem_ofFn]
  let g (i) (l : ℕ) := W.list ((((L i).take l).filter (P i)).map enc)
  suffices u : Fast n x (fun i => g i (a i)) from u.eq fun i => by
    dsimp only [g,L]
    rw [List.take_of_length_le (by rw [List.length_ofFn])]
  refine Fast.loop a g h ?_ ?_ ?_
  · refine (full.cap.subst (fun t : Stage a => t.val.1)).le fun t => ?_
    apply W.subSize
    exact List.Sublist.map _ ((List.filter_sublist).trans (List.take_sublist ..))
  · exact (h.konst (.num 0)).eq fun i => by simp [g,W.list]
  · intro K pi z j hj hx ht hv
    obtain ⟨a₀,b₀⟩ := entry pi z (fun t => ⟨_,hj t⟩) hx ht
    refine (b₀.cond (hv.cat a₀.singleton) hv).eq fun t => ?_
    dsimp only [g,L]
    rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn];exact hj t),
      List.getElem_ofFn,List.filter_append,W.list_append]
    simp only [List.filter_cons,List.filter_nil,List.map_append]
    split <;> simp
end

end AuditQ20.Machine


namespace AuditQ20.Ports
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge AuditQ20.Machine
set_option autoImplicit false
set_option maxHeartbeats 1400000

section

def header (c m n : ℕ) (l r : W) : W :=
  .pair (.nat c) (.pair (.nat m) (.pair (.nat n) (.pair l r)))

theorem sz_header (c m n : ℕ) (l r : W) :
    (header c m n l r).sz = c + m + n + l.sz + r.sz + 7 := by
  simp only [header,W.pair_sz,W.nat_size]
  omega

namespace Plan
variable {m n : ℕ}
def tree {m n : ℕ} : Plan m n → W
  | copy => header 0 0 0 (.num 0) (.num 0)
  | merge => header 1 0 0 (.num 0) (.num 0)
  | init => header 2 0 0 (.num 0) (.num 0)
  | test => header 3 0 0 (.num 0) (.num 0)
  | id n => header 4 n 0 (.num 0) (.num 0)
  | seq a b => header 5 0 0 a.tree b.tree
  | left a => header 6 0 0 a.tree (.num 0)
  | @right m n a => header 7 m n a.tree (.num 0)

def debt {m n : ℕ} : Plan m n → ℕ
  | copy | merge | init | test => 0
  | id _ => 1
  | seq a b => a.debt + b.debt
  | left a | right a => a.debt

theorem sz_tree (a : Plan m n) : a.areaCost ≤ a.tree.sz ∧
    a.tree.sz ≤ 20*(a.areaCost+a.debt)^2 := by
  induction a with
  | @right m n a i =>
    obtain ⟨h₁,h₂,h₃⟩ := a.sizes
    have hm := h₁.trans h₃
    have hn := h₂.trans h₃
    rw [tree,sz_header,areaCost,debt]
    norm_num [W.sz] at *
    constructor
    · omega
    · rw [show 20*(a.areaCost+1+a.debt)^2 =
          20*(a.areaCost+a.debt)^2 + 40*(a.areaCost+a.debt)+20 by ring]
      omega
  | seq a b i j =>
    rw [tree,sz_header,areaCost,debt]
    have ha : 1 ≤ a.areaCost + a.debt := by nlinarith [i.2,a.tree.pos]
    have hb : 1 ≤ b.areaCost + b.debt := by nlinarith [j.2,b.tree.pos]
    constructor
    · omega
    · nlinarith [i.2,j.2,Nat.mul_le_mul ha hb]
  | left a i =>
    rw [tree,sz_header,areaCost,debt]
    norm_num [W.sz] at *
    constructor
    · omega
    · rw [show 20*(a.areaCost+1+a.debt)^2 =
          20*(a.areaCost+a.debt)^2 + 40*(a.areaCost+a.debt)+20 by ring]
      omega
  | id n =>
    rw [tree,sz_header,areaCost,debt]
    norm_num [W.sz]
    constructor <;> nlinarith
  | _ => decide +kernel

theorem re_tree {p q : ℕ} (a : Plan m n) (h : m = p) (g : n = q) :
    (a.retype h g).tree = a.tree := by subst p q; rfl
theorem re_debt {p q : ℕ} (a : Plan m n) (h : m = p) (g : n = q) :
    (a.retype h g).debt = a.debt := by subst p q; rfl

theorem debt_trailing (a : Plan m n) (k : ℕ) : (a.trailing k).debt = a.debt := by
  induction k with
  | zero => rw [trailing,re_debt]
  | succ k ih => rw [trailing,re_debt,debt,ih]

theorem debt_pull (i : Fin n) : (pull i).debt = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [pull_head,debt_trailing]; decide +kernel
    · rw [pull_next,debt,debt_trailing,debt,debt,ih]
      decide +kernel

theorem debt_prepare (s : Tape) : (prepare s).debt = 1 := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    rw [prepare,debt,debt_trailing,ih]
    rcases a with _|(_|_) <;> decide +kernel

theorem debt_drain (n : ℕ) : (drain n).debt = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [drain,debt,debt_trailing,ih]; decide +kernel

end Plan

theorem Gates.debt_build {n : ℕ} (g : Gates n) : g.build.debt = 1 := by
  induction g with
  | output i => rw [Gates.build,Plan.debt,Plan.debt,Plan.debt_pull, Plan.debt_drain,
      Plan.debt_trailing]; decide +kernel
  | nand i j g ih =>
    rw [Gates.build,Plan.debt,Plan.debt_pull,Plan.debt,Plan.debt_pull,Plan.debt,
      Plan.debt_trailing,ih]
    decide +kernel
end

section
variable {I : Type} {n : I → ℕ} {x : I → W}

theorem writeHead (k : ℕ) {a b : I → ℕ} {u v : I → W}
    (ha : Fast n x (fun i => .nat (a i))) (hb : Fast n x (fun i => .nat (b i)))
    (hu : Fast n x u) (hv : Fast n x v) :
    Fast n x (fun i => header k (a i) (b i) (u i) (v i)) :=
  (ha.konst (.nat k)).pair (ha.pair (hb.pair (hu.pair hv)))

theorem writeSeq {a b : I → W} (h : Fast n x a) (g : Fast n x b) :
    Fast n x (fun i => header 5 0 0 (a i) (b i)) :=
  writeHead 5 (h.konst (.nat 0)) (h.konst (.nat 0)) h g

theorem writeLeft {a : I → W} (h : Fast n x a) :
    Fast n x (fun i => header 6 0 0 (a i) (.num 0)) :=
  writeHead 6 (h.konst (.nat 0)) (h.konst (.nat 0)) h (h.konst (.num 0))

theorem writeRight {a b : I → ℕ} {u : I → W} (ha : Fast n x (fun i => .nat (a i)))
    (hb : Fast n x (fun i => .nat (b i))) (h : Fast n x u) :
    Fast n x (fun i => header 7 (a i) (b i) (u i) (.num 0)) :=
  writeHead 7 ha hb h (ha.konst (.num 0))

open Plan
theorem writeTrailing {m o : ℕ} {p : I → Plan m o} {k : I → ℕ}
    (h : Fast n x (fun i => (p i).tree)) (hk : Fast n x (fun i => .nat (k i))) :
    Fast n x (fun i => ((p i).trailing (k i)).tree) := by
  have he (i : I) (j : ℕ) :
      ((p i).trailing j).tree.sz ≤ (p i).tree.sz + j*(m+o+16+2*j) := by
    induction j with
    | zero => rw [trailing,re_tree]; simp
    | succ j ih =>
      rw [trailing,re_tree,tree,sz_header,Nat.succ_mul]
      have := Nat.mul_le_mul_left j (show m+o+16+2*j ≤ m+o+16+2*(j+1) by omega)
      norm_num [W.sz] at *
      omega
  refine Fast.loop k (fun i j => ((p i).trailing j).tree) hk ?_ ?_ ?_
  · let pi := fun j : Stage k => j.val.1
    have hq : Poly (fun t => n (pi t)) (fun t : Stage k => t.val.2) :=
      (hk.numCap.subst pi).le fun t => t.property
    exact ((h.cap.subst pi).add (hq.mul ((Poly.con _ (m+o+16)).add
      ((Poly.con _ 2).mul hq)))).le fun _ => he _ _
  · exact h.eq fun _ => by rw [trailing,re_tree]
  · intro J f z j _ _ hj hv
    exact (writeRight (hj.inc m) (hj.inc o) hv).eq fun _ => by rw [trailing,re_tree,tree]

theorem writeWires {k : I → ℕ} (hk : Fast n x (fun i => .nat (k i))) :
    Fast n x (fun i => .nat (wires (k i))) :=
  ((hk.konst (.nat 2)).times hk).eq fun i => by rw [wires_eq]

theorem writeDrain {k : I → ℕ} (hk : Fast n x (fun i => .nat (k i))) :
    Fast n x (fun i => (drain (k i)).tree) := by
  refine Fast.loop k (fun _ j => (drain j).tree) hk ?_ (hk.konst ((drain 0).tree)) ?_
  · let pi := fun j : Stage k => j.val.1
    have q : Poly (fun t => n (pi t)) (fun t : Stage k => t.val.2) :=
      (hk.numCap.subst pi).le fun t => t.property
    have c := q.mul ((Poly.con _ 1900).add ((Poly.con _ 2).mul q))
    refine ((Poly.con _ 20).mul ((c.add (Poly.con _ 1)).pow 2)).le fun i => ?_
    refine (sz_tree _).2.trans ?_
    rw [debt_drain]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add (drain_cost _ _ le_rfl) le_rfl) _)
  · intro J f z j _ _ hj hv
    exact writeSeq (writeTrailing (hj.konst test.tree) (writeWires hj)) hv
end

section
variable {I : Type} {n : I → ℕ} {x : I → W}

open Plan
def pullCode (b j : ℕ) := (pull (n:=b+j+1) ⟨j,by omega⟩).tree

theorem pullCode_eq (m : ℕ) (i : Fin m) : pullCode (m-i.val-1) i.val = (pull i).tree := by
  obtain ⟨j,hj⟩ := i
  let b := m - j - 1
  have h (t : ℕ) (e : b+j+1 = t) (hg : j < t) :
      pullCode b j = (pull (n:=t) ⟨j,hg⟩).tree := by
    cases e
    rfl
  exact h _ (by dsimp [b]; omega) hj

theorem writePull {m : I → ℕ} (i : ∀ t, Fin (m t))
    (hm : Fast n x (fun t => .nat (m t))) (hi : Fast n x (fun t => .nat (i t).val)) :
    Fast n x (fun t => (pull (i t)).tree) := by
  let b := fun t => m t - (i t).val - 1
  have hb : Fast n x (fun t => .nat (b t)) := (hm.minus hi).dec 1
  suffices hg : Fast n x (fun t => pullCode (b t) (i t).val) from
    hg.eq (fun t => pullCode_eq _ _)
  refine Fast.loop (fun t => (i t).val) (fun t => pullCode (b t)) hi ?_ ?_ ?_
  · let pi := fun j : Stage (fun t => (i t).val) => j.val.1
    have q := hm.numCap.subst pi
    have c := q.mul ((Poly.con _ 1900).add ((Poly.con _ 2).mul q))
    refine ((Poly.con _ 20).mul (c.pow 2)).le fun j => ?_
    have hj : b (pi j) + j.val.2 + 1 ≤ m (pi j) := by
      have hv : j.val.2 ≤ (i (pi j)).val := j.property
      dsimp only [b]
      omega
    unfold pullCode
    refine (sz_tree _).2.trans ?_
    rw [debt_pull,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((pull_cost _ _ hj).trans (Nat.mul_le_mul_right _ hj)) _)
  · refine (writeTrailing (hi.konst dup.tree) (writeWires hb)).eq fun t => ?_
    change _ = (pull (0 : Fin (b t + 1))).tree
    rw [pull_head]
  · intro J f z j hj hx ht hv
    have step := writeTrailing (ht.konst cross.tree)
      (writeWires ((hx.thenDo (hb.subst f)).plus (ht.inc 1)))
    refine (writeSeq (writeLeft (writeLeft hv)) step).eq fun t => ?_
    let d : Fin (b (f t)+j t+1) := ⟨j t,by omega⟩
    change _ = (pull d.succ).tree
    rw [pull_next,tree,tree,tree]
    rfl
end

section
variable {I : Type} {n : I → ℕ} {x : I → W}

theorem chooseForms {y : I → W} {p : I → Bool} {A B : Type} (a : A → I) (b : B → I)
    (h : Fast n x (fun i => .flag (p i)))
    (cover : ∀ i, (p i = true → ∃ j, a j = i) ∧ (p i = false → ∃ j, b j = i))
    (ha : Fast (fun j => n (a j)) (fun j => x (a j)) (fun j => y (a j)))
    (hb : Fast (fun j => n (b j)) (fun j => x (b j)) (fun j => y (b j))) :
    Fast n x y := by
  refine h.split ?_ ?_
  · intro J f hf
    choose r hr using fun j => (cover (f j)).1 (hf j)
    simpa only [hr] using ha.subst r
  · intro J f hf
    choose r hr using fun j => (cover (f j)).2 (hf j)
    simpa only [hr] using hb.subst r

open Plan
def token : Mark → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def inlets (s : Tape) := W.list (s.map (W.nat ∘ token))
theorem inlets_size (s : Tape) : (inlets s).sz ≤ s.length * 4 + 1 := by
  unfold inlets
  have h := W.list_max (s.map (W.nat ∘ token)) 3 (by
    intro u hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
    rcases b with _|(_|_) <;> decide)
  simpa only [List.length_map] using h

theorem writePin {a : I → Mark} (h : Fast n x (fun i => W.nat (token (a i)))) :
    Fast n x (fun i => (pin (a i)).tree) := by
  refine ((h.same (h.konst (.nat 0))).cond (h.konst (pin none).tree)
    ((h.same (h.konst (.nat 1))).cond (h.konst (pin (some false)).tree)
      (h.konst (pin (some true)).tree))).eq fun i => ?_
  rcases a i with _|(_|_) <;> rfl

def shorter : Tape → List Tape
  | [] => []
  | _ :: s => [s]

theorem writePrepare : Fast List.length inlets (fun s => (prepare s).tree) := by
  have d := Poly.base (@List.length Mark)
  have c := d.mul ((Poly.con _ 1900).add ((Poly.con _ 2).mul d))
  refine Fast.fold shorter (fun s => s.length+1) (d.add (Poly.con _ 1))
    ?_ (((d.mul (Poly.con _ 4)).add (Poly.con _ 1)).le inlets_size)
    (((Poly.con _ 20).mul ((c.add (Poly.con _ 1)).pow 2)).le ?_) ?_ ?_
  · intro s
    cases s <;> simp [shorter]
  · intro s
    refine (sz_tree _).2.trans ?_
    rw [debt_prepare]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add (prepare_cost _ _ le_rfl) le_rfl) _)
  · intro h
    exact (h.isLeaf.cond (h.konst (.num 0)) h.R.singleton).eq fun s => by cases s <;> rfl
  · intro z h g
    refine chooseForms (fun _ : Unit => ([] : Tape)) (fun i : Mark × Tape => i.1 :: i.2)
      h.isLeaf ?_ (h.konst (Plan.id 0).tree |>.subst (fun _ : Unit => [])) ?_
    · intro i
      cases i with
      | nil => exact ⟨fun _ => ⟨(),rfl⟩,by intro e; contradiction⟩
      | cons a s => exact ⟨by intro e; contradiction,fun _ => ⟨(a,s),rfl⟩⟩
    · let f := fun i : Mark × Tape => i.1 :: i.2
      have u := h.subst f
      have l : Fast (fun i => (f i).length) (fun i => z (f i))
          (fun i => .nat i.2.length) :=
        u.R.len.eq fun i => by simp [f,inlets,W.list,W.R,W.list_len]
      exact writeSeq (g.subst f).L (writeTrailing
        (writePin (a:=Prod.fst) u.L) (writeWires l))
end

section

open Plan
def Gates.word {b : ℕ} : Gates b → W
  | .output i => .nat i.val
  | .nand i j g => .pair (.pair (.nat i.val) (.nat j.val)) g.word

theorem Gates.word_est {b : ℕ} (g : Gates b) :
    g.word.length = g.gates ∧ g.word.sz ≤ (g.gates+1)*(2*(b+g.gates+1)+4) := by
  induction g with
  | output i =>
    simp only [word,gates,W.nat_size]
    exact ⟨rfl,by omega⟩
  | @nand n i j g ih =>
    simp only [word,gates,W.pair_sz,W.nat_size,W.length,ih.1]
    rw [Nat.succ_mul (g.gates+1),show n+(g.gates+1)= n+1+g.gates by omega]
    exact ⟨trivial,by omega⟩

structure Box where
  n : ℕ
  g : Gates n
namespace Box
def size (u : Box) := u.n + u.g.gates + 1
def word (u : Box) := W.pair (.nat u.n) u.g.word
def children : Box → List Box
  | ⟨_,.output _⟩ => []
  | ⟨_,.nand _ _ g⟩ => [⟨_,g⟩]

def out (u : Σ m, Fin m) : Box := ⟨u.1,.output u.2⟩
def step (u : Σ m, Fin m × Fin m × Gates (m+1)) : Box := ⟨_,.nand u.2.1 u.2.2.1 u.2.2.2⟩
theorem cases_word (u : Box) : ((word u).R.atom = true → ∃ i, out i = u) ∧
    ((word u).R.atom = false → ∃ j, step j = u) := by
  rcases u with ⟨n,g⟩
  cases g with
  | output i => exact ⟨fun _ => ⟨⟨_,i⟩,rfl⟩,by intro h; contradiction⟩
  | nand i j g => exact ⟨by intro h; contradiction,fun _ => ⟨⟨_,i,j,g⟩,rfl⟩⟩
theorem input_bound : Poly size (fun i => (word i).sz) := by
  have b := Poly.base size
  have a : Poly size (fun i => i.n) := b.le fun i => by unfold size; omega
  refine a.nat.pair ((b.mul (((Poly.con _ 2).mul b).add (Poly.con _ 4))).le fun u => ?_)
  exact u.g.word_est.2.trans (Nat.mul_le_mul_right _ (by unfold size; omega))
theorem output_bound : Poly size (fun i => i.g.build.tree.sz) := by
  have b := Poly.base size
  have c := (Poly.con _ 2).mul b
  have d := b.mul ((c.add (Poly.con _ 1)).mul ((Poly.con _ 1900).add c))
  refine ((Poly.con _ 20).mul ((d.add (Poly.con _ 1)).pow 2)).le fun i => ?_
  refine (sz_tree _).2.trans ?_
  rw [Gates.debt_build]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add ((i.g.build_cost _ le_rfl).trans
      (Nat.mul_le_mul_right _ (by unfold size; omega))) le_rfl) _)
end Box
open Box
abbrev NandArgs := Σ m, Fin m × Fin m × Gates (m+1)
theorem writeGates : Fast Box.size Box.word (fun i => i.g.build.tree) := by
  refine Fast.fold children (fun i => i.g.gates+1)
    ((Poly.base Box.size).le fun i => by unfold Box.size; omega) ?_
    input_bound output_bound ?_ ?_
  · rintro ⟨n,g⟩
    cases g <;> simp [children,Box.size,Gates.gates]; omega
  · intro h
    have hn : Fast Box.size Box.word (fun i => .nat i.n) := h.L
    exact (h.R.isLeaf.cond (h.konst (.num 0)) (((hn.inc 1).pair h.R.R).singleton)).eq
      fun ⟨_,g⟩ => by cases g <;> rfl
  · intro z h f
    refine chooseForms out step h.R.isLeaf cases_word ?_ ?_
    · have v := h.subst out
      have a : Fast (fun j => (out j).size) (fun j => z (out j)) (fun j => .nat j.1) := v.L
      exact writeSeq (writePull (I:=Σ m, Fin m) (m:=Sigma.fst) (fun j => j.2) a v.R)
        (writeSeq (writeTrailing (a.konst requireBit.tree) (writeWires a)) (writeDrain a))
    · have v := h.subst step
      have a : Fast (fun j => (step j).size) (fun j => z (step j)) (fun j => .nat j.1) := v.L
      have b : Fast (fun j => (step j).size) (fun j => z (step j)) (fun j => .nat j.2.1.val) := v.R.L.L
      exact writeSeq (writePull (I:=NandArgs) (m:=Sigma.fst) (fun j => j.2.2.1) a v.R.L.R)
        (writeSeq (writePull (I:=NandArgs) (m:=fun j => j.1+1) (fun j => j.2.1.succ) (a.inc 1) (b.inc 1))
          (writeSeq (writeTrailing (a.konst nandPlan.tree) (writeWires a)) (f.subst step).L))
end

section

def Problem.word (a : Problem) := W.pair (inlets a.mask) a.scheme.word
def Problem.box (a : Problem) : Box := ⟨a.mask.length, a.scheme⟩

theorem code_bound : Poly Problem.size (fun a => a.word.sz) := by
  have d : Poly Problem.size (fun a => a.mask.length) := (Poly.base _).le
    fun a => by unfold Problem.size Gates.size; omega
  have b : Poly Problem.size (fun a => a.scheme.word.sz) :=
    (Box.input_bound.subst Problem.box).le fun a => (Box.word a.box).rr
  exact (((d.mul (Poly.con _ 4)).add (Poly.con _ 1)).le fun _ => inlets_size _).pair b

theorem writePlan : Fast Problem.size Problem.word (fun a => a.plan.tree) := by
  have x := Fast.input code_bound
  have d : Fast Problem.size Problem.word (fun a => W.nat a.mask.length) :=
    x.L.len.eq fun a => by simp [Problem.word,W.L,inlets,W.list_len]
  have u := x.L.useAt writePrepare Problem.mask (fun _ => rfl) d.numCap
  have g := (d.pair x.R).thenDo (writeGates.subst Problem.box)
  exact writeSeq u g

theorem read_size : Fast Problem.size Problem.word (fun a => .nat a.size) := by
  have x := Fast.input code_bound
  exact ((x.L.len.plus x.R.len).inc 1).eq fun a => by
    simp [Problem.size,Gates.size,Problem.word,W.L,W.R,inlets,W.list_len,a.scheme.word_est.1]

theorem code_lower (a : Problem) : a.size ≤ a.word.sz := by
  have u := (inlets a.mask).len
  rw [inlets,W.list_len,List.length_map] at u
  have v := a.scheme.word.len
  rw [a.scheme.word_est.1] at v
  unfold Problem.size Gates.size Problem.word inlets
  rw [W.pair_sz]
  omega

theorem writePrice : Fast Problem.size Problem.word (fun a => .nat (Gates.polynomial a.size)) := by
  have b := read_size
  have t := (b.konst (.nat 2)).times b
  have g := (b.konst (.nat 1900)).plus t
  exact (b.times g).plus (b.times ((t.inc 1).times g))

def canvas (a : Problem) := Gates.polynomial a.size
def rows (a : Problem) := a.plan.draw (canvas a)
def cells (a : Problem) := board (canvas a) (rows a)
theorem canvas_bound (a : Problem) : a.plan.width ≤ canvas a :=
  a.plan.sizes.2.2.trans (Gates.close_cost _ _)
theorem cells_iff (a : Problem) : a.sat ↔ rawOK (cells a) (total (pad (cells a))) := by
  have hw := canvas_bound a
  have he : a.sat ↔ a.plan.acts [] [] := (Gates.close_iff ..).symm
  rw [he,cells,rows,← panel_iff (a.plan.flat _ hw)]
  constructor
  · exact fun h => a.plan.complete hw rfl h
  · intro h
    obtain ⟨y,hy,_⟩ := a.plan.sound hw (x:=[]) rfl h
    have he := List.length_eq_zero_iff.mp (a.plan.length_out rfl hy)
    exact he ▸ hy
end

section
variable {I : Type} {n : I → ℕ} {x : I → W}

instance finiteTiles : Fintype TileKind :=
  ⟨{.BLANK,.STRAIGHT,.TURN,.CLAUSE_3,.CLAUSE_2_OPP,.VARIABLE_A,.VARIABLE_B},
    fun k => by cases k <;> decide⟩
instance finiteSyms : Fintype Sym8 :=
  ⟨{.id,.r90,.r180,.r270,.fx,.fy,.d1,.d2},fun k => by cases k <;> decide⟩

noncomputable def symbol (t : Label) : ℕ := (Fintype.equivFin Label t).val
noncomputable def letter (t : Label) := W.nat (symbol t)
noncomputable def row (l : Line) := W.list (l.map letter)
noncomputable def sheet (p : Panel) := W.list (p.map row)

theorem fastTable {a : I → Label} (h : Fast n x (fun i => letter (a i))) (f : Label → W) :
    Fast n x (fun i => f (a i)) := by
  let e := Fintype.equivFin Label
  let l := List.ofFn (fun j => f (e.symm j))
  refine ((h.konst (W.list l)).item (a:=fun i => (e (a i)).val) h).eq fun i => ?_
  rw [W.list_look, List.getElem?_eq_getElem (by rw [show l.length = Fintype.card Label from List.length_ofFn]; exact (e (a i)).isLt)]
  simp [l]

theorem sheet_size {w : ℕ} {p : Panel} (h : Flat w p) :
    (sheet p).sz ≤ p.length * (w * (Fintype.card Label+1)+2) + 1 := by
  have e := W.list_max (p.map row) (w * (Fintype.card Label+1)+1) (by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    have v := W.list_max (l.map letter) (Fintype.card Label) (by
      intro y hy
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
      rw [letter,W.nat_size]
      exact (Fintype.equivFin Label t).isLt)
    rw [List.length_map,h _ hl] at v
    exact v)
  rw [List.length_map] at e
  exact e

theorem writeRep (t : Label) {a : I → ℕ} (h : Fast n x (fun i => .nat (a i))) :
    Fast n x (fun i => row (List.replicate (a i) t)) :=
  (h.replicate (h.konst (letter t))).eq fun i => by simp [row]
theorem writeAppend {a b : I → Line}
    (h : Fast n x (fun i => row (a i))) (g : Fast n x (fun i => row (b i))) :
    Fast n x (fun i => row (a i ++ b i)) :=
  (h.cat g).eq fun i => by simp [row,W.list_append]
theorem writeMove (e : Bool) {a : I → ℕ} (h : Fast n x (fun i => .nat (a i))) :
    Fast n x (fun i => row (moveLine e (a i))) := by
  have stretchF (u v : Label) : Fast n x (fun i => row (stretch u v (a i-1))) :=
    (h.konst (letter u)).pair (writeAppend (a:=fun i => List.replicate (a i-1) horiz)
      (b:=fun _ => [v]) (writeRep horiz (h.dec 1)) (h.konst (row [v])))
  refine ((h.same (h.konst (.nat 0))).cond (h.konst (row [vert]))
    (stretchF (if e then br else tr) (if e then tl else bl))).eq fun i => ?_
  cases e <;> cases a i <;> rfl

open Plan
theorem writePairLine (s t : Label) {w : I → ℕ} (h : Fast n x (fun i => .nat (w i))) :
    Fast n x (fun i => sheet (pairLine s t (w i))) :=
  (writeAppend (a:=fun _ => [s,t]) (b:=fun i => filler (w i-2)) (h.konst (row [s,t]))
    (writeRep blank (h.dec 2))).singleton
theorem writeKeepL {a : I → Panel} (h : Fast n x (fun i => sheet (a i))) :
    Fast n x (fun i => sheet (keepLeft (a i))) := by
  have g : Fast n x (fun i => W.list ((a i).map row)) := h
  refine (g.map (W.pair (letter vert)) (fun u => (u.konst (letter vert)).pair u)).eq fun i => ?_
  simp only [sheet,keepLeft,List.map_map]; rfl
theorem writeKeepR {a : I → Panel} (h : Fast n x (fun i => sheet (a i))) :
    Fast n x (fun i => sheet (keepRight (a i))) := by
  have g : Fast n x (fun i => W.list ((a i).map row)) := h
  refine (g.map (fun l => l.append (row [vert])) (fun u => u.cat (u.konst (row [vert])))).eq fun i => ?_
  simp only [sheet,keepRight,List.map_map]
  congr 2
  funext t
  simp [row,W.list_append]
end

section

open Plan
structure Page where
  m : ℕ
  n : ℕ
  plan : Plan m n
  w : ℕ
  hw : plan.width ≤ w

namespace Page
def cost (a : Page) := a.w+a.plan.tree.sz
def input (a : Page) := W.pair (.nat a.w) a.plan.tree
noncomputable def image (a : Page) := sheet (a.plan.draw a.w)
def parts : Page → List Page
  | ⟨_,_,.seq a b,w,h⟩ => [⟨_,_,a,w,(max_le_iff.mp h).1⟩,⟨_,_,b,w,(max_le_iff.mp h).2⟩]
  | ⟨_,_,.left a,w,h⟩ => [⟨_,_,a,w-1,by rw [width] at h; omega⟩]
  | ⟨_,_,.right a,w,h⟩ => [⟨_,_,a,w-1,by rw [width] at h; omega⟩]
  | _ => []
theorem decreasing (a : Page) :
    (a.parts).length ≤ 2 ∧ (∀ b ∈ a.parts, b.cost ≤ a.cost) ∧
    ((a.parts.map fun v => v.plan.tree.sz).sum+1 ≤ a.plan.tree.sz) := by
  rcases a with ⟨_,_,a,w,h⟩
  cases a <;> simp [cost,parts,tree,sz_header] <;> omega

theorem input_cost : Poly cost (fun a => a.input.sz) :=
  ((Poly.base cost).add (Poly.con _ 2)).le fun a => by
    rw [input,W.pair_sz,W.nat_size]; unfold cost; omega
theorem image_cost : Poly cost (fun a => a.image.sz) := by
  have p := Poly.base cost
  refine ((((Poly.con _ 2).mul p).mul ((p.mul
    (Poly.con _ (Fintype.card Label + 1))).add (Poly.con _ 2))).add (Poly.con _ 1)).le fun a => ?_
  refine (sheet_size (a.plan.flat _ a.hw)).trans (Nat.add_le_add ?_ le_rfl)
  have h := a.plan.sz_tree.1
  exact Nat.mul_le_mul ((a.plan.height _).trans
    (Nat.mul_le_mul_left _ (by unfold cost; omega)))
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) le_rfl)

def tagI (a : Page) := a.plan.tree.L.int.toNat
def argM (a : Page) := a.plan.tree.R.L.int.toNat
def argN (a : Page) := a.plan.tree.R.R.L.int.toNat
def first (a : Page) := a.plan.tree.R.R.R.L
def second (a : Page) := a.plan.tree.R.R.R.R
variable {z : Page → W}
theorem getArgs (hx : Fast cost z input) :
    Fast cost z (fun a => .nat a.tagI) ∧ Fast cost z (fun a => .nat a.argM) ∧
    Fast cost z (fun a => .nat a.argN) := by
  exact ⟨hx.R.L.eq (fun ⟨_,_,a,_,_⟩ => by cases a <;> rfl),
    hx.R.R.L.eq (fun ⟨_,_,a,_,_⟩ => by
      cases a <;> simp [input,argM,tree,header,W.L,W.R,W.int,W.nat]),
    hx.R.R.R.L.eq (fun ⟨_,_,a,_,_⟩ => by
      cases a <;> simp [input,argN,tree,header,W.L,W.R,W.int,W.nat])⟩

theorem splitPage (hx : Fast cost z input) :
    Fast cost z (fun a => W.list (a.parts.map input)) := by
  have ht := (getArgs hx).1
  have hw : Fast cost z (fun a => .nat a.w) := hx.L
  have ha : Fast cost z first := hx.R.R.R.R.L
  have hb : Fast cost z second := hx.R.R.R.R.R
  refine ((ht.lt (hx.konst (.nat 5))).cond (hx.konst (.num 0))
    ((ht.same (hx.konst (.nat 5))).cond
      ((hw.pair ha).double (hw.pair hb)) (((hw.dec 1).pair ha).singleton))).eq ?_
  rintro ⟨_,_,a,w,_⟩
  cases a <;> rfl

def sub1 : Page → Panel
  | ⟨_,_,.seq a _,w,_⟩ => a.draw w
  | ⟨_,_,.left a,w,_⟩ => a.draw (w-1)
  | ⟨_,_,.right a,w,_⟩ => a.draw (w-1)
  | _ => []
def sub2 : Page → Panel
  | ⟨_,_,.seq _ b,w,_⟩ => b.draw w
  | _ => []

theorem getPanels (hy : Fast cost z (fun a => W.list (a.parts.map image))) :
    Fast cost z (fun a => sheet a.sub1) ∧ Fast cost z (fun a => sheet a.sub2) :=
  ⟨hy.L.eq (fun ⟨_,_,a,_,_⟩ => by cases a <;> rfl),
   hy.R.L.eq (fun ⟨_,_,a,_,_⟩ => by cases a <;> rfl)⟩
end Page
end

section
variable {I : Type} {n : I → ℕ} {x : I → W}

theorem sheetCat {a b : I → Panel}
    (h : Fast n x (fun i => sheet (a i))) (g : Fast n x (fun i => sheet (b i))) :
    Fast n x (fun i => sheet (a i ++ b i)) :=
  (h.cat g).eq fun i => by simp [sheet,W.list_append]

open Plan Page
theorem writePage : Fast Page.cost Page.input Page.image := by
  refine Fast.fold parts (fun a => a.plan.tree.sz)
    ((Poly.base _).le (fun _ => Nat.le_add_left _ _)) Page.decreasing
    input_cost image_cost splitPage ?_
  intro z hx hy
  obtain ⟨ht,hm,hn⟩ := getArgs hx
  obtain ⟨ha,hb⟩ := getPanels hy
  have hw : Fast Page.cost z (fun a => .nat a.w) := hx.L
  have top := writeAppend (a:=fun a : Page => passes a.argM)
    (b:=fun a => moveLine true (a.w-1-a.argM)) (writeRep vert hm)
    (writeMove true ((hw.dec 1).minus hm))
  have bot := writeAppend (a:=fun a : Page => passes a.argN)
    (b:=fun a => moveLine false (a.w-1-a.argN)) (writeRep vert hn)
    (writeMove false ((hw.dec 1).minus hn))
  have rightF := top.pair (sheetCat (b:=fun a : Page =>
    [passes a.argN ++ moveLine false (a.w-1-a.argN)]) (writeKeepR ha) bot.singleton)
  have f6 := (ht.same (ht.konst (.nat 6))).cond (writeKeepL ha) rightF
  have f5 := (ht.same (ht.konst (.nat 5))).cond (sheetCat ha hb) f6
  have f4 := (ht.same (ht.konst (.nat 4))).cond (ht.konst (.num 0)) f5
  have f3 := (ht.same (ht.konst (.nat 3))).cond (writePairLine br bl hw) f4
  have f2 := (ht.same (ht.konst (.nat 2))).cond (writePairLine tr tl hw) f3
  have f1 := (ht.same (ht.konst (.nat 1))).cond (writePairLine joiner bl hw) f2
  refine ((ht.same (ht.konst (.nat 0))).cond (writePairLine fork tl hw) f1).eq ?_
  rintro ⟨_,_,a,w,_⟩
  cases a <;> rfl

def Problem.page (a : Problem) : Page := ⟨0,0,a.plan,canvas a,canvas_bound a⟩
theorem writeRows : Fast Problem.size Problem.word (fun a => sheet (rows a)) :=
  (writePrice.pair writePlan).useAt writePage Problem.page (fun _ => rfl)
    (writePrice.numCap.add writePlan.cap)

theorem readCells {a : I → Problem}
    (hs : Fast n x (fun i => sheet (rows (a i))))
    (j : ∀ i, Fin (canvas (a i))) (l : ∀ i, Fin (rows (a i)).length)
    (hj : Fast n x (fun i => .nat (j i).val)) (hl : Fast n x (fun i => .nat (l i).val)) :
    Fast n x (fun i => letter (cells (a i) (j i) (l i))) := by
  refine ((hs.item hl).item hj).eq fun i => ?_
  have hf : Flat (canvas (a i)) (rows (a i)) := (a i).plan.flat _ (canvas_bound _)
  have h₁ := (l i).isLt
  have h₂ := (j i).isLt
  have h₃ : (j i).val < ((rows (a i))[(l i).val]).length := by
    rw [hf _ (List.getElem_mem h₁)]; exact h₂
  simp only [sheet,W.list_look,cells,board,pixel,List.getElem?_map,
    List.getElem?_eq_getElem h₁,Option.map_some,Option.getD_some,row,
    List.getElem?_eq_getElem h₃]
end

section

def Xc (a : Problem) := canvas a+2
def Yc (a : Problem) := (rows a).length+2
def raw (a : Problem) : TileGrid (Xc a) (Yc a) := pad (cells a)
noncomputable def fieldGrid (a : Problem) : TileGrid (Xc a) (Yc a) := compileGrid (cells a)

structure View {I : Type} (n : I → ℕ) (x : I → W) (a : I → Problem) : Prop where
  w : Fast n x (fun i => .nat (canvas (a i)))
  s : Fast n x (fun i => sheet (rows (a i)))

theorem masterView : View Problem.size Problem.word (fun a => a) := ⟨writePrice,writeRows⟩

variable {I : Type} {n : I → ℕ} {x : I → W}
variable {a : I → Problem}

theorem View.atInput {J : Type} (h : View n x a) (f : J → I) {z : J → W}
    (hx : Fast (fun t => n (f t)) z (fun t => x (f t))) :
    View (fun t => n (f t)) z (fun t => a (f t)) :=
  ⟨hx.thenDo (h.w.subst f),hx.thenDo (h.s.subst f)⟩

theorem View.height (h : View n x a) : Fast n x (fun i => .nat (rows (a i)).length) :=
  h.s.len.eq fun _ => by simp [sheet,W.list_len]

theorem View.widthP (h : View n x a) : Fast n x (fun i => .nat (Xc (a i))) := h.w.inc 2
theorem View.heightP (h : View n x a) : Fast n x (fun i => .nat (Yc (a i))) := h.height.inc 2

theorem View.cell (h : View n x a) (j : ∀ i, Fin (Xc (a i))) (l : ∀ i, Fin (Yc (a i)))
    (hj : Fast n x (fun i => .nat (j i).val)) (hl : Fast n x (fun i => .nat (l i).val)) :
    Fast n x (fun i => letter ((raw (a i)).cell (j i) (l i))) := by
  let P (i) := 1 ≤ (j i).val ∧ (j i).val ≤ canvas (a i) ∧
    1 ≤ (l i).val ∧ (l i).val ≤ (rows (a i)).length
  have p : Fast n x (fun i => .flag (decide (P i))) :=
    ((hj.konst (.nat 1)).leN hj).flag_and ((hj.leN h.w).flag_and
      (((hl.konst (.nat 1)).leN hl).flag_and (hl.leN h.height)))
  refine p.split ?_ ?_
  · intro J f hf
    have e (t) : P (f t) := of_decide_eq_true (hf t)
    let j' : ∀ t, Fin (canvas (a (f t))) := fun t =>
      ⟨(j (f t)).val-1,by have := e t; unfold P at this; omega⟩
    let l' : ∀ t, Fin (rows (a (f t))).length := fun t =>
      ⟨(l (f t)).val-1,by have := e t; unfold P at this; omega⟩
    exact (readCells (a:=fun t => a (f t)) (h.s.subst f) j' l'
      ((hj.subst f).dec 1) ((hl.subst f).dec 1)).eq fun t => by
      rw [raw,pad]; dsimp only; rw [dite_eq_left (e t)]
  · intro J f hf
    exact ((hj.subst f).konst (letter blank)).eq fun t => by
      rw [raw,pad]; dsimp only; rw [dite_eq_right (show ¬P (f t) from of_decide_eq_false (hf t))]
      rfl

def delta (l : Label) (u v : ℕ) :=
  tileDelta l.1 (symApply l.2 u v).1 (symApply l.2 u v).2

theorem View.side (h : View n x a) (j : ∀ i, Fin (Xc (a i))) (l : ∀ i, Fin (Yc (a i)))
    (hj : Fast n x (fun i => .nat (j i).val)) (hl : Fast n x (fun i => .nat (l i).val))
    (r s : ℕ) :
    Fast n x (fun i => .num ((raw (a i)).cellDelta (j i) (l i) r s)) :=
  fastTable (h.cell j l hj hl) (fun t => W.num (delta t r s))
end

section

def across (a : Problem) (i : Fin (canvas a + 1)) (j : Fin (Yc a)) :=
  decide ((raw a).cellDelta i.castSucc j 12 6 = (raw a).cellDelta i.succ j 0 6)
def along (a : Problem) (i : Fin (Xc a)) (j : Fin ((rows a).length+1)) :=
  decide ((raw a).cellDelta i j.castSucc 6 12 = (raw a).cellDelta i j.succ 6 0)

theorem sides_match (a : Problem) :
    MidMatch (raw a) ↔
    (∀ i, decide (∀ j, across a i j = true) = true) ∧
    (∀ i, decide (∀ j, along a i j = true) = true) := by
  simp only [across,along,decide_eq_true_eq,MidMatch]
  constructor
  · intro h
    exact ⟨fun i j => h.1 i.val i.succ.isLt j,fun i j => h.2 i j.val j.succ.isLt⟩
  · intro h
    exact ⟨fun i ih j => h.1 ⟨i,Nat.lt_of_succ_lt_succ ih⟩ j,
      fun i j jh => h.2 i ⟨j,Nat.lt_of_succ_lt_succ jh⟩⟩

variable {I : Type} {n : I → ℕ} {x : I → W}
variable {a : I → Problem}

theorem View.matching (h : View n x a) :
    Fast n x (fun i => .flag (decide (MidMatch (raw (a i))))) := by
  have e := fun i => propext (sides_match (a i))
  simp_rw [e]
  apply Fast.flag_and
  · refine (h.w.inc 1).allFin (fun t i => decide (∀ j, across (a t) i j = true)) ?_
    intro J f z j hx hj
    have v := h.atInput f hx
    refine v.heightP.allFin (fun t l => across (a (f t)) (j t) l) ?_
    intro K g y l hy hl
    have u := v.atInput g hy
    have m := hy.thenDo (hj.subst g)
    exact (u.side (fun t => (j (g t)).castSucc) l m hl 12 6).zeq
      (u.side (fun t => (j (g t)).succ) l (m.inc 1) hl 0 6)
  · refine h.widthP.allFin (fun t i => decide (∀ j, along (a t) i j = true)) ?_
    intro J f z j hx hj
    have v := h.atInput f hx
    refine (v.height.inc 1).allFin (fun t l => along (a (f t)) (j t) l) ?_
    intro K g y l hy hl
    have u := v.atInput g hy
    have m := hy.thenDo (hj.subst g)
    exact (u.side (fun t => j (g t)) (fun t => (l t).castSucc) m hl 6 12).zeq
      (u.side (fun t => j (g t)) (fun t => (l t).succ) m (hl.inc 1) 6 0)

theorem View.tolls (h : View n x a) : Fast n x (fun i => .nat (total (raw (a i)))) := by
  have e (t : I) : total (raw (a t)) =
      ∑ i, ∑ j, toll ((raw (a t)).cell i j).1 :=
    Fintype.sum_prod_type _
  simp_rw [e]
  refine h.widthP.sumFin _ ?_
  intro J f z j hx hj
  have v := h.atInput f hx
  refine v.heightP.sumFin _ ?_
  intro K g y l hy hl
  exact fastTable ((v.atInput g hy).cell (fun t => j (g t)) l
    (hy.thenDo (hj.subst g)) hl) (fun s => .nat (toll s.1))

theorem View.limit (h : View n x a) (k : ℕ) :
    Fast n x (fun i => .nat (budget (cells (a i)) k (total (raw (a i))))) := by
  refine (h.matching.cond ((h.w.konst (.nat (5+2*k))).plus h.tolls)
    (h.w.konst (.nat 0))).eq fun i => ?_
  rw [budget]
  split
  · next he =>
      split
      · rfl
      · next hbad => exact False.elim (hbad (of_decide_eq_true he))
  · next he =>
      split
      · next he' => exact False.elim (he (decide_eq_true he'))
      · rfl
end

section
variable {I : Type} {n : I → ℕ} {x : I → W}
variable {a : I → Problem}

theorem View.field (h : View n x a) (j : ∀ i, Fin (Xc (a i))) (l : ∀ i, Fin (Yc (a i)))
    (hj : Fast n x (fun i => .nat (j i).val)) (hl : Fast n x (fun i => .nat (l i).val)) :
    Fast n x (fun i => letter ((fieldGrid (a i)).cell (j i) (l i))) := by
  refine (h.matching.cond (h.cell j l hj hl) (hj.konst (letter blank))).eq fun i => ?_
  rw [fieldGrid,compileGrid]
  split
  · next e =>
    split
    · rfl
    · next hm => exact False.elim (hm (of_decide_eq_true e))
  · next e =>
    split
    · next hm => exact False.elim (e (decide_eq_true hm))
    · rw [pad]; dsimp only; split <;> rfl

theorem look_ofFn {r j : ℕ} (f : Fin r → W) (h : j < r) :
    (W.list (List.ofFn f)).look j = f ⟨j,h⟩ := by
  rw [W.list_look, List.getElem?_eq_getElem (by rw [List.length_ofFn];exact h),
    Option.getD_some,List.getElem_ofFn]

theorem fastDelta {t : I → Label} {u v : I → ℕ}
    (ht : Fast n x (fun i => letter (t i))) (hu : Fast n x (fun i => .nat (u i)))
    (hv : Fast n x (fun i => .nat (v i))) :
    Fast n x (fun i => .num (if u i ≤ 12 ∧ v i ≤ 12 then delta (t i) (u i) (v i) else DELTA_MAX)) := by
  let tab (l : Label) := W.list (List.ofFn (fun r : Fin 13 =>
    W.list (List.ofFn (fun s : Fin 13 => W.num (delta l r.val s.val)))))
  have b := (hu.leN (ht.konst (.nat 12))).flag_and (hv.leN (ht.konst (.nat 12)))
  refine (b.cond (((fastTable ht tab).item hu).item hv) (ht.konst (.num DELTA_MAX))).eq fun i => ?_
  by_cases e : u i ≤ 12 ∧ v i ≤ 12
  · have hr : u i < 13 := by omega
    have hs : v i < 13 := by omega
    simp only [e, and_self, decide_true, ite_true,tab]
    rw [look_ofFn _ hr,look_ofFn _ hs]
  · simp [e]

theorem View.relief {s t : I → ℤ} (h : View n x a)
    (hs : Fast n x (fun i => .num (s i))) (ht : Fast n x (fun i => .num (t i))) :
    Fast n x (fun i => .num ((fieldGrid (a i)).globalDelta (s i,t i))) := by
  let f (i) := min (Xc (a i)-1) ((s i).toNat/12)
  let g (i) := min (Yc (a i)-1) ((t i).toNat/12)
  have hf (i) : f i < Xc (a i) := by unfold f Xc; omega
  have hg (i) : g i < Yc (a i) := by unfold g Yc; omega
  have d := h.w.konst (.nat 12)
  have l := (h.widthP.dec 1).nmin (hs.znat.ndiv d)
  have r := (h.heightP.dec 1).nmin (ht.znat.ndiv d)
  have v := h.field (fun i => ⟨f i,hf i⟩) (fun i => ⟨g i,hg i⟩) l r
  refine (fastDelta v (hs.znat.minus (d.times l)) (ht.znat.minus (d.times r))).eq fun i => ?_
  simp only [TileGrid.globalDelta]
  rw [dite_eq_left (hf i),dite_eq_left (hg i)]
  rfl
end

section
variable {I : Type} {n : I → ℕ} {x : I → W}
variable {a : I → Problem}

theorem View.roofZ (h : View n x a) :
    Fast n x (fun i => .num (topZ (Xc (a i)) (Yc (a i)))) := by
  have u := h.widthP.ringZ
  have v := h.heightP.ringZ
  have d := ((u.konst (.num 1539360)).zmul
    ((u.zmul u).zadd (v.zmul v))).zadd (u.konst (.num 48000))
  exact (((u.konst (.num 2)).zmul d).zadd (u.konst (.num 58204))).eq
    fun i => by simp only [topZ,roof,sq]

theorem View.radiusN (h : View n x a) :
    Fast n x (fun i => .nat (radius (Xc (a i)) (Yc (a i)))) := by
  have d := h.w.konst (.nat 12)
  exact ((d.times h.widthP).nmax (d.times h.heightP)).nmax
    ((h.roofZ.zsub (d.konst (.num (-58200)))).zadd (d.konst (.num 1))).znat

theorem coarseZ {s : I → ℤ} (h : Fast n x (fun i => .num (s i))) :
    Fast n x (fun i => .num (coarse1D 12 (s i))) := by
  have d := h.konst (.num (12:ℕ))
  have u := h.zdiv d
  exact (((d.zmul u).zmul (u.zsub (d.konst (.num 1)))).zdiv
    (d.konst (.num 2))).zadd (u.zmul (h.zmod d))

theorem View.surface {s t : I → ℤ} (h : View n x a)
    (hs : Fast n x (fun i => .num (s i))) (ht : Fast n x (fun i => .num (t i))) :
    Fast n x (fun i => .num ((fieldGrid (a i)).globalPhi (s i,t i))) :=
  ((hs.konst (.num C_CONST)).zmul ((coarseZ hs).zadd (coarseZ ht))).zadd (h.relief hs ht)

theorem View.scan_point (h : View n x a) (k : ℕ) (v : I → Fin (3+k) → ℤ)
    (hv : ∀ j, Fast n x (fun i => .num (v i j))) :
    Fast n x (fun i => .flag (scan (fieldGrid (a i)) k (v i))) := by
  have m := h.w.konst (.num 0)
  induction k with
  | zero =>
    have r := hv 0
    have s := hv 1
    have t := hv 2
    have d := m.konst (.num 12)
    exact (m.zle r).flag_and ((r.zle (d.zmul h.widthP.ringZ)).flag_and
      ((m.zle s).flag_and ((s.zle (d.zmul h.heightP.ringZ)).flag_and
        (((h.surface r s).zle t).flag_and (t.zle h.roofZ)))))
  | succ k ih =>
    have g := ih (fun i j => v i j.castSucc) (fun j => hv j.castSucc)
    have u := hv (Fin.last (3+k))
    have d := (m.konst (.num 2)).zmul (h.radiusN.ringZ.zadd (m.konst (.num (k:ℤ))))
    exact g.and ((m.zle u).flag_and (u.zle d))

def lim (a : Problem) (k : ℕ) := 2*(radius (Xc a) (Yc a)+k)

theorem View.limN (h : View n x a) (k : ℕ) :
    Fast n x (fun i => .nat (lim (a i) k)) :=
  (h.w.konst (.nat 2)).times (h.radiusN.inc k)

theorem readDigit {d : ℕ} {r : I → ℕ} (j : ∀ i, Fin ((2*r i+1)^d))
    (hr : Fast n x (fun i => .nat (r i)))
    (hj : Fast n x (fun i => .nat (j i).val)) (l : Fin d) :
    Fast n x (fun i => .num (decode d (r i) (j i) l)) := by
  have b := ((hr.konst (.nat 2)).times hr).inc 1
  refine ((((hj.ndiv (b.npow l.val)).nmod b).ringZ).zsub hr.ringZ).eq ?_
  intro i
  rw [decode,finFunctionFinEquiv_symm_apply_val]
end

section

def pointWord {d : ℕ} (v : Fin d → ℤ) := W.list (List.ofFn fun j => W.num (v j))
def Instance.word {k : ℕ} (s : Instance k) := W.pair (.nat s.limit) (.list (s.points.map pointWord))
theorem injectList : Function.Injective W.list := by
  intro l
  induction l with
  | nil => rintro (_|_) <;> simp [W.list]
  | cons h t ih =>
    rintro (_|⟨_,_⟩)
    · simp [W.list]
    · simp only [W.list,W.pair.injEq,List.cons.injEq]
      exact fun e => ⟨e.1,ih e.2⟩
theorem injectPoint {d : ℕ} : Function.Injective (@pointWord d) := by
  intro x y h
  have e := List.ofFn_injective (injectList h)
  exact funext fun i => W.num.inj (congrFun e i)
theorem Instance.injectWord {k : ℕ} : Function.Injective (@Instance.word k) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ e
  simp only [Instance.word,W.nat,W.pair.injEq,W.num.injEq,Int.natCast_inj] at e
  have h := List.map_injective_iff.mpr (@injectPoint (3+k)) (injectList e.2)
  rw [h,e.1]

def compile (k : ℕ) (a : Problem) := produce (cells a) k

theorem writePoints (k : ℕ) :
    Fast Problem.size Problem.word (fun a => .list ((compile k a).points.map pointWord)) := by
  let r := fun a => lim a k
  have d := masterView.limN k
  have t := (((d.konst (.nat 2)).times d).inc 1).npow (3+k)
  refine t.filtered (fun a => decode (3+k) (r a)) pointWord
    (fun a => scan (fieldGrid a) k) ?_
  intro J f z j hx hj
  have v := masterView.atInput f hx
  have u := readDigit (r:=fun i => r (f i)) j (v.limN k) hj
  exact ⟨Fast.tuple _ u hx.cap_in, v.scan_point k _ u⟩

theorem writeInstance (k : ℕ) :
    Fast Problem.size Problem.word (fun a => (compile k a).word) :=
  (masterView.limit k).pair (writePoints k)

theorem compile_spec (k : ℕ) (a : Problem) :
    (compile k a).proper ∧ small (compile k a) a.size ∧
    (a.sat ↔ (compile k a).realYes) ∧ (a.sat ↔ (compile k a).ratYes) := by
  have c : a.plan.areaCost ≤ Gates.polynomial a.size := Gates.close_cost _ _
  have h := a.plan.height (canvas a)
  have u : canvas a + 2 ≤ extent a.size := by unfold canvas extent; omega
  have v : (rows a).length + 2 ≤ extent a.size := by unfold rows extent; omega
  obtain ⟨_,_,g,r⟩ := explicit_reduction (cells a) k (total (raw a))
  exact ⟨produce_proper _ _, produce_small _ k _ u v, (cells_iff a).trans r,(cells_iff a).trans g⟩

theorem from_circuits (k : ℕ) :
    Fast (fun a => a.word.sz) Problem.word (fun a => (compile k a).word) ∧
    ∀ a, (compile k a).proper ∧ small (compile k a) a.size ∧
      (a.sat ↔ (compile k a).realYes) ∧ (a.sat ↔ (compile k a).ratYes) :=
  ⟨(writeInstance k).rebase ((Poly.base _).le code_lower), compile_spec k⟩
end

section

open Plan
def inbox (s : Bits) := W.list (s.map W.flag)
def fixed (s : Bits) (n : ℕ) : Tape := s.map some ++ List.replicate n none

theorem fixed_size (s : Bits) (n : ℕ) : (fixed s n).length = s.length+n := by simp [fixed]
theorem fixed_spec (s t : Bits) (n : ℕ) :
    List.Forall₂ permits (fixed s n) t ↔ ∃ y, y.length = n ∧ t = s ++ y := by
  induction s generalizing t with
  | nil =>
    simp only [fixed,List.map_nil,List.nil_append,exists_eq_right']
    constructor
    · intro h
      simpa using h.length_eq.symm
    · intro h
      subst n
      induction t with
      | nil => exact .nil
      | cons a t ih =>
        rw [List.length_cons,List.replicate_succ]
        exact .cons (Or.inl rfl) ih
  | cons a s ih =>
    have e : fixed (a :: s) n = some a :: fixed s n := rfl
    rw [e]
    constructor
    · intro h
      cases h with
      | @cons _ b _ t v w =>
        have : a = b := by simpa [permits] using v
        obtain ⟨y,hy,rfl⟩ := (ih t).mp w
        exact ⟨y,hy,by rw [this]; rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact .cons (Or.inr rfl) ((ih _).mpr ⟨y,hy,rfl⟩)

structure Family where
  extra : ℕ → ℕ
  circuit : ∀ m, Gates (m+extra m)
namespace Family
def accepts (f : Family) (s : Bits) :=
  ∃ y : Bits, y.length = f.extra s.length ∧
    (f.circuit s.length).eval (s ++ y) = true

def uniform (f : Family) :=
  Fast (fun m => m) W.nat (fun m => W.pair (.nat (f.extra m)) (f.circuit m).word)

def align {u v : ℕ} (e : u = v) (g : Gates v) : Gates u := e.symm ▸ g

def fill (f : Family) (s : Bits) : Problem :=
  ⟨fixed s (f.extra s.length), align (fixed_size s (f.extra s.length)) (f.circuit s.length)⟩

theorem fill_spec (f : Family) (s : Bits) : (f.fill s).sat ↔ f.accepts s := by
  have eq (u v : ℕ) (e : u = v) (g : Gates v) :
      (align e g).eval = g.eval := by cases e; rfl
  simp only [Problem.sat,Gates.Sat,fill,eq,fixed_spec,accepts]
  constructor
  · rintro ⟨_,⟨y,h,rfl⟩,he⟩
    exact ⟨_,h,he⟩
  · rintro ⟨y,h,he⟩
    exact ⟨_,⟨_,h,rfl⟩,he⟩

theorem fill_code (f : Family) (s : Bits) :
    (f.fill s).word = W.pair (inlets (fixed s (f.extra s.length))) (f.circuit s.length).word := by
  have eq (u v : ℕ) (e : u = v) (g : Gates v) :
      (align e g).word = g.word := by cases e; rfl
  simp only [fill,Problem.word,eq]

theorem from_bits : Fast List.length inbox inbox := by
  refine Fast.input ((((Poly.base _).mul (Poly.con _ 3)).add (Poly.con _ 1)).le fun s => ?_)
  have e := W.list_max (s.map W.flag) 2 (by
    intro t ht
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    exact W.flag_size _)
  rw [List.length_map] at e
  exact e

theorem wireBits :
    Fast List.length inbox (fun s => inlets (s.map some)) := by
  have v : Fast List.length inbox (fun s => W.list (s.map W.flag)) := from_bits
  refine (v.map (fun w => W.num (w.int+1)) (fun h => (h.pair (h.konst (.num 1))).use .plus)).eq ?_
  intro s
  simp only [inlets,List.map_map]
  congr 2
  funext b
  cases b <;> rfl

theorem fill_time {f : Family} (h : f.uniform) : Fast List.length inbox (fun s => (f.fill s).word) := by
  have l : Fast List.length inbox (fun s => .nat s.length) :=
    from_bits.len.eq fun s => by simp [inbox,W.list_len]
  have g := l.thenDo (h.subst (@List.length Bool))
  have e : Fast List.length inbox (fun s => W.nat (f.extra s.length)) := g.L
  refine ((wireBits.cat (e.replicate (g.konst (W.nat (token none))))).pair g.R).eq ?_
  intro s
  rw [fill_code]
  simp only [inlets,fixed,List.map_append,List.map_replicate,Function.comp_apply,W.list_append,W.R]
end Family
end

section

/-- Polynomially uniform Boolean verifiers, with a fixed certificate
    length for each input length. Both lengths and references are unary. -/
def InNP (L : Bits → Prop) : Prop :=
  ∃ f : Family, f.uniform ∧ ∀ x, L x ↔ f.accepts x

def rnums {d : ℕ} (Y : Set (Fin d → ℤ)) :=
  {n : ℕ | ∃ L : List (Halfspace d), IsRelaxation Y L ∧ L.length = n}
def qnums {d : ℕ} (Y : Set (Fin d → ℤ)) :=
  {n : ℕ | ∃ L : List (RatHalfspace d), IsRatRelaxation Y L ∧ L.length = n}
noncomputable def rc {d : ℕ} (Y : Set (Fin d → ℤ)) := sInf (rnums Y)
noncomputable def rcQ {d : ℕ} (Y : Set (Fin d → ℤ)) := sInf (qnums Y)

theorem Instance.optimum {k : ℕ} {a : Instance k} (ha : a.proper) :
    rc a.domain = rcQ a.domain ∧ (a.realYes ↔ rc a.domain ≤ a.limit) ∧
    (a.ratYes ↔ rcQ a.domain ≤ a.limit) := by
  obtain ⟨_,_,_,_,_,⟨B,hB⟩,h⟩ := ha
  have e : (qnums a.domain).Nonempty := ⟨_,B,hB,rfl⟩
  have u : (rnums a.domain).Nonempty := ⟨_,B.map RatHalfspace.toReal,hB,rfl⟩
  have h₁ : rc a.domain ∈ rnums a.domain := Nat.sInf_mem u
  have h₂ : rcQ a.domain ∈ qnums a.domain := Nat.sInf_mem e
  obtain ⟨C,hC,lC⟩ := h₁
  obtain ⟨D,hD,lD⟩ := h₂
  obtain ⟨P,hP,lP⟩ := h C hC
  refine ⟨le_antisymm ?_ ?_,⟨?_,fun w => ⟨C,hC,lC.le.trans w⟩⟩,
    ⟨?_,fun w => ⟨D,hD,lD.le.trans w⟩⟩⟩
  · exact Nat.sInf_le (s:=rnums a.domain) ⟨D.map RatHalfspace.toReal,hD,by rw [List.length_map,lD]⟩
  · exact (Nat.sInf_le (s:=qnums a.domain) ⟨P,hP,rfl⟩).trans (lP.trans lC.le)
  · rintro ⟨V,hV,lV⟩
    exact (Nat.sInf_le (s:=rnums a.domain) ⟨V,hV,rfl⟩).trans lV
  · rintro ⟨V,hV,lV⟩
    exact (Nat.sInf_le (s:=qnums a.domain) ⟨V,hV,rfl⟩).trans lV

def Solves (L : Bits → Prop) {k : ℕ} (a : Bits → Instance k) : Prop :=
  ∀ x, (a x).proper ∧ rc (a x).domain = rcQ (a x).domain ∧
    (L x ↔ rc (a x).domain ≤ (a x).limit) ∧ (L x ↔ rcQ (a x).domain ≤ (a x).limit)

def HardVia {k : ℕ} (encode : Instance k → W) : Prop :=
  ∀ L, InNP L → ∃ a : Bits → Instance k,
    Fast List.length inbox (fun s => encode (a s)) ∧ Solves L a

theorem hard_points (k : ℕ) : HardVia (@Instance.word k) := by
  rintro L ⟨f,h,u⟩
  have g := Family.fill_time h
  refine ⟨fun x => compile k (f.fill x), g.thenDo (((from_circuits k).1.subst f.fill).rebase
    g.cap),?_⟩
  intro x
  have s := (u x).trans (f.fill_spec x).symm
  obtain ⟨p,_,r,q⟩ := compile_spec k (f.fill x)
  obtain ⟨eq,v,w⟩ := Instance.optimum p
  exact ⟨p,eq,s.trans (r.trans v),s.trans (q.trans w)⟩

theorem question20 : HardVia (@Instance.word 0) := hard_points 0
end

end AuditQ20.Ports


namespace AuditQ20.Representation
open AHSQ19 AHSQ19.Tiles AHSQ19.Bridge AuditQ20.Machine AuditQ20.Ports
set_option autoImplicit false
set_option maxHeartbeats 1200000

section

abbrev ZV (d : ℕ) := Fin d → ℤ
abbrev RV (d : ℕ) := Fin d → ℝ

variable {d : ℕ}
def form {R : Type} [CommRing R] (v w : Fin d → R) := ∑ i, v i * w i
def vec {R : Type} (b : R) (v : Fin d → R) : Fin (d+1) → R := Fin.cons b v
def tl {R : Type} (v : Fin (d+1) → R) (i : Fin d) := v i.succ
def within (a : ZV d) (b : ℕ) := ∀ i, |a i| ≤ (b:ℤ)

theorem cast_form (x y : ZV d) :
    form (intVecToReal x) (intVecToReal y) = ((form x y : ℤ) : ℝ) := by
  simp [form,intVecToReal]
theorem form_succ {R : Type} [CommRing R] (a b : Fin (d+1) → R) :
    form a b = a 0*b 0 + form (tl a) (tl b) := Fin.sum_univ_succ _
theorem form_mix (x y z : RV d) (t : ℝ) :
    form (x+t • y) z = form x z + t * form y z := by
  simp [form,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
theorem form_symm {R : Type} [CommRing R] (a b : Fin d → R) :
    form a b = form b a := by simp only [form,mul_comm]
theorem hit {α : Type} (s : Finset α) (a b : α → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∃ i ∈ s, b i < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ s, 0 ≤ a i + t*b i) ∧
      ∃ i ∈ s, b i < 0 ∧ a i + t*b i = 0 := by
  classical
  have h : (s.filter fun i => b i < 0).Nonempty := by
    obtain ⟨i,hi,v⟩ := hb
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,v⟩⟩
  obtain ⟨i,hi,hg⟩ := Finset.exists_min_image _ (fun i => a i / -b i) h
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hi
  have ht := div_nonneg (ha i hm) (neg_nonneg.mpr hn.le)
  refine ⟨_, ht,?_,i,hm,hn,?_⟩
  · intro j hj
    by_cases e : b j < 0
    · have g := (le_div_iff₀ (neg_pos.mpr e)).mp (hg _ (Finset.mem_filter.mpr ⟨hj,e⟩))
      linarith
    · exact add_nonneg (ha j hj) (mul_nonneg ht (le_of_not_gt e))
  · linarith [div_mul_cancel₀ (a i) (neg_ne_zero.mpr hn.ne)]

def unitZ (d : ℕ) (s : ℤ) : ZV (d+1) := vec s (fun _ => 0)
theorem unit_le {s : ℤ} {b : ℕ} (hs : |s| ≤ 1) (hb : 1 ≤ b) :
    within (unitZ d s) b := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [unitZ,vec] using hs.trans (show 1 ≤ (b:ℤ) by omega)
  · simp [unitZ,vec]
theorem unit_form (s : ℤ) (w : RV (d+1)) :
    form (intVecToReal (unitZ d s)) w = (s:ℝ) * w 0 := by
  rw [form_succ]
  simp [unitZ,vec,tl,intVecToReal,form]

def squash {R : Type} [CommRing R] (a b : Fin (d+1) → R) (i : Fin d) :=
  a 0 ^ 2 * b i.succ - a 0 * b 0 * a i.succ
def back {R : Type} [CommRing R] (a : Fin (d+1) → R) (v : Fin d → R) : Fin (d+1) → R :=
  vec (-a 0 * form v (tl a)) (fun i => a 0 ^ 2 * v i)
theorem form_squash {R : Type} [CommRing R] (v : Fin d → R) (a b : Fin (d+1) → R) :
    form v (squash a b) = a 0 ^ 2 * form v (tl b) - a 0*b 0*form v (tl a) := by
  simp only [form,squash,tl,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros; ring
theorem eliminate (v a b : RV (d+1)) (h : form v a = 0) :
    form (tl v) (squash a b) = a 0 ^ 2 * form v b := by
  rw [form_succ] at h
  rw [form_squash,form_succ]
  linear_combination -(a 0*b 0) * h
theorem form_back {R : Type} [CommRing R] (v : Fin d → R) (a b : Fin (d+1) → R) :
    form (back a v) b = form v (squash a b) := by
  rw [form_succ,form_squash]
  simp only [back,vec,Fin.cons_zero,form,tl,Fin.cons_succ,mul_assoc,← Finset.mul_sum]
  ring
end

section
variable {d : ℕ}

theorem cast_squash (a b : ZV (d+1)) :
    intVecToReal (squash a b) = squash (intVecToReal a) (intVecToReal b) := by
  ext; simp [intVecToReal,squash]
theorem cast_back (a : ZV (d+1)) (v : ZV d) :
    intVecToReal (back a v) = back (intVecToReal a) (intVecToReal v) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [intVecToReal,back,vec,form,tl]

theorem squash_bound {a x : ZV (d+1)} {b : ℕ} (ha : within a b) (hx : within x b) :
    within (squash a x) (2*b^3) := by
  intro i
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_pow]
  push_cast
  calc
    _ ≤ (b:ℤ)^2*b + b*b*b := by gcongr <;> first | apply ha | apply hx
    _ = _ := by ring

theorem back_bound {a : ZV (d+1)} {v : ZV d} {b c : ℕ} (ha : within a b) (hv : within v c) :
    within (back a v) (1 + (d+1)*b^2*c) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [back,vec,Fin.cons_zero,abs_mul,abs_neg]
    have hv' : |form v (tl a)| ≤ (d:ℤ) * (c*b) := by
      calc
        _ ≤ ∑ i, |v i * tl a i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin d, (c:ℤ)*b := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (hv j) (ha j.succ) (abs_nonneg _) (by positivity)
        _ = _ := by simp
    push_cast
    have h := mul_le_mul (ha 0) hv' (abs_nonneg _) (by positivity)
    nlinarith [show 0 ≤ (b:ℤ)^2*c by positivity]
  · simp only [back,vec,Fin.cons_succ,abs_mul,abs_pow]
    push_cast
    have h := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha 0) 2) (hv j)
      (abs_nonneg _) (by positivity)
    nlinarith [show 0 ≤ (d:ℤ)*b^2*c by positivity]

def cutoff : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, b => 1 + (d+1)*b^2*cutoff d (2*b^3)

theorem cutoff_pos (d b : ℕ) : 1 ≤ cutoff d b := by cases d <;> rw [cutoff]; omega
end

section
variable {d : ℕ}

def separates (X : Finset (ZV d)) (w v : RV d) :=
  (∀ x ∈ X, 0 ≤ form v (intVecToReal x)) ∧ form v w < 0

theorem findPivot (X : Finset (ZV (d+1))) (b : ℕ) (hb : 1 ≤ b)
    (hX : ∀ x ∈ X, within x b) (w v : RV (d+1)) (h : separates X w v) :
    (∃ z : ZV (d+1), within z (cutoff (d+1) b) ∧ separates X w (intVecToReal z)) ∨
    ∃ a : ZV (d+1), within a b ∧ a 0 ≠ 0 ∧ ∃ u, separates X w u ∧
      form u (intVecToReal a) = 0 := by
  have move (s : ℤ) (hs : (s:ℝ) * w 0 ≤ 0)
      (ht : ∃ x ∈ X, (s:ℝ) * x 0 < 0) :
      ∃ a : ZV (d+1), within a b ∧ a 0 ≠ 0 ∧ ∃ u, separates X w u ∧
        form u (intVecToReal a) = 0 := by
    obtain ⟨r,hr,hg,a,ha,hm,he⟩ := hit X _ (fun x => (s:ℝ) * x 0) h.1 ht
    have an : a 0 ≠ 0 := by intro e; simp [e] at hm
    refine ⟨a,hX a ha,an,v+r • intVecToReal (unitZ d s),⟨?_,?_⟩,?_⟩
    · intro t ht
      rw [form_mix,unit_form]
      exact hg t ht
    · rw [form_mix,unit_form]
      exact add_neg_of_neg_of_nonpos h.2 (mul_nonpos_of_nonneg_of_nonpos hr hs)
    · rw [form_mix,unit_form]
      exact he
  rcases lt_trichotomy (w 0) 0 with hw|hw|hw
  · by_cases hn : ∃ x ∈ X, (↑(1:ℤ):ℝ) * x 0 < 0
    · exact .inr (move 1 (by simpa using hw.le) hn)
    push Not at hn
    exact .inl ⟨unitZ d 1,unit_le (by decide) (cutoff_pos ..),
      fun t ht => by rw [unit_form]; exact hn t ht, by rw [unit_form]; simpa using hw⟩
  · right
    by_cases hn : ∃ x ∈ X, x 0 ≠ 0
    · obtain ⟨x,hx,hne⟩ := hn
      rcases lt_or_gt_of_ne hne with e|e
      · exact move 1 (by simp [hw]) ⟨x,hx,by simpa using e⟩
      · exact move (-1) (by simp [hw]) ⟨x,hx,by simpa using e⟩
    push Not at hn
    let a := unitZ d 1
    refine ⟨a,unit_le (by decide) hb,by show (1:ℤ) ≠ 0; decide,
      v + (-v 0) • intVecToReal a,⟨?_,?_⟩,?_⟩
    · intro t ht
      rw [form_mix, unit_form, show intVecToReal t 0 = 0 by simp [intVecToReal, hn t ht],
        mul_zero,mul_zero,add_zero]
      exact h.1 t ht
    · rw [form_mix, unit_form,hw,mul_zero,mul_zero,add_zero]
      exact h.2
    · rw [form_mix, form_symm v,unit_form,unit_form]
      simp [a,unitZ,vec,intVecToReal]
  · by_cases hn : ∃ x ∈ X, (↑(-1:ℤ):ℝ) * x 0 < 0
    · exact .inr (move (-1) (by simp [hw.le]) hn)
    push Not at hn
    exact .inl ⟨unitZ d (-1),unit_le (by decide) (cutoff_pos ..),
      fun t ht => by rw [unit_form]; exact hn t ht, by rw [unit_form]; simpa using hw⟩
end

section
variable {d : ℕ}

theorem bounded_separate (X : Finset (ZV d)) (b : ℕ) (hb : 1 ≤ b)
    (hX : ∀ x ∈ X, within x b) (w v : RV d) (h : separates X w v) :
    ∃ z : ZV d, within z (cutoff d b) ∧ separates X w (intVecToReal z) := by
  induction d generalizing b with
  | zero =>
    have hx := h.2
    simp [form] at hx
  | succ d ih =>
    rcases findPivot X b hb hX w v h with r|⟨a,ha,hn,u,hu,he⟩
    · exact r
    have ep : 0 < intVecToReal a 0 ^2 := sq_pos_of_ne_zero (by simpa [intVecToReal])
    have p : 1 ≤ 2*b^3 := Nat.succ_le_of_lt (by positivity)
    have g : separates (X.image (squash a)) (squash (intVecToReal a) w) (tl u) := by
      constructor
      · intro r hr
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
        rw [cast_squash, eliminate _ _ _ he]
        exact mul_nonneg ep.le (hu.1 _ hx)
      · rw [eliminate _ _ _ he]
        exact mul_neg_of_pos_of_neg ep hu.2
    have k : ∀ x ∈ X.image (squash a), within x (2*b^3) := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      exact squash_bound ha (hX _ hx)
    obtain ⟨z,hz,hs⟩ := ih _ _ p k _ _ g
    refine ⟨back a z,back_bound ha hz,?_,?_⟩
    · intro x hx
      rw [cast_back,form_back,← cast_squash]
      exact hs.1 _ (Finset.mem_image_of_mem _ hx)
    · rw [cast_back,form_back]
      exact hs.2
end

section
variable {d : ℕ}

def liftI (x : ZV d) := vec 1 x
def liftR (x : RV d) := vec 1 x
def value (v : RV (d+1)) (x : RV d) := form v (liftR x)
def rate (v : ZV (d+1)) (x : ZV d) := form v (liftI x)
def hull (X : Finset (ZV d)) := convexHull ℝ (intVecToReal '' (X : Set (ZV d)))
def fits (X : Finset (ZV d)) (b : ℕ) := 1 ≤ b ∧ ∀ x ∈ X, within x b

theorem embed_lift (x : ZV d) : intVecToReal (liftI x) = liftR (intVecToReal x) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [liftI,liftR,intVecToReal,vec]
theorem rate_cast (v : ZV (d+1)) (x : ZV d) :
    value (intVecToReal v) (intVecToReal x) = (rate v x : ℝ) := by
  rw [value,← embed_lift,cast_form]; rfl
theorem aff (v : RV (d+1)) (x : RV d) :
    value v x = v 0 + form (tl v) x := by
  rw [value,form_succ];simp [liftR,vec,tl,form]
theorem within_lift {x : ZV d} {b : ℕ} (hb : 1 ≤ b) (h : within x b) :
    within (liftI x) b := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [liftI,vec] using hb
  · exact h j
theorem form_linearity (a : RV d) : IsLinearMap ℝ (form a) := by
  constructor
  · intro x y; simp [form,mul_add,Finset.sum_add_distrib]
  · intro t x; simp [form,Finset.mul_sum,mul_left_comm]

theorem hull_in {X : Finset (ZV d)} {v : RV (d+1)}
    (h : ∀ x ∈ X, 0 ≤ value v (intVecToReal x)) :
    ∀ y ∈ hull X, 0 ≤ value v y := by
  intro y hy
  have g : intVecToReal '' (X : Set (ZV d)) ⊆ {u | -v 0 ≤ form (tl v) u} := by
    rintro _ ⟨x,hx,rfl⟩
    have e := h x hx
    rw [aff] at e
    change -v 0 ≤ _
    linarith
  rw [aff]
  exact neg_le_iff_add_nonneg'.mp (convexHull_min g (convex_halfSpace_ge
    (form_linearity (tl v)) (-v 0)) hy)

theorem outside {X : Finset (ZV d)} {y : RV d} (h : y ∉ hull X) :
    ∃ v, (∀ x ∈ X, 0 ≤ value v (intVecToReal x)) ∧ value v y < 0 := by
  obtain ⟨f,b,hb,hp⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((X.finite_toSet.image intVecToReal).isClosed_convexHull ℝ) h
  let c := fun i : Fin d => -f (Pi.single i 1)
  have eq (u : RV d) : value (vec b c) u = b - f u := by
    have e : ∑ i, u i • (Pi.single i 1 : RV d) = u := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    have g := congrArg f e
    rw [map_sum] at g
    simp only [map_smul,smul_eq_mul] at g
    rw [aff,← g]
    simp [vec,tl,form,c,sub_eq_add_neg,mul_comm]
  refine ⟨vec b c,fun x hx => ?_, ?_⟩
  · rw [eq]
    exact sub_nonneg.mpr (hb _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)).le
  · rw [eq]; exact sub_neg.mpr hp
end

section
variable {d : ℕ}
variable {X : Finset (ZV d)} {b : ℕ}

abbrev Index (d b : ℕ) := Fin ((2 * cutoff (d+1) b + 1)^(d+1))
def normal (i : Index d b) := decode (d+1) (cutoff (d+1) b) i
theorem normal_surj (z : ZV (d+1)) (hz : within z (cutoff (d+1) b)) :
    ∃ i : Index d b, normal i = z := by
  let r := cutoff (d+1) b
  let u (j : Fin (d+1)) : Fin (2*r+1) :=
    ⟨(z j + r).toNat, by have e := abs_le.mp (hz j); unfold r; omega⟩
  refine ⟨finFunctionFinEquiv u,?_⟩
  funext j
  simp only [normal,decode,Equiv.symm_apply_apply,u,r]
  have := abs_le.mp (hz j)
  omega

def plain (X : Finset (ZV d)) (v : RV (d+1)) :=
  ∀ x ∈ X, 0 ≤ value v (intVecToReal x)
def good (X : Finset (ZV d)) (i : Index d b) := ∀ x ∈ X, 0 ≤ rate (normal i) x
def marks (X : Finset (ZV d)) (i : Index d b) := X.filter fun x => rate (normal i) x = 0
def test (i : Index d b) (y : RV d) := value (intVecToReal (normal i)) y

theorem good_plain (i : Index d b) :
    good X i ↔ plain X (intVecToReal (normal i)) := by
  simp [good,plain,rate_cast]
theorem test_Z (i : Index d b) (x : ZV d) : test i (intVecToReal x) = (rate (normal i) x : ℝ) :=
  rate_cast _ _
theorem marks_iff {i : Index d b} {x : ZV d} :
    x ∈ marks X i ↔ x ∈ X ∧ test i (intVecToReal x) = 0 := by
  simp [marks,test_Z]

theorem choose_cut (h : fits X b) {v : RV (d+1)} {w : RV (d+1)}
    (hv : plain X v) (hw : form v w < 0) :
    ∃ i : Index d b, good X i ∧ form (intVecToReal (normal i)) w < 0 ∧
      ∀ x ∈ X, value v (intVecToReal x) = 0 → x ∈ marks X i := by
  classical
  let Y := X.filter fun x => value v (intVecToReal x) = 0
  let A := X.image liftI ∪ Y.image (fun x => -liftI x)
  have hA : ∀ a ∈ A, within a b := by
    intro a ha
    rcases Finset.mem_union.mp ha with h₁|h₂
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₁
      exact within_lift h.1 (h.2 _ hx)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₂
      intro j
      rw [Pi.neg_apply,abs_neg]
      exact within_lift h.1 (h.2 _ (Finset.mem_filter.mp hx).1) j
  have neg (u : RV (d+1)) (x : ZV d) :
      form u (intVecToReal (-liftI x)) = -value u (intVecToReal x) := by
    rw [value,← embed_lift]
    simp [form,intVecToReal]
  have sep : separates A w v := by
    refine ⟨?_,hw⟩
    intro a ha
    rcases Finset.mem_union.mp ha with h₁|h₂
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₁
      rw [embed_lift]
      exact hv _ hx
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₂
      rw [neg,(Finset.mem_filter.mp hx).2];simp
  obtain ⟨z,hz,hc⟩ := bounded_separate _ _ h.1 hA _ _ sep
  obtain ⟨i,rfl⟩ := normal_surj z hz
  have pos : plain X (intVecToReal (normal i)) := by
    intro x hx
    have q := hc.1 (liftI x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    rw [embed_lift] at q
    exact q
  refine ⟨i,(good_plain _).mpr pos,hc.2,?_⟩
  intro x hx he
  have hy : x ∈ Y := Finset.mem_filter.mpr ⟨hx,he⟩
  have q := hc.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => -liftI x) hy))
  rw [neg] at q
  exact marks_iff.mpr ⟨hx,le_antisymm (neg_nonneg.mp q) (pos x hx)⟩
end

section
variable {d : ℕ}
variable {X : Finset (ZV d)} {b : ℕ}

def node (X : Finset (ZV d)) (b : ℕ) (x : ZV d) :=
  ∃ i : Index d b, rate (normal i) x < 0 ∧ good (X.erase x) i

theorem node_spec (h : fits X b) (x : ZV d) :
    node X b x ↔ intVecToReal x ∉ hull (X.erase x) := by
  constructor
  · rintro ⟨i,hi,hg⟩ hx
    have e := hull_in ((good_plain _).mp hg) _ hx
    rw [rate_cast] at e
    exact not_le.mpr (show (rate (normal i) x : ℝ) < 0 by exact_mod_cast hi) e
  · intro hn
    obtain ⟨v,hv,hy⟩ := outside hn
    have he : fits (X.erase x) b :=
      ⟨h.1,fun u hu => h.2 u (Finset.mem_of_mem_erase hu)⟩
    obtain ⟨i,hi,hg,_⟩ := choose_cut he (w:=liftR (intVecToReal x)) hv hy
    change value _ _ < _ at hg
    rw [rate_cast] at hg
    exact ⟨i,by exact_mod_cast hg,hi⟩

theorem scalar_sum (a b c : RV d) (u v : ℝ) :
    form a (u • b + v • c) = u * form a b + v * form a c := by
  have h := form_linearity a
  rw [h.map_add,h.map_smul,h.map_smul,smul_eq_mul,smul_eq_mul]

theorem unique_tie {A B : RV d} {r s : ℝ} :
    Convex ℝ {u : RV d | r ≤ form A u ∧ (form A u = r → form B u < s)} := by
  intro u hu v hv a b ha hb he
  change r ≤ _ ∧ _ at hu hv
  change r ≤ _ ∧ _
  rw [scalar_sum,scalar_sum]
  have p := mul_le_mul_of_nonneg_left hu.1 ha
  have q := mul_le_mul_of_nonneg_left hv.1 hb
  constructor
  · nlinarith [congrArg (fun t => t*r) he]
  intro eq
  have l : 0 < a → form A u = r := by
    intro h
    by_contra! e
    have : r < form A u := lt_of_le_of_ne hu.1 (Ne.symm e)
    linarith [mul_lt_mul_of_pos_left this h,congrArg (fun t => t*r) he]
  have g : 0 < b → form A v = r := by
    intro h
    by_contra! e
    have : r < form A v := lt_of_le_of_ne hv.1 (Ne.symm e)
    linarith [mul_lt_mul_of_pos_left this h,congrArg (fun t => t*r) he]
  rcases ha.eq_or_lt with e|e
  · subst a
    simp at he
    subst b
    simpa using hv.2 (g one_pos)
  rcases hb.eq_or_lt with t|t
  · subst b
    simp at he
    subst a
    simpa using hu.2 (l one_pos)
  linarith [mul_lt_mul_of_pos_left (hu.2 (l e)) e, mul_lt_mul_of_pos_left (hv.2 (g t)) t,
    congrArg (fun i => i*s) he]

theorem farther {x y : ZV d} (hne : x ≠ y)
    (h : form (intVecToReal y) (intVecToReal y) ≤ form (intVecToReal x) (intVecToReal x)) :
    form (intVecToReal x) (intVecToReal y) < form (intVecToReal x) (intVecToReal x) := by
  let u := intVecToReal x
  let v := intVecToReal y
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hn : u i - v i ≠ 0 := sub_ne_zero.mpr (by simpa [u,v,intVecToReal])
  have hp : 0 < ∑ j, (u j - v j)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hn⟩
  have he : ∑ j, (u j - v j)^2 = form u u + form v v - 2 * form u v := by
    simp only [form,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  rw [he] at hp
  change form v v ≤ form u u at h
  change form u v < form u u
  linarith
end

section
variable {d : ℕ}
variable {X : Finset (ZV d)} {b : ℕ}

open scoped Classical in
noncomputable def corners (X : Finset (ZV d)) (b : ℕ) := X.filter (node X b)

theorem corners_exact (h : fits X b) :
    hull (corners X b) = hull X ∧
    ∀ x, x ∈ corners X b ↔ x ∈ X ∧ intVecToReal x ∉ hull (X.erase x) := by
  classical
  have he (x) : x ∈ corners X b ↔ x ∈ X ∧ intVecToReal x ∉ hull (X.erase x) := by
    simp only [corners,Finset.mem_filter,node_spec h]
  refine ⟨Set.Subset.antisymm (convexHull_mono (Set.image_mono
    (show (corners X b : Set _) ⊆ (X : Set _) from fun x hx => ((he x).mp hx).1))) ?_,he⟩
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨x,hx,rfl⟩
  by_contra hn
  obtain ⟨v,hv,hx'⟩ := outside hn
  let a (y : ZV d) := form (tl v) (intVecToReal y)
  let r (y : ZV d) := form (intVecToReal y) (intVecToReal y)
  obtain ⟨m,hmx,hm⟩ := Finset.exists_min_image X a ⟨x,hx⟩
  obtain ⟨p,hp,hg⟩ := Finset.exists_max_image (X.filter fun y => a y = a m) r
    ⟨m,Finset.mem_filter.mpr ⟨hmx,rfl⟩⟩
  obtain ⟨hpx,hpm⟩ := Finset.mem_filter.mp hp
  have ep : p ∈ corners X b := by
    refine (he _).mpr ⟨hpx,?_⟩
    let T := {u : RV d | a m ≤ form (tl v) u ∧ (form (tl v) u = a m →
              form (intVecToReal p) u < r p)}
    have st : intVecToReal '' (X.erase p : Set _) ⊆ T := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨hd,hz⟩ := Finset.mem_erase.mp hz
      exact ⟨hm _ hz,fun e => farther hd.symm (hg z (Finset.mem_filter.mpr ⟨hz,e⟩))⟩
    intro eq
    exact lt_irrefl (r p) ((convexHull_min st unique_tie eq).2 hpm)
  have q := hv p ep
  rw [aff] at q hx'
  exact (not_lt_of_ge q) ((add_le_add_right (show a p ≤ a x from hpm.trans_le (hm x hx)) _).trans_lt hx')
end

section
variable {d : ℕ}
variable {X : Finset (ZV d)} {b : ℕ}

def spreads (X : Finset (ZV d)) :=
  X.Nonempty ∧ vectorSpan ℝ (intVecToReal '' (X : Set (ZV d))) = ⊤

theorem flat_zero (h : spreads X) (v : RV (d+1))
    (he : ∀ x ∈ X, value v (intVecToReal x) = 0) (y : RV d) : value v y = 0 := by
  obtain ⟨⟨c,hc⟩,hf⟩ := h
  let L := IsLinearMap.mk' _ (form_linearity (tl v))
  have zero (x : ZV d) (hx : x ∈ X) : v 0 + L (intVecToReal x) = 0 := by
    rw [← show form (tl v) (intVecToReal x) = L _ from rfl,← aff]
    exact he _ hx
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem _ hc)] at hf
  have sub : (⊤ : Submodule ℝ (RV d)) ≤ L.ker := by
    rw [← hf]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    simp only [SetLike.mem_coe,LinearMap.mem_ker,vsub_eq_sub,map_sub]
    linarith [zero x hx,zero c hc]
  have z (t : RV d) : L t = 0 := LinearMap.mem_ker.mp (sub (Submodule.mem_top : t ∈ ⊤))
  rw [aff]
  change v 0 + L y = 0
  linarith [zero c hc,z (intVecToReal c),z y]

def live (X : Finset (ZV d)) (i : Index d b) :=
  good X i ∧ ∃ x ∈ X, 0 < rate (normal i) x
def winner (X : Finset (ZV d)) (i : Index d b) :=
  live X i ∧ ∀ j : Index d b, live X j → marks X i ⊆ marks X j →
    marks X j ⊆ marks X i ∧ i ≤ j

variable {i j : Index d b} {y : RV d}

theorem live_of_cut (hf : spreads X) (h : good X i) (hy : test i y < 0) : live X i := by
  refine ⟨h,?_⟩
  by_contra! he
  have u : ∀ x ∈ X, value (intVecToReal (normal i)) (intVecToReal x) = 0 := by
    intro x hx
    rw [rate_cast,le_antisymm (he x hx) (h x hx),Int.cast_zero]
  exact hy.ne (flat_zero hf _ u y)

theorem enlarge (h : fits X b) (hi : good X i) (hy : test i y < 0)
    (hj : live X j) (hij : marks X i ⊆ marks X j) (hg : 0 ≤ test j y) :
    ∃ k : Index d b, good X k ∧ test k y < 0 ∧ marks X i ⊂ marks X k := by
  have ei (x) (hx : x ∈ X) : 0 ≤ test i (intVecToReal x) := (good_plain _).mp hi _ hx
  obtain ⟨x,hx,hv⟩ := hj.2
  obtain ⟨r,hr,hv',x₀,h₀,hn,ha⟩ := hit X _ (fun x => -test j (intVecToReal x)) ei
    ⟨x,hx,neg_neg_of_pos (by rw [test_Z]; exact_mod_cast hv)⟩
  let v := intVecToReal (normal i) + (-r) • intVecToReal (normal j)
  have ve (t) : value v t = test i t + r * -test j t := by
    unfold test value v
    rw [form_mix]; ring
  have pv : plain X v := fun a h' => (ve _).symm ▸ hv' a h'
  have nw : value v y < 0 := by
    rw [ve]; exact add_neg_of_neg_of_nonpos hy (mul_nonpos_of_nonneg_of_nonpos hr (neg_nonpos.mpr hg))
  obtain ⟨k,hk,hd,he⟩ := choose_cut h (w:=liftR y) pv nw
  refine ⟨k,hk,hd,Finset.ssubset_iff_of_subset ?_ |>.mpr ?_⟩
  · intro t ht
    obtain ⟨u,q⟩ := marks_iff.mp ht
    apply he t u
    rw [ve,q,(marks_iff.mp (hij ht)).2]; ring
  · refine ⟨x₀,he _ h₀ ((ve _).trans ha),?_⟩
    intro e
    rw [(marks_iff.mp (hij e)).2] at hn
    exact (lt_irrefl (0:ℝ)) (by simpa only [neg_zero] using hn)
end

section
variable {d : ℕ}
variable {X : Finset (ZV d)} {b : ℕ}

theorem wall_exists (h : fits X b) (hs : spreads X) {y : RV d} (hy : y ∉ hull X) :
    ∃ i : Index d b, winner X i ∧ test i y < 0 := by
  classical
  obtain ⟨v,hv,hw⟩ := outside hy
  obtain ⟨k,hk,hz,_⟩ := choose_cut h (w:=liftR y) hv hw
  let A := Finset.univ.filter fun i : Index d b => good X i ∧ test i y < 0
  have mem (i) : i ∈ A ↔ good X i ∧ test i y < 0 := by simp [A]
  let c := fun i : Index d b => (marks X i).card
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image A c ⟨k,(mem k).mpr ⟨hk,hz⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (A.filter (fun j => c j = c r)) id
    ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hg,hn⟩ := (mem i).mp hm
  refine ⟨i,⟨live_of_cut hs hg hn,?_⟩,hn⟩
  intro j hj hij
  have hjn : test j y < 0 := by
    by_contra! u
    obtain ⟨s,hs',hsn,hlt⟩ := enlarge h hg hn hj hij u
    have g : c i < c s := Finset.card_lt_card hlt
    rw [he] at g
    exact (not_lt_of_ge (hmax s ((mem _).mpr ⟨hs',hsn⟩))) g
  have jmem := (mem j).mpr ⟨hj.1,hjn⟩
  have eq : c j = c r := le_antisymm (hmax _ jmem) (he ▸ (show c i ≤ c j from Finset.card_le_card hij))
  exact ⟨(Finset.eq_of_subset_of_card_le hij (show c j ≤ c i by rw [eq,he])).symm.subset,
    hmin j (Finset.mem_filter.mpr ⟨jmem,eq⟩)⟩

theorem walls_exact (h : fits X b) (hs : spreads X) (y : RV d) :
    y ∈ hull X ↔ ∀ i : Index d b, winner X i → 0 ≤ test i y := by
  constructor
  · exact fun hy i hi => hull_in ((good_plain i).mp hi.1.1) y hy
  · intro he
    by_contra hn
    obtain ⟨i,hi,hg⟩ := wall_exists h hs hn
    exact not_lt_of_ge (he i hi) hg

theorem distinct_walls {i j : Index d b} (hi : winner X i) (hj : winner X j)
    (he : marks X i ⊆ marks X j) : i = j := by
  have e := hi.2 j hj.1 he
  exact le_antisymm e.2 (hj.2 i hi.1 e.1).2
end

section
variable {d : ℕ}
variable {X : Finset (ZV d)} {b : ℕ}

theorem maximal_face (h : fits X b) {i : Index d b} (hi : winner X i)
    (v : RV (d+1)) (hp : plain X v) (hs : ∃ x ∈ X, 0 < value v (intVecToReal x))
    (hz : ∀ x ∈ marks X i, value v (intVecToReal x) = 0) :
    ∀ x ∈ X, value v (intVecToReal x) = 0 → x ∈ marks X i := by
  obtain ⟨x,hx,ht⟩ := hs
  have e (u : RV (d+1)) :
      form u (-liftR (intVecToReal x)) = -value u (intVecToReal x) := by
    simp [form,value]
  have hv : form v (-liftR (intVecToReal x)) < 0 := by rw [e]; exact neg_neg_of_pos ht
  obtain ⟨j,hj,hn,hm⟩ := choose_cut h hp hv
  rw [e,rate_cast] at hn
  have hj' : live X j := ⟨hj,x,hx,by exact_mod_cast (neg_neg_iff_pos.mp hn)⟩
  have he := hi.2 _ hj' (fun y hy => hm _ (marks_iff.mp hy).1 (hz _ hy))
  exact fun y hy ey => he.1 (hm _ hy ey)

theorem face_touches (h : fits X b) (hs : spreads X) (u : Fin d)
    {i : Index d b} (hi : winner X i) : (marks X i).Nonempty := by
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image X (fun x => x u) hs.1
  let v := vec (-(x u : ℝ)) (Pi.single u (1:ℝ))
  have eq (y : RV d) : value v y = -(x u:ℝ) + y u := by
    rw [aff]
    simp [v,tl,vec,form,Pi.single_apply]
  have pv : plain X v := by
    intro y hy
    rw [eq]; simp only [intVecToReal]; have r : (x u:ℝ) ≤ y u := by exact_mod_cast hm _ hy
    linarith
  have g : ∃ y ∈ X, 0 < value v (intVecToReal y) := by
    by_contra! ht
    have hz := flat_zero hs v (fun y hy => le_antisymm (ht _ hy) (pv _ hy)) (fun _ => (x u:ℝ)+1)
    rw [eq] at hz; linarith
  by_contra hn
  have hr := maximal_face h hi v pv g (fun t ht => False.elim (hn ⟨t,ht⟩))
  exact hn ⟨x,hr _ hx (by rw [eq];simp [intVecToReal])⟩
end

section
variable {d : ℕ}
variable {X : Finset (ZV d)} {b : ℕ}

theorem irredundant (h : fits X b) (hs : spreads X) (u : Fin d)
    {i : Index d b} (hi : winner X i) :
    ∃ y, test i y < 0 ∧ ∀ j : Index d b, winner X j → j ≠ i → 0 < test j y := by
  classical
  let M := marks X i
  let s (j : Index d b) := ∑ x ∈ M, test j (intVecToReal x)
  have ne := Finset.card_pos.mpr (face_touches h hs u hi)
  have si : s i = 0 := Finset.sum_eq_zero (fun _ hx => (marks_iff.mp hx).2)
  obtain ⟨z,hz,hp⟩ := hi.1.2
  let Y := Finset.univ.filter (fun j : Index d b => winner X j ∧ j ≠ i)
  have pos (j) (hj : j ∈ Y) : 0 < s j := by
    obtain ⟨g,e⟩ := (Finset.mem_filter.mp hj).2
    have a (x : ZV d) (hx : x ∈ M) : 0 ≤ test j (intVecToReal x) :=
      (good_plain _).mp g.1.1 _ (marks_iff.mp hx).1
    apply Finset.sum_pos' a
    by_contra! ha
    exact e (distinct_walls hi g (fun t ht => marks_iff.mpr
      ⟨(marks_iff.mp ht).1,le_antisymm (ha t ht) (a t ht)⟩)).symm
  obtain ⟨U,hU⟩ := (Y.finite_toSet.image (fun j => test j (intVecToReal z) / s j)).bddAbove
  let t := max U 1 + 1
  let N := t * (M.card:ℝ) - 1
  have hN : 0 < N := by
    have ht : 1 < t := by unfold t; linarith [le_max_right U (1:ℝ)]
    have hm : (1:ℝ) ≤ M.card := by exact_mod_cast ne
    unfold N; nlinarith
  let y : RV d := fun j => (t * (∑ x ∈ M, (x j : ℝ)) - (z j:ℝ)) / N
  have eq (j : Index d b) : N * test j y = t * s j - test j (intVecToReal z) := by
    let a := intVecToReal (normal j)
    have coord (k : Fin (d+1)) :
        N * liftR y k = t * (∑ x ∈ M, liftR (intVecToReal x) k) - liftR (intVecToReal z) k := by
      refine Fin.cases ?_ (fun l => ?_) k
      · simp [liftR,vec,N]
      · simp only [liftR,vec,Fin.cons_succ,y,intVecToReal]
        field_simp
    simp only [test,value,form,s,Finset.mul_sum]
    rw [Finset.sum_comm (s:=M),← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_left_comm,coord,mul_sub,mul_left_comm,Finset.mul_sum,Finset.mul_sum]
  refine ⟨y,?_,?_⟩
  · have e := eq i
    rw [si,test_Z] at e
    have ht : (0:ℝ) < rate (normal i) z := by exact_mod_cast hp
    exact neg_of_mul_neg_right (by linarith : N * test i y < 0) hN.le
  · intro j hj hn
    have hj' : j ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hn⟩
    have hs' : test j (intVecToReal z) / s j ≤ U :=
      hU (Set.mem_image_of_mem (fun i => test i (intVecToReal z) / s i) hj')
    have g := (div_lt_iff₀ (pos j hj')).mp
      (lt_of_le_of_lt hs' (by unfold t; linarith [le_max_left U (1:ℝ)]) : test j (intVecToReal z)/s j < t)
    exact pos_of_mul_pos_right (by rw [eq]; linarith : 0 < N * test j y) hN.le
end

section
variable {I : Type} {n : I → ℕ} {x : I → W} {d : ℕ}

noncomputable def bit (P : Prop) : Bool := by classical exact decide P
@[simp] theorem bit_iff {P : Prop} : bit P = true ↔ P := by unfold bit; simp
def Answers (n : I → ℕ) (x : I → W) (p : I → Prop) := Fast n x fun i => W.flag (bit (p i))

namespace Answers
variable {p q : I → Prop} {u v : I → ℤ}
theorem ofTest {f : I → Bool} (h : Fast n x (fun i => .flag (f i)))
    (e : ∀ i, f i = true ↔ p i) : Answers n x p :=
  h.eq fun i => congrArg W.flag (Bool.eq_iff_iff.mpr ((e i).trans bit_iff.symm))
theorem iffOf (h : Answers n x p) (e : ∀ i, p i ↔ q i) : Answers n x q :=
  ofTest h fun i => bit_iff.trans (e i)
theorem neg (h : Answers n x p) : Answers n x fun i => ¬p i :=
  ofTest (Fast.not h) fun i => by simp [← Bool.not_eq_true]
theorem both (h : Answers n x p) (g : Answers n x q) : Answers n x fun i => p i ∧ q i :=
  ofTest (Fast.and h g) fun i => by simp
theorem imp (h : Answers n x p) (g : Answers n x q) : Answers n x fun i => p i → q i :=
  (h.both g.neg).neg.iffOf (fun _ => by tauto)
theorem leZ (h : Fast n x (fun i => .num (u i))) (g : Fast n x (fun i => .num (v i))) :
    Answers n x (fun i => u i ≤ v i) := ofTest (h.zle g) fun _ => decide_eq_true_eq.to_iff
theorem ltZ (h : Fast n x (fun i => .num (u i))) (g : Fast n x (fun i => .num (v i))) :
    Answers n x (fun i => u i < v i) := ofTest (h.zlt g) fun _ => decide_eq_true_eq.to_iff
theorem eqZ (h : Fast n x (fun i => .num (u i))) (g : Fast n x (fun i => .num (v i))) :
    Answers n x (fun i => u i = v i) := ofTest (h.zeq g) fun _ => decide_eq_true_eq.to_iff
variable {a : I → ℕ}
theorem forallF (f : ∀ i, Fin (a i) → Prop) (h : Fast n x (fun i => .nat (a i)))
    (e : ∀ {J : Type} (π : J → I) (z : J → W) (j : ∀ t, Fin (a (π t))),
      Fast (fun t => n (π t)) z (fun t => x (π t)) →
      Fast (fun t => n (π t)) z (fun t => .nat (j t).val) →
      Answers (fun t => n (π t)) z (fun t => f (π t) (j t))) :
    Answers n x (fun i => ∀ j, f i j) :=
  ofTest (h.allFin (fun i j => bit (f i j)) @e) fun _ => by simp
theorem existsF (f : ∀ i, Fin (a i) → Prop) (h : Fast n x (fun i => .nat (a i)))
    (e : ∀ {J : Type} (π : J → I) (z : J → W) (j : ∀ t, Fin (a (π t))),
      Fast (fun t => n (π t)) z (fun t => x (π t)) →
      Fast (fun t => n (π t)) z (fun t => .nat (j t).val) →
      Answers (fun t => n (π t)) z (fun t => f (π t) (j t))) :
    Answers n x (fun i => ∃ j, f i j) :=
  (forallF (fun i j => ¬f i j) h (fun π z j hx hj => (e π z j hx hj).neg)).neg.iffOf
    (fun i => by simp)
end Answers
end

section
variable {I : Type} {n : I → ℕ} {x : I → W} {d : ℕ}

variable {u v : I → ZV d} {b : I → ℕ}

def ReadVec (n : I → ℕ) (x : I → W) (u : I → ZV d) :=
  Fast n x (fun i => pointWord (u i))
def ReadList (n : I → ℕ) (x : I → W) (l : I → List (ZV d)) :=
  Fast n x (fun i => W.list ((l i).map pointWord))
theorem readBounded (h : Fast n x (fun i => .nat (b i))) (d : ℕ) :
    Fast n x (fun i => .nat (cutoff d (b i))) := by
  induction d generalizing b with
  | zero => exact (h.konst (.nat 1)).eq (fun _ => by rw [cutoff])
  | succ d ih =>
    have k := ih ((h.konst (.nat 2)).times (h.npow 3))
    exact ((h.konst (.nat 1)).plus (((h.konst (.nat (d+1))).times
      (h.npow 2)).times k)).eq fun _ => by rw [cutoff]

def optionsN (d b : ℕ) := (2*cutoff (d+1) b + 1)^(d+1)
theorem readChoices (h : Fast n x (fun i => .nat (b i))) (d : ℕ) :
    Fast n x (fun i => .nat (optionsN d (b i))) :=
  (((h.konst (.nat 2)).times (readBounded h (d+1))).inc 1).npow _
theorem readNormal (j : ∀ t, Index d (b t))
    (h : Fast n x (fun i => .nat (b i))) (hj : Fast n x (fun t => .nat (j t).val)) :
    ReadVec n x (fun i => normal (j i)) :=
  Fast.tuple _ (readDigit j (readBounded h _) hj) h.cap_in

theorem ReadVec.through {J : Type} {z : J → W}
    (h : ReadVec n x u) (π : J → I) (hx : Fast (fun t => n (π t)) z (fun t => x (π t))) :
    ReadVec (fun t => n (π t)) z (fun t => u (π t)) := hx.thenDo (Fast.subst h π)

theorem ReadVec.atIndex (h : ReadVec n x u) (j : I → Fin d)
    (hj : Fast n x (fun t => .nat (j t).val)) :
    Fast n x (fun t => .num (u t (j t))) :=
  (Fast.item h hj).eq fun t => look_ofFn _ (j t).isLt

theorem ReadVec.coord (h : ReadVec n x u) (j : Fin d) :
    Fast n x (fun t => .num (u t j)) :=
  h.atIndex _ (Fast.konst h (.nat j.val))

theorem ReadVec.equal (h : ReadVec n x u) (g : ReadVec n x v) :
    Answers n x (fun t => u t = v t) := by
  suffices w : Answers n x (fun t => ∀ j : Fin d, u t j = v t j) from
    w.iffOf fun _ => funext_iff.symm
  refine Answers.forallF (fun t j => u t j = v t j) (Fast.konst h (.nat d)) ?_
  intro J π z j hx hj
  exact Answers.eqZ ((h.through π hx).atIndex j hj) ((g.through π hx).atIndex j hj)

theorem readSumZ (f : I → Fin d → ℤ) (h : ∀ j, Fast n x (fun i => .num (f i j)))
    (hc : Poly n (fun i => (x i).sz)) : Fast n x (fun i => .num (∑ j, f i j)) := by
  induction d with
  | zero => exact ((Fast.input hc).konst (.num 0)).eq fun _ => by simp
  | succ d ih =>
    exact ((h 0).zadd (ih (fun i j => f i j.succ) (fun j => h j.succ))).eq
      (fun i => by rw [Fin.sum_univ_succ])

theorem ReadVec.rateF {q : I → ZV (d+1)} (g : ReadVec n x q) (h : ReadVec n x u) :
    Fast n x (fun i => .num (rate (q i) (u i))) := by
  refine readSumZ (fun i j => q i j * liftI (u i) j) ?_ (Fast.cap_in h)
  intro j
  refine (g.coord j).zmul ?_
  refine Fin.cases ?_ (fun l => ?_) j
  · exact Fast.konst h (.num 1)
  · exact h.coord l
end

section
variable {I : Type} {n : I → ℕ} {x : I → W} {d : ℕ}
variable {l : I → List (ZV d)} {b : I → ℕ}

namespace ReadList

theorem through {J : Type} {z : J → W}
    (h : ReadList n x l) (π : J → I) (hx : Fast (fun t => n (π t)) z (fun t => x (π t))) :
    ReadList (fun t => n (π t)) z (fun t => l (π t)) := hx.thenDo (Fast.subst h π)
theorem length (h : ReadList n x l) :
    Fast n x (fun i => .nat (l i).length) :=
  (Fast.len h).eq fun _ => by rw [W.list_len,List.length_map]
theorem atIndex (h : ReadList n x l) (j : ∀ t, Fin (l t).length)
    (hj : Fast n x (fun t => .nat (j t).val)) :
    ReadVec n x (fun t => (l t).get (j t)) := by
  refine (Fast.item h hj).eq fun i => ?_
  rw [W.list_look,List.getElem?_map,List.getElem?_eq_getElem (j i).isLt]
  rfl
theorem all_pts (f : I → ZV d → Prop) (h : ReadList n x l)
    (e : ∀ {J : Type} (π : J → I) (z : J → W) (u : J → ZV d),
      Fast (fun t => n (π t)) z (fun t => x (π t)) →
      ReadVec (fun t => n (π t)) z u →
      Answers (fun t => n (π t)) z (fun t => f (π t) (u t))) :
    Answers n x (fun i => ∀ u ∈ (l i).toFinset, f i u) := by
  refine (Answers.forallF (fun i j => f i ((l i).get j)) h.length
    (fun π z j hx hj => e π z _ hx ((h.through π hx).atIndex j hj))).iffOf ?_
  intro i
  simp only [List.mem_toFinset,List.mem_iff_get]
  constructor
  · rintro g _ ⟨j,rfl⟩; exact g j
  · exact fun g j => g _ ⟨j,rfl⟩
theorem liveF (h : ReadList n x l) {j : ∀ t, Index d (b t)}
    (hj : ReadVec n x (fun t => normal (j t))) :
    Answers n x (fun t => live (l t).toFinset (j t)) := by
  let r (t) (u) := rate (normal (j t)) u
  have u := h.all_pts (fun i p => 0 ≤ r i p)
    (fun π _ _ hx hp => Answers.leZ (hx.konst (.num 0)) ((hj.through π hx).rateF hp))
  have v := h.all_pts (fun i p => r i p ≤ 0)
    (fun π _ _ hx hp => Answers.leZ ((hj.through π hx).rateF hp) (hx.konst (.num 0)))
  exact (u.both v.neg).iffOf fun i => by simp [live,good,r]

theorem submarks (h : ReadList n x l) {i j : ∀ t, Index d (b t)}
    (hi : ReadVec n x (fun t => normal (i t))) (hj : ReadVec n x (fun t => normal (j t))) :
    Answers n x (fun t => marks (l t).toFinset (i t) ⊆ marks (l t).toFinset (j t)) := by
  refine (h.all_pts (fun t p => rate (normal (i t)) p = 0 → rate (normal (j t)) p = 0)
    (fun π _ _ hx hp =>
      (Answers.eqZ ((hi.through π hx).rateF hp) (hx.konst (.num 0))).imp
        (Answers.eqZ ((hj.through π hx).rateF hp) (hx.konst (.num 0))))).iffOf ?_
  intro t
  simp only [marks,Finset.subset_iff,Finset.mem_filter]
  exact ⟨fun g _ u => ⟨u.1,g _ u.1 u.2⟩,fun g x u e => (@g x ⟨u,e⟩).2⟩
end ReadList
end

section
variable {I : Type} {n : I → ℕ} {x : I → W} {d : ℕ}
variable {l : I → List (ZV d)} {b : I → ℕ}

theorem ReadList.winnerF (h : ReadList n x l) (hb : Fast n x (fun t => .nat (b t)))
    (i : ∀ t, Index d (b t)) (hi : Fast n x (fun t => .nat (i t).val)) :
    Answers n x (fun t => winner (l t).toFinset (i t)) := by
  have u := readNormal i hb hi
  apply (h.liveF u).both
  refine Answers.forallF _ (readChoices hb d) ?_
  intro J π z j hx hj
  have v := h.through π hx
  have k := u.through π hx
  have r := readNormal (d:=d) (b:=fun t => b (π t)) j (hx.thenDo (hb.subst π)) hj
  have f := (hx.thenDo (hi.subst π)).leN hj
  exact (v.liveF r).imp ((v.submarks k r).imp
    ((v.submarks r k).both (Answers.ofTest f (fun _ => by simp only [decide_eq_true_eq]; rfl))))

theorem ReadList.nodeF {u : I → ZV d} (h : ReadList n x l)
    (hb : Fast n x (fun t => .nat (b t))) (hu : ReadVec n x u) :
    Answers n x (fun t => node (l t).toFinset (b t) (u t)) := by
  refine Answers.existsF _ (readChoices hb d) ?_
  intro J π z j hx hj
  have v := h.through π hx
  have k := hu.through π hx
  have r := readNormal (d:=d) (b:=fun t => b (π t)) j (hx.thenDo (hb.subst π)) hj
  apply (Answers.ltZ (r.rateF k) (hx.konst (.num 0))).both
  refine (v.all_pts (fun t p => p ≠ u (π t) → 0 ≤ rate (normal (j t)) p) ?_).iffOf ?_
  · intro K ρ _ p hy hp
    exact (hp.equal (k.through ρ hy)).neg.imp (Answers.leZ (hy.konst (.num 0)) ((r.through ρ hy).rateF hp))
  · intro t
    simp only [good,Finset.mem_erase]
    exact ⟨fun e y h => e y h.2 h.1, fun e y h g => e y ⟨g,h⟩⟩

noncomputable def indices (X : Finset (ZV d)) (b : ℕ) :=
  (List.ofFn (fun i : Index d b => i)).filter (fun i => bit (winner X i))
noncomputable def walls (X : Finset (ZV d)) (b : ℕ) :=
  (indices X b).map normal
noncomputable def vertices (l : List (ZV d)) (b : ℕ) :=
  l.filter fun x => bit (node l.toFinset b x)

theorem ReadList.toV (h : ReadList n x l) (hb : Fast n x (fun t => .nat (b t))) :
    ReadList n x (fun t => vertices (l t) (b t)) := by
  refine (h.length.filtered (fun t j => (l t).get j) pointWord
    (fun t p => bit (node (l t).toFinset (b t) p)) ?_).eq ?_
  · intro J π _ j hx hj
    have v := h.through π hx
    have p := v.atIndex j hj
    exact ⟨p,v.nodeF (hx.thenDo (hb.subst π)) p⟩
  · intro t
    rw [List.ofFn_get]; rfl
end

section
variable {I : Type} {n : I → ℕ} {x : I → W} {d : ℕ}
variable {l : I → List (ZV d)} {b : I → ℕ}

theorem ReadList.toH (h : ReadList n x l) (hb : Fast n x (fun t => .nat (b t))) :
    ReadList n x (fun t => walls (l t).toFinset (b t)) := by
  unfold ReadList
  let D := Σ b, Index d b
  let tag (r : ℕ) := fun i : Index d r => (⟨r,i⟩ : D)
  refine ((readChoices hb d).filtered (fun t => tag (b t))
    (fun j : D => pointWord (normal j.2))
    (fun t (j : D) => bit (winner (l t).toFinset j.2)) ?_).eq ?_
  · intro J π _ j hx hj
    have v := h.through π hx
    have r := hx.thenDo (hb.subst π)
    exact ⟨readNormal (d:=d) j r hj,v.winnerF r j hj⟩
  · intro t
    have e : List.ofFn (tag (b t)) =
        (List.ofFn (fun i : Index d (b t) => i)).map (tag (b t)) := by
      rw [List.map_ofFn]; rfl
    rw [e,List.filter_map,List.map_map]
    simp only [walls,List.map_map]
    rfl

theorem mem_wall {X : Finset (ZV d)} {m : ℕ} (v : ZV (d+1)) :
    v ∈ walls X m ↔ ∃ i : Index d m, winner X i ∧ normal i = v := by
  simp [walls,indices,List.mem_ofFn]

def CorrectV (X : Finset (ZV d)) (V : List (ZV d)) : Prop :=
  V.Nodup ∧ hull V.toFinset = hull X ∧
  ∀ v, v ∈ V ↔ v ∈ X ∧ intVecToReal v ∉ hull (X.erase v)

def CorrectH (X : Finset (ZV d)) (H : List (ZV (d+1))) : Prop :=
  H.Nodup ∧ (∀ y, y ∈ hull X ↔ ∀ v ∈ H, 0 ≤ value (intVecToReal v) y) ∧
  ∀ v ∈ H, ∃ y, value (intVecToReal v) y < 0 ∧
    ∀ w ∈ H, w ≠ v → 0 < value (intVecToReal w) y

theorem correctV {L : List (ZV d)} {r : ℕ} (g : L.Nodup) (h : fits L.toFinset r) :
    CorrectV L.toFinset (vertices L r) := by
  obtain ⟨e,f⟩ := corners_exact h
  have he : (vertices L r).toFinset = corners L.toFinset r := by
    ext x; simp [vertices,corners]
  exact ⟨List.Nodup.filter _ g,he.symm ▸ e, fun v => by rw [← List.mem_toFinset,he];exact f v⟩

theorem correctH {X : Finset (ZV d)} {r : ℕ} (h : fits X r) (s : spreads X) (u : Fin d) :
    CorrectH X (walls X r) := by
  refine ⟨?_,?_,?_⟩
  · apply List.Nodup.map_on _ (List.Nodup.filter _ (List.nodup_ofFn.mpr (fun _ _ h => h)))
    intro i hi j hj e
    have v := bit_iff.mp (List.mem_filter.mp hi).2
    have w := bit_iff.mp (List.mem_filter.mp hj).2
    apply distinct_walls v w
    simp only [marks,e]; exact Finset.Subset.refl _
  · intro y
    rw [walls_exact h s]
    constructor
    · intro a v hv
      obtain ⟨i,hi,rfl⟩ := (mem_wall _).mp hv
      exact a i hi
    · exact fun a i hi => a (normal i) ((mem_wall _).mpr ⟨i,hi,rfl⟩)
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := (mem_wall _).mp hv
    obtain ⟨y,hy,hg⟩ := irredundant h s u hi
    refine ⟨y,hy,?_⟩
    intro w hw he
    obtain ⟨j,hj,rfl⟩ := (mem_wall _).mp hw
    exact hg j hj (fun e => he (congrArg normal e))
end

section

def sizeOfBox (k : ℕ) (p : Problem) := lim p k + 1
noncomputable def outputV (k : ℕ) (p : Problem) :=
  vertices (compile k p).points (sizeOfBox k p)
noncomputable def outputH (k : ℕ) (p : Problem) :=
  walls (compile k p).points.toFinset (sizeOfBox k p)

theorem box_fits (k : ℕ) (p : Problem) :
    fits (compile k p).points.toFinset (sizeOfBox k p) := by
  refine ⟨Nat.succ_pos _,?_⟩
  intro x hx j
  have he : x ∈ searchList (fieldGrid p) k := List.mem_toFinset.mp hx
  have hg := lift_box _ k x (((search_spec _ _).2.2 x).mp he) j
  unfold sizeOfBox lim
  push_cast
  omega

theorem describe (k : ℕ) (p : Problem) :
    CorrectV (compile k p).points.toFinset (outputV k p) ∧
    CorrectH (compile k p).points.toFinset (outputH k p) := by
  have h := (compile_spec k p).1
  obtain ⟨c,hc,_⟩ := h.2.2.2.2.1
  have e : ((compile k p).points.toFinset : Set _) = (compile k p).domain := by
    ext; simp [Instance.domain]
  exact ⟨correctV h.1 (box_fits k p),correctH (box_fits k p)
    ⟨⟨c,List.mem_toFinset.mpr hc⟩,by rw [e]; exact h.2.2.1⟩ ⟨0,by omega⟩⟩

def packet {d : ℕ} (m : ℕ) (l : List (ZV d)) := W.pair (.nat m) (.list (l.map pointWord))

theorem all_times (k : ℕ) :
    Fast Problem.size Problem.word (fun p => packet (compile k p).limit (outputV k p)) ∧
    Fast Problem.size Problem.word (fun p => packet (compile k p).limit (outputH k p)) := by
  have hx : ReadList Problem.size Problem.word (fun p => (compile k p).points) := writePoints k
  have hg := (masterView.limN k).inc 1
  have ht := masterView.limit k
  exact ⟨ht.pair (hx.toV hg),ht.pair (hx.toH hg)⟩

/-- Each output has its own deterministic fixed program. The decision
    threshold is included in each encoding. No routing advice is used. -/
def Strong (k : ℕ) : Prop :=
  ∀ L, InNP L → ∃ (a : Bits → Instance k)
      (V : Bits → List (ZV (3+k))) (H : Bits → List (ZV (3+k+1))),
    Solves L a ∧
    (∀ s, CorrectV (a s).points.toFinset (V s) ∧ CorrectH (a s).points.toFinset (H s)) ∧
    Fast List.length inbox (fun s => (a s).word) ∧
    Fast List.length inbox (fun s => packet (a s).limit (V s)) ∧
    Fast List.length inbox (fun s => packet (a s).limit (H s))

theorem strong_all (k : ℕ) : Strong k := by
  rintro L ⟨f,hf,hl⟩
  refine ⟨fun s => compile k (f.fill s),fun s => outputV k (f.fill s),
    fun s => outputH k (f.fill s),?_,fun s => describe k (f.fill s),?_⟩
  · intro s
    obtain ⟨hp,_,hr,hq⟩ := compile_spec k (f.fill s)
    obtain ⟨he,h,u⟩ := Instance.optimum hp
    have q := (hl s).trans (f.fill_spec s).symm
    exact ⟨hp,he,q.trans (hr.trans h),q.trans (hq.trans u)⟩
  · have g := Family.fill_time hf
    have e := g.cap.le (fun s => code_lower (f.fill s))
    exact ⟨g.thenDo (((writeInstance k).subst f.fill).rebase e),
      g.thenDo (((all_times k).1.subst f.fill).rebase e),
      g.thenDo (((all_times k).2.subst f.fill).rebase e)⟩

theorem journal_question20 : Strong 0 := strong_all 0
end

end AuditQ20.Representation



#print axioms AuditQ20.Ports.checked
#print axioms AuditQ20.Ports.packing
#print axioms AuditQ20.Ports.forced_toll
#print axioms AuditQ20.Ports.available
#print axioms AuditQ20.Ports.mem_slice
#print axioms AuditQ20.Ports.charge
#print axioms AuditQ20.Ports.internal
#print axioms AuditQ20.Ports.exact_menu
#print axioms AuditQ20.Ports.exact_lattice
#print axioms AuditQ20.Ports.midpoint
#print axioms AuditQ20.Ports.only_mid
#print axioms AuditQ20.Ports.off_ink
#print axioms AuditQ20.Ports.blank_rule
#print axioms AuditQ20.Ports.of_network
#print axioms AuditQ20.Ports.to_network
#print axioms AuditQ20.Ports.pad_network
#print axioms AuditQ20.Ports.network_iff
#print axioms AuditQ20.Ports.sample_len
#print axioms AuditQ20.Ports.sample_at
#print axioms AuditQ20.Ports.samples_none
#print axioms AuditQ20.Ports.Row.lengths
#print axioms AuditQ20.Ports.of_row
#print axioms AuditQ20.Ports.mk_row
#print axioms AuditQ20.Ports.of_run
#print axioms AuditQ20.Ports.mk_run
#print axioms AuditQ20.Ports.panel_iff
#print axioms AuditQ20.Ports.vertical
#print axioms AuditQ20.Ports.horizontal
#print axioms AuditQ20.Ports.fanning
#print axioms AuditQ20.Ports.joining
#print axioms AuditQ20.Ports.seed
#print axioms AuditQ20.Ports.checkBit
#print axioms AuditQ20.Ports.gap.refl
#print axioms AuditQ20.Ports.gap.trans
#print axioms AuditQ20.Ports.fades.refl
#print axioms AuditQ20.Ports.fades.trans
#print axioms AuditQ20.Ports.fades.append
#print axioms AuditQ20.Ports.Rule.raise
#print axioms AuditQ20.Ports.Row.raise
#print axioms AuditQ20.Ports.Run.raise
#print axioms AuditQ20.Ports.Run.append
#print axioms AuditQ20.Ports.Run.split
#print axioms AuditQ20.Ports.Row.append
#print axioms AuditQ20.Ports.Row.split
#print axioms AuditQ20.Ports.idle_succ
#print axioms AuditQ20.Ports.idle_end
#print axioms AuditQ20.Ports.fill_row
#print axioms AuditQ20.Ports.fill_out
#print axioms AuditQ20.Ports.pass_row
#print axioms AuditQ20.Ports.pass_out
#print axioms AuditQ20.Ports.left_run
#print axioms AuditQ20.Ports.left_out
#print axioms AuditQ20.Ports.right_run
#print axioms AuditQ20.Ports.right_out
#print axioms AuditQ20.Ports.stretch_pass
#print axioms AuditQ20.Ports.stretch_out
#print axioms AuditQ20.Ports.stretch_run
#print axioms AuditQ20.Ports.stretch_inv
#print axioms AuditQ20.Ports.shifts.withLeft
#print axioms AuditQ20.Ports.toRight
#print axioms AuditQ20.Ports.toLeft
#print axioms AuditQ20.Ports.Plan.sizes
#print axioms AuditQ20.Ports.Plan.height
#print axioms AuditQ20.Ports.Plan.stretched
#print axioms AuditQ20.Ports.Plan.flat
#print axioms AuditQ20.Ports.port_one
#print axioms AuditQ20.Ports.port_zero
#print axioms AuditQ20.Ports.port_last
#print axioms AuditQ20.Ports.port_first
#print axioms AuditQ20.Ports.port_length
#print axioms AuditQ20.Ports.port_erase
#print axioms AuditQ20.Ports.pair_run
#print axioms AuditQ20.Ports.pair_inv
#print axioms AuditQ20.Ports.shifts.pre
#print axioms AuditQ20.Ports.tail_row
#print axioms AuditQ20.Ports.Plan.length_out
#print axioms AuditQ20.Ports.Plan.right_draw
#print axioms AuditQ20.Ports.Plan.left_draw
#print axioms AuditQ20.Ports.Plan.complete
#print axioms AuditQ20.Ports.Plan.sound
#print axioms AuditQ20.Ports.Plan.network
#print axioms AuditQ20.Ports.Plan.to_lattice
#print axioms AuditQ20.Ports.Plan.do_left
#print axioms AuditQ20.Ports.Plan.do_right
#print axioms AuditQ20.Ports.Plan.do_seq
#print axioms AuditQ20.Ports.Plan.do_copy
#print axioms AuditQ20.Ports.Plan.do_merge
#print axioms AuditQ20.Ports.Plan.do_init
#print axioms AuditQ20.Ports.Plan.do_test
#print axioms AuditQ20.Ports.Plan.rt1
#print axioms AuditQ20.Ports.Plan.rt2
#print axioms AuditQ20.Ports.Plan.rt3
#print axioms AuditQ20.Ports.Plan.rt4
#print axioms AuditQ20.Ports.Plan.rt5
#print axioms AuditQ20.Ports.Plan.rt6
#print axioms AuditQ20.Ports.Plan.rt7
#print axioms AuditQ20.Ports.Plan.do_flip
#print axioms AuditQ20.Ports.Plan.do_dup
#print axioms AuditQ20.Ports.Plan.do_widen
#print axioms AuditQ20.Ports.Plan.do_pick
#print axioms AuditQ20.Ports.Plan.do_endcaps
#print axioms AuditQ20.Ports.Plan.do_widen_rev
#print axioms AuditQ20.Ports.Plan.do_NAND
#print axioms AuditQ20.Ports.Plan.rt8
#print axioms AuditQ20.Ports.Plan.nand_exact
#print axioms AuditQ20.Ports.Plan.do_parity
#print axioms AuditQ20.Ports.Plan.do_first
#print axioms AuditQ20.Ports.Plan.do_last
#print axioms AuditQ20.Ports.Plan.do_cross
#print axioms AuditQ20.Ports.Plan.re_act
#print axioms AuditQ20.Ports.Plan.re_cost
#print axioms AuditQ20.Ports.Plan.trailing_cost
#print axioms AuditQ20.Ports.Plan.trailing_act
#print axioms AuditQ20.Ports.Plan.do_discard
#print axioms AuditQ20.Ports.Plan.do_requireBit
#print axioms AuditQ20.Ports.Plan.wires_eq
#print axioms AuditQ20.Ports.Plan.length_code
#print axioms AuditQ20.Ports.Plan.pull_head
#print axioms AuditQ20.Ports.Plan.pull_next
#print axioms AuditQ20.Ports.Plan.pull_act
#print axioms AuditQ20.Ports.Plan.drain_act
#print axioms AuditQ20.Ports.Plan.pin_action
#print axioms AuditQ20.Ports.Plan.prepare_action
#print axioms AuditQ20.Ports.Gates.builds
#print axioms AuditQ20.Ports.Gates.close_iff
#print axioms AuditQ20.Ports.Plan.costs
#print axioms AuditQ20.Ports.Plan.pull_cost
#print axioms AuditQ20.Ports.Plan.drain_cost
#print axioms AuditQ20.Ports.Plan.prepare_cost
#print axioms AuditQ20.Ports.Gates.build_cost
#print axioms AuditQ20.Ports.Gates.close_cost
#print axioms AuditQ20.Ports.produce_proper
#print axioms AuditQ20.Ports.reduction
#print axioms AuditQ20.Ports.total_bound
#print axioms AuditQ20.Ports.extent_bound
#print axioms AuditQ20.Ports.bounded_radius
#print axioms AuditQ20.Ports.produce_small
#print axioms AuditQ20.Ports.explicit_size
#print axioms AuditQ20.Machine.Cap.mono
#print axioms AuditQ20.Machine.iterate_cap
#print axioms AuditQ20.Machine.W.int_le
#print axioms AuditQ20.Machine.W.pos
#print axioms AuditQ20.Machine.W.ll
#print axioms AuditQ20.Machine.W.rr
#print axioms AuditQ20.Machine.W.len
#print axioms AuditQ20.Machine.W.app
#print axioms AuditQ20.Machine.W.lookup
#print axioms AuditQ20.Machine.W.list_append
#print axioms AuditQ20.Machine.W.list_len
#print axioms AuditQ20.Machine.W.list_look
#print axioms AuditQ20.Machine.Exec.cost
#print axioms AuditQ20.Machine.Exec.input
#print axioms AuditQ20.Machine.Exec.output
#print axioms AuditQ20.Machine.Cap.compose
#print axioms AuditQ20.Machine.Poly.base
#print axioms AuditQ20.Machine.Poly.con
#print axioms AuditQ20.Machine.Poly.le
#print axioms AuditQ20.Machine.Poly.add
#print axioms AuditQ20.Machine.Poly.mul
#print axioms AuditQ20.Machine.Poly.pow
#print axioms AuditQ20.Machine.Poly.subst
#print axioms AuditQ20.Machine.Fast.cap_in
#print axioms AuditQ20.Machine.Fast.cap
#print axioms AuditQ20.Machine.Fast.subst
#print axioms AuditQ20.Machine.Fast.eq
#print axioms AuditQ20.Machine.Fast.rebase
#print axioms AuditQ20.Machine.Fast.thenDo
#print axioms AuditQ20.Machine.Fast.pair
#print axioms AuditQ20.Machine.W.flag_size
#print axioms AuditQ20.Machine.W.nat_size
#print axioms AuditQ20.Machine.Op.bound
#print axioms AuditQ20.Machine.Fast.prim
#print axioms AuditQ20.Machine.Fast.use
#print axioms AuditQ20.Machine.Fast.input
#print axioms AuditQ20.Machine.Fast.konst
#print axioms AuditQ20.Machine.Fast.L
#print axioms AuditQ20.Machine.Fast.R
#print axioms AuditQ20.Machine.Fast.branch
#print axioms AuditQ20.Machine.Fast.tree
#print axioms AuditQ20.Machine.Fast.congIn
#print axioms AuditQ20.Machine.Fast.useAt
#print axioms AuditQ20.Machine.Fast.cond
#print axioms AuditQ20.Machine.Fast.not
#print axioms AuditQ20.Machine.Fast.and
#print axioms AuditQ20.Machine.Fast.isLeaf
#print axioms AuditQ20.Machine.Fast.cat
#print axioms AuditQ20.Machine.Fast.len
#print axioms AuditQ20.Machine.Fast.item
#print axioms AuditQ20.Machine.Fast.numCap
#print axioms AuditQ20.Machine.Fast.plus
#print axioms AuditQ20.Machine.Fast.times
#print axioms AuditQ20.Machine.Fast.lt
#print axioms AuditQ20.Machine.Fast.same
#print axioms AuditQ20.Machine.Fast.minus
#print axioms AuditQ20.Machine.Fast.inc
#print axioms AuditQ20.Machine.Fast.dec
#print axioms AuditQ20.Machine.Fast.singleton
#print axioms AuditQ20.Machine.Fast.double
#print axioms AuditQ20.Machine.W.pair_sz
#print axioms AuditQ20.Machine.Poly.pair
#print axioms AuditQ20.Machine.Poly.val
#print axioms AuditQ20.Machine.Poly.nat
#print axioms AuditQ20.Machine.Poly.childList
#print axioms AuditQ20.Machine.Fast.fold
#print axioms AuditQ20.Machine.Fast.split
#print axioms AuditQ20.Machine.Fast.loop
#print axioms AuditQ20.Machine.W.list_max
#print axioms AuditQ20.Machine.Fast.tab
#print axioms AuditQ20.Machine.Fast.from_entries
#print axioms AuditQ20.Machine.Fast.replicate
#print axioms AuditQ20.Machine.Fast.map
#print axioms AuditQ20.Machine.Exec.unique
#print axioms AuditQ20.Machine.Fast.flag_and
#print axioms AuditQ20.Machine.Fast.sumFin
#print axioms AuditQ20.Machine.Fast.allFin
#print axioms AuditQ20.Machine.Fast.ringZ
#print axioms AuditQ20.Machine.Fast.zadd
#print axioms AuditQ20.Machine.Fast.zsub
#print axioms AuditQ20.Machine.Fast.zmul
#print axioms AuditQ20.Machine.Fast.zdiv
#print axioms AuditQ20.Machine.Fast.zmod
#print axioms AuditQ20.Machine.Fast.zlt
#print axioms AuditQ20.Machine.Fast.zeq
#print axioms AuditQ20.Machine.Fast.zle
#print axioms AuditQ20.Machine.Fast.leN
#print axioms AuditQ20.Machine.Fast.znat
#print axioms AuditQ20.Machine.Fast.ndiv
#print axioms AuditQ20.Machine.Fast.nmod
#print axioms AuditQ20.Machine.Fast.nmin
#print axioms AuditQ20.Machine.Fast.nmax
#print axioms AuditQ20.Machine.Fast.npow
#print axioms AuditQ20.Machine.W.subSize
#print axioms AuditQ20.Machine.Fast.tuple
#print axioms AuditQ20.Machine.Fast.filtered
#print axioms AuditQ20.Ports.sz_header
#print axioms AuditQ20.Ports.Plan.sz_tree
#print axioms AuditQ20.Ports.Plan.re_tree
#print axioms AuditQ20.Ports.Plan.re_debt
#print axioms AuditQ20.Ports.Plan.debt_trailing
#print axioms AuditQ20.Ports.Plan.debt_pull
#print axioms AuditQ20.Ports.Plan.debt_prepare
#print axioms AuditQ20.Ports.Plan.debt_drain
#print axioms AuditQ20.Ports.Gates.debt_build
#print axioms AuditQ20.Ports.writeHead
#print axioms AuditQ20.Ports.writeSeq
#print axioms AuditQ20.Ports.writeLeft
#print axioms AuditQ20.Ports.writeRight
#print axioms AuditQ20.Ports.writeTrailing
#print axioms AuditQ20.Ports.writeWires
#print axioms AuditQ20.Ports.writeDrain
#print axioms AuditQ20.Ports.pullCode_eq
#print axioms AuditQ20.Ports.writePull
#print axioms AuditQ20.Ports.chooseForms
#print axioms AuditQ20.Ports.inlets_size
#print axioms AuditQ20.Ports.writePin
#print axioms AuditQ20.Ports.writePrepare
#print axioms AuditQ20.Ports.Gates.word_est
#print axioms AuditQ20.Ports.Box.cases_word
#print axioms AuditQ20.Ports.Box.input_bound
#print axioms AuditQ20.Ports.Box.output_bound
#print axioms AuditQ20.Ports.writeGates
#print axioms AuditQ20.Ports.code_bound
#print axioms AuditQ20.Ports.writePlan
#print axioms AuditQ20.Ports.read_size
#print axioms AuditQ20.Ports.code_lower
#print axioms AuditQ20.Ports.writePrice
#print axioms AuditQ20.Ports.canvas_bound
#print axioms AuditQ20.Ports.cells_iff
#print axioms AuditQ20.Ports.fastTable
#print axioms AuditQ20.Ports.sheet_size
#print axioms AuditQ20.Ports.writeRep
#print axioms AuditQ20.Ports.writeAppend
#print axioms AuditQ20.Ports.writeMove
#print axioms AuditQ20.Ports.writePairLine
#print axioms AuditQ20.Ports.writeKeepL
#print axioms AuditQ20.Ports.writeKeepR
#print axioms AuditQ20.Ports.Page.decreasing
#print axioms AuditQ20.Ports.Page.input_cost
#print axioms AuditQ20.Ports.Page.image_cost
#print axioms AuditQ20.Ports.Page.getArgs
#print axioms AuditQ20.Ports.Page.splitPage
#print axioms AuditQ20.Ports.Page.getPanels
#print axioms AuditQ20.Ports.sheetCat
#print axioms AuditQ20.Ports.writePage
#print axioms AuditQ20.Ports.writeRows
#print axioms AuditQ20.Ports.readCells
#print axioms AuditQ20.Ports.masterView
#print axioms AuditQ20.Ports.View.atInput
#print axioms AuditQ20.Ports.View.height
#print axioms AuditQ20.Ports.View.widthP
#print axioms AuditQ20.Ports.View.heightP
#print axioms AuditQ20.Ports.View.cell
#print axioms AuditQ20.Ports.View.side
#print axioms AuditQ20.Ports.sides_match
#print axioms AuditQ20.Ports.View.matching
#print axioms AuditQ20.Ports.View.tolls
#print axioms AuditQ20.Ports.View.limit
#print axioms AuditQ20.Ports.View.field
#print axioms AuditQ20.Ports.look_ofFn
#print axioms AuditQ20.Ports.fastDelta
#print axioms AuditQ20.Ports.View.relief
#print axioms AuditQ20.Ports.View.roofZ
#print axioms AuditQ20.Ports.View.radiusN
#print axioms AuditQ20.Ports.coarseZ
#print axioms AuditQ20.Ports.View.surface
#print axioms AuditQ20.Ports.View.scan_point
#print axioms AuditQ20.Ports.View.limN
#print axioms AuditQ20.Ports.readDigit
#print axioms AuditQ20.Ports.injectList
#print axioms AuditQ20.Ports.injectPoint
#print axioms AuditQ20.Ports.Instance.injectWord
#print axioms AuditQ20.Ports.writePoints
#print axioms AuditQ20.Ports.writeInstance
#print axioms AuditQ20.Ports.compile_spec
#print axioms AuditQ20.Ports.from_circuits
#print axioms AuditQ20.Ports.fixed_size
#print axioms AuditQ20.Ports.fixed_spec
#print axioms AuditQ20.Ports.Family.fill_spec
#print axioms AuditQ20.Ports.Family.fill_code
#print axioms AuditQ20.Ports.Family.from_bits
#print axioms AuditQ20.Ports.Family.wireBits
#print axioms AuditQ20.Ports.Family.fill_time
#print axioms AuditQ20.Ports.Instance.optimum
#print axioms AuditQ20.Ports.hard_points
#print axioms AuditQ20.Ports.question20
#print axioms AuditQ20.Representation.cast_form
#print axioms AuditQ20.Representation.form_succ
#print axioms AuditQ20.Representation.form_mix
#print axioms AuditQ20.Representation.form_symm
#print axioms AuditQ20.Representation.hit
#print axioms AuditQ20.Representation.unit_le
#print axioms AuditQ20.Representation.unit_form
#print axioms AuditQ20.Representation.form_squash
#print axioms AuditQ20.Representation.eliminate
#print axioms AuditQ20.Representation.form_back
#print axioms AuditQ20.Representation.cast_squash
#print axioms AuditQ20.Representation.cast_back
#print axioms AuditQ20.Representation.squash_bound
#print axioms AuditQ20.Representation.back_bound
#print axioms AuditQ20.Representation.cutoff_pos
#print axioms AuditQ20.Representation.findPivot
#print axioms AuditQ20.Representation.bounded_separate
#print axioms AuditQ20.Representation.embed_lift
#print axioms AuditQ20.Representation.rate_cast
#print axioms AuditQ20.Representation.aff
#print axioms AuditQ20.Representation.within_lift
#print axioms AuditQ20.Representation.form_linearity
#print axioms AuditQ20.Representation.hull_in
#print axioms AuditQ20.Representation.outside
#print axioms AuditQ20.Representation.normal_surj
#print axioms AuditQ20.Representation.good_plain
#print axioms AuditQ20.Representation.test_Z
#print axioms AuditQ20.Representation.marks_iff
#print axioms AuditQ20.Representation.choose_cut
#print axioms AuditQ20.Representation.node_spec
#print axioms AuditQ20.Representation.scalar_sum
#print axioms AuditQ20.Representation.unique_tie
#print axioms AuditQ20.Representation.farther
#print axioms AuditQ20.Representation.corners_exact
#print axioms AuditQ20.Representation.flat_zero
#print axioms AuditQ20.Representation.live_of_cut
#print axioms AuditQ20.Representation.enlarge
#print axioms AuditQ20.Representation.wall_exists
#print axioms AuditQ20.Representation.walls_exact
#print axioms AuditQ20.Representation.distinct_walls
#print axioms AuditQ20.Representation.maximal_face
#print axioms AuditQ20.Representation.face_touches
#print axioms AuditQ20.Representation.irredundant
#print axioms AuditQ20.Representation.bit_iff
#print axioms AuditQ20.Representation.Answers.ofTest
#print axioms AuditQ20.Representation.Answers.iffOf
#print axioms AuditQ20.Representation.Answers.neg
#print axioms AuditQ20.Representation.Answers.both
#print axioms AuditQ20.Representation.Answers.imp
#print axioms AuditQ20.Representation.Answers.leZ
#print axioms AuditQ20.Representation.Answers.ltZ
#print axioms AuditQ20.Representation.Answers.eqZ
#print axioms AuditQ20.Representation.Answers.forallF
#print axioms AuditQ20.Representation.Answers.existsF
#print axioms AuditQ20.Representation.readBounded
#print axioms AuditQ20.Representation.readChoices
#print axioms AuditQ20.Representation.readNormal
#print axioms AuditQ20.Representation.ReadVec.through
#print axioms AuditQ20.Representation.ReadVec.atIndex
#print axioms AuditQ20.Representation.ReadVec.coord
#print axioms AuditQ20.Representation.ReadVec.equal
#print axioms AuditQ20.Representation.readSumZ
#print axioms AuditQ20.Representation.ReadVec.rateF
#print axioms AuditQ20.Representation.ReadList.through
#print axioms AuditQ20.Representation.ReadList.length
#print axioms AuditQ20.Representation.ReadList.atIndex
#print axioms AuditQ20.Representation.ReadList.all_pts
#print axioms AuditQ20.Representation.ReadList.liveF
#print axioms AuditQ20.Representation.ReadList.submarks
#print axioms AuditQ20.Representation.ReadList.winnerF
#print axioms AuditQ20.Representation.ReadList.nodeF
#print axioms AuditQ20.Representation.ReadList.toV
#print axioms AuditQ20.Representation.ReadList.toH
#print axioms AuditQ20.Representation.mem_wall
#print axioms AuditQ20.Representation.correctV
#print axioms AuditQ20.Representation.correctH
#print axioms AuditQ20.Representation.box_fits
#print axioms AuditQ20.Representation.describe
#print axioms AuditQ20.Representation.all_times
#print axioms AuditQ20.Representation.strong_all
#print axioms AuditQ20.Representation.journal_question20
