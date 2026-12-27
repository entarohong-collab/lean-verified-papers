module

public import Mathlib
public import Q1.ConvexRanks

@[expose] public section


namespace PellMid
open Lift PellLoss
set_option maxHeartbeats 2400000
noncomputable section
abbrev Plane := ℝ × ℝ

/-- Every second exception on the degree frontier, normalized at its first term. -/
def t (i : ℕ) : ℝ := 9 / (cost (2*i) : ℝ)

theorem t_zero : t 0 = 1 := by norm_num [t,cost,seq]

lemma cost_pos (i : ℕ) : (0:ℝ) < cost i := by
  have p := ((orbit_exact _ _).mp (seq_mem i)).2.1
  exact_mod_cast (show 0 < cost i by unfold cost; omega)

lemma step_cost (k : ℕ) : 10*cost k ≤ cost (k+2) := by
  obtain ⟨r,d,_⟩ := (orbit_exact _ _).mp (seq_mem k)
  unfold cost
  simp only [seq]
  omega

theorem t_pos (i : ℕ) : 0 < t i := div_pos (by norm_num) (cost_pos _)

theorem t_sep {i j : ℕ} (h : i < j) : 10*t j ≤ t i := by
  have e : 2*i+2 ≤ 2*j := by omega
  have a : (seq (2*i+2)).2 ≤ (seq (2*j)).2 := seq_strict.monotone e
  have g : 10*cost (2*i) ≤ cost (2*j) :=
    (step_cost _).trans (by unfold cost; omega)
  have u : 10*(cost (2*i):ℝ) ≤ (cost (2*j):ℝ) := by exact_mod_cast g
  unfold t
  rw [← mul_div_assoc, div_le_div_iff₀ (cost_pos _) (cost_pos _)]
  linarith

theorem t_anti : Antitone t := by
  intro i j h
  rcases h.eq_or_lt with a|a
  · rw [a]
  · linarith [t_sep a,t_pos j]

theorem t_unit (i : ℕ) : t i ≤ 1 := (t_anti (Nat.zero_le i)).trans t_zero.le

theorem small (x : ℝ) (p : 0 < x) : ∃ i, t (i+1) < x := by
  obtain ⟨n,e⟩ := exists_nat_gt (9/x)
  have h : (n:ℤ) ≤ cost (2*(n+1)) := by
    have h0 : (n:ℕ) ≤ 2^(2*(n+1)) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact le_trans (by exact_mod_cast h0) (cost_growth _).1
  have w : (n:ℝ) ≤ cost (2*(n+1)) := by exact_mod_cast h
  refine ⟨n,?_⟩
  unfold t
  rw [div_lt_iff₀ (cost_pos _),mul_comm]
  exact (div_lt_iff₀ p).mp (e.trans_le w)

def height (i : ℕ) := (5/8:ℝ) * (t i)^2
def tip (i : ℕ) : Plane := (t i, height i)
def cap : Set Plane := {p | p.1^2 ≤ p.2}
def unitBox : Set Plane := Set.Icc (0,0) (1,1)
def tooth (i : ℕ) : Set Plane := {p | p.1 ≤ t i ∧ height i ≤ p.2}
def stair : Set Plane := {p | ∃ i, p ∈ tooth i}
def S : Set Plane := unitBox ∩ (cap ∪ stair)

lemma boxed {p : Plane} : p ∈ unitBox ↔
    (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 := Iff.rfl

lemma height_anti : Antitone height := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (t_pos _).le (t_anti h) 2) (by norm_num)

theorem tip_mem (i : ℕ) : tip i ∈ S := by
  refine ⟨boxed.mpr ⟨⟨(t_pos i).le,?_⟩,t_unit i,?_⟩,Or.inr ⟨i,le_rfl,le_rfl⟩⟩
  · change 0 ≤ height i
    unfold height; positivity
  · change height i ≤ 1
    exact (height_anti (Nat.zero_le i)).trans (by norm_num [height,t_zero])

lemma stairs_closed :
    S=unitBox ∩ (cap ∪ ⋂ n : ℕ, ({p : Plane | p.1 ≤ t (n+1)} ∪ {p : Plane | height n ≤ p.2})) := by
  ext p
  constructor
  · rintro ⟨b,h|⟨i,u,v⟩⟩
    · exact ⟨b,.inl h⟩
    · refine ⟨b,.inr (Set.mem_iInter.mpr ?_)⟩
      intro n
      rcases le_or_gt i n with k|k
      · exact .inr ((height_anti k).trans v)
      · exact .inl (u.trans (t_anti k))
  · rintro ⟨b,h|h⟩
    · exact ⟨b,.inl h⟩
    obtain ⟨⟨u,v⟩,j,_⟩ := boxed.mp b
    rcases u.eq_or_lt with a|a
    · exact ⟨b,.inl (show p.1^2 ≤ p.2 by rw [← a]; simpa using v)⟩
    have e := small p.1 a
    let i := Nat.find e
    have lo : t (i+1) < p.1 := Nat.find_spec e
    have hi : p.1 ≤ t i := by
      by_cases z : i=0
      · rwa [z,t_zero]
      · have w : ¬ t (i-1+1) < p.1 := Nat.find_min e (m:=i-1) (show i-1 < i by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at w
        exact le_of_not_gt w
    have r := Set.mem_iInter.mp h i
    exact ⟨b,.inr ⟨i,hi,r.resolve_left (not_le_of_gt lo)⟩⟩

theorem compact : IsCompact S := by
  rw [stairs_closed]
  have k : IsCompact unitBox := isCompact_Icc
  apply k.of_isClosed_subset _ Set.inter_subset_left
  apply IsClosed.inter isClosed_Icc
  exact (isClosed_le (continuous_fst.pow 2) continuous_snd).union
    (isClosed_iInter fun _ => (isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_snd))


lemma up_left {p q : Plane} (hp : p ∈ S) (b : q ∈ unitBox)
    (u : q.1 ≤ p.1) (v : p.2 ≤ q.2) : q ∈ S := by
  refine ⟨b,?_⟩
  rcases hp.2 with h|⟨i,x,y⟩
  · exact .inl ((pow_le_pow_left₀ (boxed.mp b).1.1 u 2).trans (le_trans h v))
  · exact .inr ⟨i,u.trans x,y.trans v⟩

lemma box_convex : Convex ℝ unitBox := by
  intro p hp q hq a b ha hb e
  obtain ⟨⟨u,v⟩,w,x⟩ := boxed.mp hp
  obtain ⟨⟨i,j⟩,k,l⟩ := boxed.mp hq
  apply boxed.mpr
  change (0 ≤ a*p.1+b*q.1 ∧ 0 ≤ a*p.2+b*q.2) ∧ a*p.1+b*q.1 ≤ 1 ∧ a*p.2+b*q.2 ≤ 1
  refine ⟨⟨by positivity,by positivity⟩,?_,?_⟩ <;> nlinarith

theorem star : StarConvex ℝ (0,1) S := by
  intro p hp a b ha hb e
  have c : ((0,1):Plane) ∈ unitBox := boxed.mpr (by norm_num)
  refine up_left hp (box_convex c hp.1 ha hb e) ?_ ?_
  · change a * 0 + b * p.1 ≤ p.1
    nlinarith [(boxed.mp hp.1).1.1]
  · change p.2 ≤ a * 1 + b * p.2
    nlinarith [(boxed.mp hp.1).2.2]

def mid (p q : Plane) : Plane := ((p.1+q.1)/2,(p.2+q.2)/2)

theorem mid_std (p q : Plane) : mid p q = midpoint ℝ p q := by
  rw [midpoint_eq_smul_add]
  ext <;> simp [mid, invOf_eq_inv,div_eq_mul_inv,mul_comm,add_mul]

lemma mid_box {p q : Plane} (hp : p ∈ S) (hq : q ∈ S) : mid p q ∈ unitBox := by
  rw [mid_std]
  exact box_convex.midpoint_mem hp.1 hq.1

lemma cap_mid {p q : Plane} (hp : p ∈ cap) (hq : q ∈ cap) : mid p q ∈ cap := by
  change (p.1^2 ≤ p.2) at hp
  change (q.1^2 ≤ q.2) at hq
  change ((p.1+q.1)/2)^2 ≤ (p.2+q.2)/2
  nlinarith [sq_nonneg (p.1-q.1)]

lemma cross_mid {p q : Plane} {i j : ℕ} (h : i < j)
    (b : mid p q ∈ unitBox) (hp : p ∈ tooth i) (hq : q ∈ tooth j) :
    mid p q ∈ cap := by
  obtain ⟨a,c⟩ := hp
  obtain ⟨d,e⟩ := hq
  unfold height at c e
  have f := mul_le_mul_of_nonneg_left (t_sep h) (t_pos i).le
  have g := pow_le_pow_left₀ (boxed.mp b).1.1
    (show (mid p q).1 ≤ (t i+t j)/2 by change (p.1+q.1)/2 ≤ _; linarith) 2
  change (mid p q).1^2 ≤ (p.2+q.2)/2
  nlinarith only [g,c,e,f,sq_nonneg (t i),sq_nonneg (t j)]

lemma stair_mid {p q : Plane} (hp : p ∈ S) (hq : q ∈ S)
    (a : p ∈ stair) (b : q ∈ stair) : mid p q ∈ S := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  have B := mid_box hp hq
  refine ⟨B,?_⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact .inl (cross_mid h B u v)
  · obtain ⟨u1,u2⟩ := u
    obtain ⟨v1,v2⟩ := v
    exact .inr ⟨i,by change (p.1+q.1)/2 ≤ _; linarith,by change _ ≤ (p.2+q.2)/2; linarith⟩
  · rw [show mid p q = mid q p by simp [mid,add_comm]]
    exact .inl (cross_mid h (mid_box hq hp) v u)

def MidpointBound (T : Set Plane) (w : ℕ) : Prop :=
  ∀ R : Set Plane, R ⊆ T →
    (∀ p ∈ R, ∀ q ∈ R, p ≠ q → midpoint ℝ p q ∉ T) →
      R.Finite ∧ Nat.card R ≤ w

/-- Set of cardinalities of finite forbidden-midpoint families. -/
def _root_.Paper1A.ForbiddenSizes (X : Set Plane) : Set ℕ :=
  {w | ∃ R : Set Plane, R ⊆ X ∧ (∀ p ∈ R, ∀ q ∈ R, p ≠ q → midpoint ℝ p q ∉ X) ∧
    R.Finite ∧ Nat.card R = w}

theorem two_color : ∃ color : Plane → Bool, ∀ p ∈ S, ∀ q ∈ S,
    color p = color q → midpoint ℝ p q ∈ S := by
  classical
  refine ⟨fun p => decide (p ∈ cap),?_⟩
  intro p hp q hq e
  rw [← mid_std]
  have f : p ∈ cap ↔ q ∈ cap := by simpa using e
  by_cases a : p ∈ cap
  · exact ⟨mid_box hp hq,.inl (cap_mid a (f.mp a))⟩
  exact stair_mid hp hq (hp.2.resolve_left a) (hq.2.resolve_left (mt f.mpr a))

theorem bound : MidpointBound S 2 := by
  intro R sub bad
  obtain ⟨c,h⟩ := two_color
  have inj : Function.Injective (fun x : R => c x.val) := by
    intro x y e
    exact Subtype.ext (by_contra fun n => bad _ x.property _ y.property n
      (h _ (sub x.property) _ (sub y.property) e))
  let : Finite R := Finite.of_injective _ inj
  let : Fintype R := Fintype.ofFinite R
  refine ⟨Set.finite_coe_iff.mp inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective _ inj

lemma hole (i : ℕ) (p : Plane) (x : t i/10 < p.1) (y : p.2 < height i)
    (b : p.2 < p.1^2) : p ∉ S := by
  rintro ⟨_,h|⟨j,u,v⟩⟩
  · exact b.not_ge h
  · rcases le_or_gt j i with e|e
    · exact y.not_ge ((height_anti e).trans v)
    · linarith only [u,x,t_sep e]

theorem sharp_pair : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ midpoint ℝ p q ∉ S := by
  let q : Plane := (1/2,1/4)
  have h : q ∈ S := ⟨boxed.mpr (by norm_num [q]), .inl (by norm_num [cap,q])⟩
  refine ⟨_,tip_mem 0,q,h,by norm_num [tip,t_zero,q],?_⟩
  rw [← mid_std]
  apply hole 0 <;> norm_num [tip,q,mid,height,t_zero]

def third (p q : Plane) : Plane := (2/3:ℝ) • p + (1/3:ℝ) • q

theorem third_out {i j : ℕ} (h : i < j) : third (tip i) (tip j) ∉ S := by
  have a := t_pos i
  have b := t_pos j
  have c := t_sep h
  have d := pow_le_pow_left₀ (by linarith : 0 ≤ 10*t j) c 2
  have e := sq_pos_of_pos a
  have f := mul_pos a b
  apply hole i
  · change t i/10 < 2/3*t i + 1/3*t j
    linarith
  · change 2/3 * height i + 1/3 * height j < height i
    unfold height
    nlinarith only [d,e]
  · change 2/3 * height i + 1/3 * height j < (2/3*t i + 1/3*t j)^2
    unfold height
    nlinarith only [d,e,f]

def residue (n : ℤ) : Fin 3 := ⟨(n % 3).toNat, by omega⟩

lemma thirds_integral {d : ℕ} (u v : Witness d)
    (h : (fun k => residue (u k)) = (fun k => residue (v k))) :
    ∃ w : Witness d, embed w = (2/3:ℝ) • embed u + (1/3:ℝ) • embed v := by
  let w : Witness d := fun k => (2*u k+v k)/3
  refine ⟨w,?_⟩
  funext k
  have a := congrArg Fin.val (congrFun h k)
  change (u k % 3).toNat = (v k % 3).toNat at a
  have b : 3*w k = 2*u k+v k := by dsimp [w]; omega
  have c : 3*(w k:ℝ) = 2*(u k:ℝ)+(v k:ℝ) := by exact_mod_cast b
  change (w k:ℝ) = 2/3*(u k:ℝ)+1/3*(v k:ℝ)
  linarith

/-- The projection in the continuous variables may use any real module. -/
def Realizes {d : ℕ} {F : Type*} (K : Set ((Plane × Code d) × F)) (T : Set Plane) : Prop :=
  ∀ x, x ∈ T ↔ ∃ z : Witness d, ∃ y : F, ((x,embed z),y) ∈ K

theorem no_lift {d : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × Code d) × F)) (cv : Convex ℝ K) : ¬ Realizes K S := by
  intro exactForm
  choose z y mem using fun i => (exactForm _).mp (tip_mem i)
  let code : ℕ → (Fin d → Fin 3) := fun i k => residue (z i k)
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite code
  have bad : ∀ a b : ℕ, a < b → code a = code b → False := by
    intro a b lt same
    obtain ⟨w,ew⟩ := thirds_integral (z a) (z b) same
    have m := cv (mem a) (mem b) (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
    apply third_out lt
    apply (exactForm _).mpr
    exact ⟨w,(2/3:ℝ) • y a + (1/3:ℝ) • y b,by rw [ew]; exact m⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact bad i j h e
  · exact bad j i h e.symm

/-- LVZ Definition 1.1, rearranging the integer and continuous coordinates. -/
def MICP (T : Set Plane) : Prop :=
  ∃ p d : ℕ, ∃ K : Set ((Plane × Code d) × (Fin p → ℝ)),
    IsClosed K ∧ Convex ℝ K ∧ Realizes K T

theorem not_micp : ¬ MICP S := by
  rintro ⟨_,_,K,_,cv,h⟩
  exact no_lift K cv h

theorem question_one_negative : ∃ T : Set (ℝ × ℝ),
    IsCompact T ∧ StarConvex ℝ (0,1) T ∧ MidpointBound T 2 ∧ ¬ MICP T :=
  ⟨S,compact,star,bound,not_micp⟩

/-- An independent obstruction, without using any characterization of compact MICP sets. -/
theorem no_finite_cover {I : Type*} [Finite I] (C : I → Set Plane)
    (hC : ∀ i, Convex ℝ (C i)) : S ≠ ⋃ i, C i := by
  intro eq
  have f : ∀ n, ∃ i, tip n ∈ C i := fun n =>
    Set.mem_iUnion.mp (eq ▸ tip_mem n : tip n ∈ ⋃ i, C i)
  choose c hc using f
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite c
  have bad : ∀ a b, a < b → c a = c b → False := by
    intro a b lt same
    apply third_out lt
    rw [eq]
    exact Set.mem_iUnion.mpr ⟨c a, hC _ (hc a) (by rw [same]; exact hc b)
      (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact bad i j h e
  · exact bad j i h e.symm

/-- The obstruction already appears on every finite prefix of the tips. -/
theorem prefix_lower {d N : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × Code d) × F)) (T : Set Plane)
    (cv : Convex ℝ K) (rep : Realizes K T) (sub : T ⊆ S)
    (allTips : ∀ i < N, tip i ∈ T) : N ≤ 3^d := by
  choose z y mem using fun i : Fin N => (rep _).mp (allTips i i.isLt)
  let code : Fin N → (Fin d → Fin 3) := fun i k => residue (z i k)
  have blocked : ∀ a b : Fin N, a < b → code a = code b → False := by
    intro a b lt same
    obtain ⟨w,ew⟩ := thirds_integral (z a) (z b) same
    have m := cv (mem a) (mem b) (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
    apply third_out (show a.val < b.val from lt)
    apply sub
    apply (rep _).mpr
    exact ⟨w,(2/3:ℝ) • y a + (1/3:ℝ) • y b,by rw [ew]; exact m⟩
  have inj : Function.Injective code := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (blocked i j h e).elim
    · exact h
    · exact (blocked j i h e.symm).elim
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

end
end PellMid

#print axioms PellMid.t_zero
#print axioms PellMid.cost_pos
#print axioms PellMid.step_cost
#print axioms PellMid.t_pos
#print axioms PellMid.t_sep
#print axioms PellMid.t_anti
#print axioms PellMid.t_unit
#print axioms PellMid.small
#print axioms PellMid.boxed
#print axioms PellMid.height_anti
#print axioms PellMid.tip_mem
#print axioms PellMid.stairs_closed
#print axioms PellMid.compact
#print axioms PellMid.up_left
#print axioms PellMid.box_convex
#print axioms PellMid.star
#print axioms PellMid.mid_std
#print axioms PellMid.mid_box
#print axioms PellMid.cap_mid
#print axioms PellMid.cross_mid
#print axioms PellMid.stair_mid
#print axioms PellMid.two_color
#print axioms PellMid.bound
#print axioms PellMid.hole
#print axioms PellMid.sharp_pair
#print axioms PellMid.third_out
#print axioms PellMid.thirds_integral
#print axioms PellMid.no_lift
#print axioms PellMid.not_micp
#print axioms PellMid.question_one_negative
#print axioms PellMid.no_finite_cover
#print axioms PellMid.prefix_lower
