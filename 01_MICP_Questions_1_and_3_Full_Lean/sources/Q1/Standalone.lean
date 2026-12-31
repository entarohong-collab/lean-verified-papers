module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

@[expose] public section


/-!
# The midpoint obstruction does not characterize mixed-integer convex representability

This file is self-contained over Mathlib. The argument answers the first question
in Section 7 of Lubin, Vielma and Zadik, Mixed-Integer Convex Representability,
arXiv:1706.05135, and proves a stronger statement for all fixed interior bands.
See PellMid.question_one_negative, PellWide.all_bands_negative, and PellTail.two_color_grid.
Only positivity, growth and separation of the scales are used below.
-/

namespace CompactCounterexample
namespace PellLoss

def seq : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => let t := seq n
           (2*t.2+3*t.1, 3*t.2+4*t.1)

lemma seq_pos (i : ℕ) : 0 < (seq i).1 ∧ 0 < (seq i).2 := by
  induction i with
  | zero => decide
  | succ i ih => rw [seq]; dsimp only; omega

theorem seq_strict : StrictMono (fun n => (seq n).2) := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨x,y⟩ := seq_pos i
  change (seq i).2 < 3*(seq i).2+4*(seq i).1
  omega

end PellLoss
namespace Lift
open PellLoss
abbrev Code (b : ℕ) := Fin b → ℝ
abbrev Witness (b : ℕ) := Fin b → ℤ
def embed {b : ℕ} (z : Witness b) : Code b := fun j => (z j : ℝ)

def cost (i : ℕ) : ℤ := 5*(seq i).2+4

lemma cost_growth (i : ℕ) : (2:ℤ)^i ≤ cost i := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨p,q⟩ := seq_pos i
    unfold cost at *
    rw [seq,pow_succ]
    dsimp only
    omega

end Lift

namespace PellMid
open Lift PellLoss
set_option maxHeartbeats 2400000
noncomputable section
abbrev Plane := ℝ × ℝ

/-- Every second exception on the degree frontier, normalized at its first term. -/
def t (i : ℕ) : ℝ := 9 / (cost (2*i) : ℝ)

theorem t_zero : t 0 = 1 := by norm_num [t,cost,seq]

lemma cost_pos (i : ℕ) : (0:ℝ) < cost i := by
  have p := (seq_pos i).2
  exact_mod_cast (show 0 < cost i by unfold cost; omega)

lemma step_cost (k : ℕ) : 10*cost k ≤ cost (k+2) := by
  obtain ⟨r,d⟩ := seq_pos k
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
    exact le_trans (by exact_mod_cast h0) (cost_growth _)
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

local instance : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)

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

namespace PellWide
open Lift PellMid
noncomputable section
set_option maxHeartbeats 2000000

def denom (d : ℕ) := 32 * (d+1)
def size (d : ℕ) := (denom d)^(d+1) + 1

lemma size_mono : Monotone size := by
  intro a b h
  unfold size denom
  gcongr
  omega

lemma size_exists (i : ℕ) : ∃ d, i < size d := by
  refine ⟨i,?_⟩
  have e : 32*(i+1) ≤ (32*(i+1))^(i+1) := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (n:=32*(i+1)) (by omega) (by omega : 1 ≤ i+1))
  unfold size denom
  omega

def stage (i : ℕ) := Nat.find (size_exists i)
def loss (i : ℕ) : ℝ := 4 / (denom (stage i) : ℝ)
def h (i : ℕ) : ℝ := (1-loss i) * (t i)^2
def tip (i : ℕ) : Plane := (t i,h i)
def spike (i : ℕ) : Set Plane := {p | p.1 ≤ t i ∧ h i ≤ p.2}
def T : Set Plane := unitBox ∩ (cap ∪ {p | ∃ i, p ∈ spike i})

lemma loss_pos (i : ℕ) : 0 < loss i := by unfold loss denom; positivity

lemma loss_le {i k : ℕ} (e : k ≤ stage i) : loss i ≤ 4/(denom k : ℝ) := by
  unfold loss denom
  gcongr

lemma loss_bound (i : ℕ) : loss i ≤ 1/8 :=
  (loss_le (Nat.zero_le (stage i))).trans (by norm_num [denom])

lemma loss_tail {i k : ℕ} (e : size k ≤ i) : loss i ≤ 4/(denom k : ℝ) := by
  apply loss_le
  by_contra! v
  exact (Nat.find_spec (size_exists i)).not_ge ((size_mono v.le).trans e)

lemma loss_prefix {i k : ℕ} (e : i < size k) : 4/(denom k : ℝ) ≤ loss i := by
  have v : stage i ≤ k := Nat.find_min' (size_exists i) e
  unfold loss denom
  gcongr

lemma h_low (i : ℕ) : (7/8:ℝ) * (t i)^2 ≤ h i := by
  unfold h
  exact mul_le_mul_of_nonneg_right (by linarith [loss_bound i]) (by positivity)

lemma h_high (i : ℕ) : h i ≤ (t i)^2 := by
  unfold h
  exact mul_le_of_le_one_left (by positivity) (by linarith [loss_pos i])

lemma h_strict {i j : ℕ} (lt : i < j) : h j < h i := by
  have u := pow_le_pow_left₀ (by have := t_pos j; positivity : 0 ≤ 10*t j) (t_sep lt) 2
  nlinarith only [u,h_high j,h_low i,sq_pos_of_pos (t_pos i)]

lemma h_anti : Antitone h := by
  intro i j e
  exact e.eq_or_lt.elim (fun z => by rw [z]) (fun lt => (h_strict lt).le)

theorem tip_in (i : ℕ) : tip i ∈ T := by
  refine ⟨boxed.mpr ⟨⟨(t_pos i).le,?_⟩,t_unit i,?_⟩,Or.inr ⟨i,le_rfl,le_rfl⟩⟩
  · exact le_trans (by positivity) (h_low i)
  · exact (h_high i).trans (by nlinarith [t_unit i,t_pos i])


lemma stairs_closed :
    T=unitBox ∩ (cap ∪ ⋂ n : ℕ, ({p : Plane | p.1 ≤ t (n+1)} ∪ {p : Plane | PellWide.h n ≤ p.2})) := by
  ext p
  constructor
  · rintro ⟨b,hp|⟨i,u,v⟩⟩
    · exact ⟨b,.inl hp⟩
    · refine ⟨b,.inr (Set.mem_iInter.mpr ?_)⟩
      intro n
      rcases le_or_gt i n with k|k
      · exact .inr ((h_anti k).trans v)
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

theorem compact : IsCompact T := by
  rw [stairs_closed]
  have k : IsCompact unitBox := isCompact_Icc
  apply k.of_isClosed_subset _ Set.inter_subset_left
  apply IsClosed.inter isClosed_Icc
  exact (isClosed_le (continuous_fst.pow 2) continuous_snd).union
    (isClosed_iInter fun _ => (isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_snd))

lemma up_left {p q : Plane} (hp : p ∈ T) (b : q ∈ unitBox)
    (u : q.1 ≤ p.1) (v : p.2 ≤ q.2) : q ∈ T := by
  refine ⟨b,?_⟩
  rcases hp.2 with h|⟨i,x,y⟩
  · exact .inl ((pow_le_pow_left₀ (boxed.mp b).1.1 u 2).trans (le_trans h v))
  · exact .inr ⟨i,u.trans x,y.trans v⟩

theorem star : StarConvex ℝ (0,1) T := by
  intro p hp a b ha hb e
  have c : ((0,1):Plane) ∈ unitBox := boxed.mpr (by norm_num)
  refine up_left hp (box_convex c hp.1 ha hb e) ?_ ?_
  · change a * 0 + b * p.1 ≤ p.1
    nlinarith [(boxed.mp hp.1).1.1]
  · change p.2 ≤ a * 1 + b * p.2
    nlinarith [(boxed.mp hp.1).2.2]


lemma jensen (x y a b : ℝ) (e : a+b=1) :
    a*x^2+b*y^2-(a*x+b*y)^2 = a*b*(x-y)^2 := by
  rw [show b=1-a by linarith]
  ring

lemma convex_cap : Convex ℝ cap := by
  intro p hp q hq a b ha hb e
  change p.1^2 ≤ p.2 at hp
  change q.1^2 ≤ q.2 at hq
  change (a*p.1+b*q.1)^2 ≤ a*p.2+b*q.2
  linarith only [jensen p.1 q.1 a b e,
    show 0 ≤ a*b*(p.1-q.1)^2 by positivity,
    mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

lemma convex_spike (i : ℕ) : Convex ℝ (spike i) := by
  rintro p ⟨u,v⟩ q ⟨w,x⟩ a b ha hb e
  change a*p.1+b*q.1 ≤ t i ∧ h i ≤ a*p.2+b*q.2
  constructor
  · nlinarith only [congrArg (· * t i) e,mul_le_mul_of_nonneg_left u ha,
      mul_le_mul_of_nonneg_left w hb]
  · nlinarith only [congrArg (· * h i) e,mul_le_mul_of_nonneg_left v ha,
      mul_le_mul_of_nonneg_left x hb]

lemma jensen_gap {i j : ℕ} {a b : ℝ} (lt : i < j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1)
    (li : loss i ≤ a*b/2) (lj : loss j ≤ a*b/2) :
    (a*t i+b*t j)^2 ≤ a*h i+b*h j := by
  have f : (t i)^2/2 ≤ (t i - t j)^2 := by
    have g := mul_le_mul_of_nonneg_left (t_sep lt) (t_pos i).le
    nlinarith only [g,sq_nonneg (t i),sq_nonneg (t j)]
  have g := mul_le_mul_of_nonneg_left f (mul_nonneg ha hb)
  have L : ∀ k, (t k)^2 ≤ (t i)^2 → loss k ≤ a*b/2 →
      (t k)^2 - h k ≤ a*b*((t i)^2/2) := by
    intro k r s
    unfold h
    nlinarith only [mul_le_mul s r (sq_nonneg (t k)) (by positivity)]
  have r := L i le_rfl li
  have s := L j (pow_le_pow_left₀ (t_pos j).le (t_anti lt.le) 2) lj
  have mix := add_le_add (mul_le_mul_of_nonneg_left r ha) (mul_le_mul_of_nonneg_left s hb)
  rw [← add_mul,e,one_mul] at mix
  nlinarith only [mix,g,jensen (t i) (t j) a b e]

lemma cross {p q : Plane} {i j : ℕ} {a b : ℝ}
    (hp : p ∈ T) (hq : q ∈ T) (u : p ∈ spike i) (v : q ∈ spike j) (lt : i < j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1)
    (li : loss i ≤ a*b/2) (lj : loss j ≤ a*b/2) : a • p+b • q ∈ T := by
  have box := box_convex hp.1 hq.1 ha hb e
  refine ⟨box,.inl ?_⟩
  change (a*p.1+b*q.1)^2 ≤ a*p.2+b*q.2
  have c : 0 ≤ a*p.1+b*q.1 := (boxed.mp box).1.1
  exact le_trans (pow_le_pow_left₀ c (add_le_add (mul_le_mul_of_nonneg_left u.1 ha)
    (mul_le_mul_of_nonneg_left v.1 hb)) 2) ((jensen_gap lt ha hb e li lj).trans
      (add_le_add (mul_le_mul_of_nonneg_left u.2 ha) (mul_le_mul_of_nonneg_left v.2 hb)))

abbrev Color (N : ℕ) := Option (Option (Fin N))

def piece (N : ℕ) : Color N → Set Plane
  | none => cap
  | some none => {p | ∃ i, N ≤ i ∧ p ∈ spike i}
  | some (some i) => spike i.val

theorem covered (N : ℕ) (p : T) : ∃ k : Color N, p.val ∈ piece N k := by
  rcases p.property.2 with u|⟨i,v⟩
  · exact ⟨none,u⟩
  · rcases lt_or_ge i N with e|e
    · exact ⟨some (some ⟨i,e⟩),v⟩
    · exact ⟨some none,i,e,v⟩

lemma safe {N : ℕ} {p q : T} (k : Color N) (u : p.val ∈ piece N k)
    (v : q.val ∈ piece N k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1)
    (tail : ∀ i ≥ N, loss i ≤ a*b/2) : a • p.val + b • q.val ∈ T := by
  have box := box_convex p.property.1 q.property.1 ha hb e
  rcases k with _|(_|i)
  · exact ⟨box,.inl (convex_cap u v ha hb e)⟩
  · change ∃ i, N ≤ i ∧ p.val ∈ spike i at u
    change ∃ j, N ≤ j ∧ q.val ∈ spike j at v
    obtain ⟨i,r,s⟩ := u
    obtain ⟨j,w,x⟩ := v
    rcases lt_trichotomy i j with h|rfl|h
    · exact cross p.property q.property s x h ha hb e (tail i r) (tail j w)
    · exact ⟨box,.inr ⟨i,convex_spike i s x ha hb e⟩⟩
    · rw [add_comm]
      exact cross q.property p.property x s h hb ha (by linarith) (by rw [mul_comm]; exact tail _ w)
        (by rw [mul_comm]; exact tail _ r)
  · exact ⟨box,.inr ⟨i.val,convex_spike _ u v ha hb e⟩⟩

/-- For one coloring, all weights in an entire closed subinterval are safe. -/
def SafeBand (X : Set Plane) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ c : X → Fin n, ∀ p q : X, c p = c q →
    ∀ a b : ℝ, δ ≤ a → δ ≤ b → a+b=1 → a • p.val + b • q.val ∈ X

theorem band {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (smallLoss : ∀ i ≥ N, loss i ≤ δ^2/2) :
    SafeBand T δ (N+2) := by
  choose c mem using covered N
  have e : Fintype.card (Color N) = N+2 := by simp [Color]
  let f := Fintype.equivFinOfCardEq e
  refine ⟨fun p => f (c p),?_⟩
  intro p q same a b ha hb hab
  have same' : c p = c q := f.injective same
  apply safe (c p) (mem p) (by rw [same']; exact mem q)
    (hδ.le.trans ha) (hδ.le.trans hb) hab
  intro i hi
  apply (smallLoss _ hi).trans
  rw [sq]
  exact div_le_div_of_nonneg_right (mul_le_mul ha hb hδ.le (hδ.le.trans ha)) (by norm_num)

theorem half : SafeBand T (1/2) 2 := by
  apply band (by norm_num) 0
  intro i _
  exact (loss_bound i).trans (by norm_num)

theorem every_band (δ : ℝ) (pos : 0 < δ) : ∃ n, SafeBand T δ n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/δ^2)
  refine ⟨_,band pos (size k) ?_⟩
  intro i hi
  apply (loss_tail hi).trans
  have klt : 8/δ^2 < (denom k:ℝ) := by
    apply hk.trans_le
    exact_mod_cast (show k ≤ denom k by unfold denom; omega)
  rw [div_lt_iff₀ (by positivity)] at klt
  rw [div_le_iff₀ (by unfold denom; positivity)]
  nlinarith

local instance : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)

theorem midpoint_bound : MidpointBound T 2 := by
  intro R sub bad
  obtain ⟨c,h⟩ := half
  have inj : Function.Injective (fun x : R => c ⟨x.val,sub x.property⟩) := by
    intro x y e
    apply Subtype.ext
    by_contra ne
    apply bad _ x.property _ y.property ne
    have a := h ⟨x.val,sub x.property⟩ ⟨y.val,sub y.property⟩ e
      (1/2) (1/2) le_rfl le_rfl (by norm_num)
    rw [midpoint_eq_smul_add,smul_add,invOf_eq_inv,← one_div]
    exact a
  let : Finite R := Finite.of_injective _ inj
  let : Fintype R := Fintype.ofFinite R
  refine ⟨Set.finite_coe_iff.mp inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective _ inj

def weight (d : ℕ) : ℝ := 1/(denom d : ℝ)
lemma weight_pos (d : ℕ) : 0 < weight d := by unfold weight denom; positivity
lemma weight_max (d : ℕ) : weight d ≤ 1/32 := by
  unfold weight
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
    (show 32 ≤ denom d by unfold denom; omega))

lemma hole (i : ℕ) (p : Plane) (x : t i/10 < p.1) (y : p.2 < h i)
    (b : p.2 < p.1^2) : p ∉ T := by
  rintro ⟨_,z|⟨j,u,v⟩⟩
  · exact b.not_ge z
  · rcases le_or_gt j i with e|e
    · exact y.not_ge ((h_anti e).trans v)
    · linarith only [u,x,t_sep e]

theorem out (d : ℕ) {i j : ℕ} (lt : i < j) (hi : i < size d) :
    (1-weight d) • tip i + weight d • tip j ∉ T := by
  let b := weight d
  have lo : 0 < b := weight_pos d
  have hi' : b ≤ 1/32 := weight_max d
  have loss4 : 4*b ≤ loss i := by
    dsimp [b,weight]
    rw [← mul_div_assoc,mul_one]
    exact loss_prefix hi
  have w : (1-b) * h i + b * h j < h i := by
    nlinarith only [mul_lt_mul_of_pos_left (h_strict lt) lo]
  have x : t i/10 < (1-b)*t i+b*t j := by
    nlinarith only [mul_le_mul_of_nonneg_right hi' (t_pos i).le,t_pos i,mul_pos lo (t_pos j)]
  apply hole i _ x w
  change (1-b)*h i + b*h j < ((1-b)*t i + b*t j)^2
  have aux : 1-loss i ≤ (1-b)^2 := by nlinarith [sq_nonneg b]
  have z : 0 ≤ (1-b)*t i := mul_nonneg (by linarith) (t_pos i).le
  apply lt_of_lt_of_le w
  have l : h i ≤ ((1-b)*t i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right aux (by positivity)
  exact l.trans (pow_le_pow_left₀ z (le_add_of_nonneg_right (mul_pos lo (t_pos j)).le) 2)

def residue (d : ℕ) (a : ℤ) : Fin (denom d) :=
  ⟨(a % (denom d:ℤ)).toNat,by
    have pos : 0 < (denom d:ℤ) := by unfold denom; positivity
    have e := Int.emod_lt_of_pos a pos
    omega⟩

lemma integral (d : ℕ) (u v : Witness d)
    (same : (fun k => residue d (u k)) = (fun k => residue d (v k))) :
    ∃ w : Witness d, embed w = (1-weight d) • embed u + weight d • embed v := by
  let m := denom d
  let w : Witness d := fun k => u k + (v k-u k)/(m:ℤ)
  refine ⟨w,?_⟩
  funext k
  have e := congrArg Fin.val (congrFun same k)
  change (u k % (m:ℤ)).toNat = (v k % (m:ℤ)).toNat at e
  have pos : 0 < (m:ℤ) := by unfold m denom; positivity
  have he : u k ≡ v k [ZMOD (m:ℤ)] := by
    change u k % (m:ℤ) = v k % (m:ℤ)
    have a := Int.emod_nonneg (u k) pos.ne'
    have b := Int.emod_nonneg (v k) pos.ne'
    omega
  have r : (m:ℤ) * (w k-u k) = v k-u k := by
    dsimp only [w]
    rw [add_sub_cancel_left]
    exact Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp he)
  have z : (m:ℝ)*((w k:ℝ)-(u k:ℝ)) = (v k:ℝ)-(u k:ℝ) := by exact_mod_cast r
  change (w k:ℝ) = (1-1/(m:ℝ))*(u k:ℝ)+(1/(m:ℝ))*(v k:ℝ)
  have nz : (m:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp
  linarith

/-- For rank d it suffices to use the first size d tips. -/
theorem no_prefix {d : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × Code d) × F)) (X : Set Plane)
    (cv : Convex ℝ K) (rep : Realizes K X) (sub : X ⊆ T)
    (allTips : ∀ i < size d, tip i ∈ X) : False := by
  choose z y mem using fun i : Fin (size d) => (rep _).mp (allTips i i.isLt)
  let code : Fin (size d) → (Fin d → Fin (denom d)) := fun i k => residue d (z i k)
  have blocked : ∀ a b : Fin (size d), a < b → code a = code b → False := by
    intro a b lt same
    obtain ⟨w,ew⟩ := integral d (z a) (z b) same
    have m := cv (mem a) (mem b) (by linarith [weight_max d] : 0 ≤ 1-weight d)
      (weight_pos d).le (by ring)
    apply out d (show a.val < b.val from lt) a.isLt
    apply sub
    apply (rep _).mpr
    exact ⟨w,(1-weight d) • y a + weight d • y b,by rw [ew]; exact m⟩
  have inj : Function.Injective code := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (blocked i j h e).elim
    · exact h
    · exact (blocked j i h e.symm).elim
  have bound : size d ≤ (denom d)^d := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
  have g : denom d ^ d ≤ denom d ^ (d+1) := Nat.pow_le_pow_right (n:=denom d) (by unfold denom; omega) (Nat.le_succ d)
  unfold size at bound
  omega

theorem not_micp : ¬ MICP T := by
  rintro ⟨_,_,K,_,cv,rep⟩
  exact no_prefix K T cv rep (Set.Subset.refl _) (fun i _ => tip_in i)

/-- One compact planar star-shaped counterexample passes all fixed interior bands.
    The number of colors is allowed to depend on the band. -/
theorem all_bands_negative : ∃ X : Set (ℝ × ℝ),
    IsCompact X ∧ StarConvex ℝ (0,1) X ∧ MidpointBound X 2 ∧
      (∀ δ : ℝ, 0 < δ → ∃ n, SafeBand X δ n) ∧ ¬ MICP X :=
  ⟨T,compact,star,midpoint_bound,every_band,not_micp⟩

/-- One coloring handles all proper fractions with denominator at most M. -/
theorem fixed_denominators (M : ℕ) (pos : 0 < M) :
    ∃ n : ℕ, ∃ c : T → Fin n, ∀ p q : T, c p = c q →
      ∀ m k : ℕ, 0 < k → k < m → m ≤ M →
        ((k:ℝ)/m) • p.val + (1-(k:ℝ)/m) • q.val ∈ T := by
  obtain ⟨n,c,hc⟩ := every_band (1/(M:ℝ)) (by positivity)
  refine ⟨n,c,?_⟩
  intro p q same m k hk hkm hm
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m from hkm)
  have h3 : 0 < (m:ℝ) := by linarith
  have h4 := one_div_le_one_div_of_le h3 (show (m:ℝ) ≤ M by exact_mod_cast hm)
  apply hc p q same _ _ (h4.trans (div_le_div_of_nonneg_right h1 h3.le)) _ (by ring)
  apply h4.trans
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ h3]
  linarith

end
end PellWide

#print axioms PellWide.size_mono
#print axioms PellWide.size_exists
#print axioms PellWide.loss_pos
#print axioms PellWide.loss_le
#print axioms PellWide.loss_bound
#print axioms PellWide.loss_tail
#print axioms PellWide.loss_prefix
#print axioms PellWide.h_low
#print axioms PellWide.h_high
#print axioms PellWide.h_strict
#print axioms PellWide.h_anti
#print axioms PellWide.tip_in
#print axioms PellWide.stairs_closed
#print axioms PellWide.compact
#print axioms PellWide.up_left
#print axioms PellWide.star
#print axioms PellWide.jensen
#print axioms PellWide.convex_cap
#print axioms PellWide.convex_spike
#print axioms PellWide.jensen_gap
#print axioms PellWide.cross
#print axioms PellWide.covered
#print axioms PellWide.safe
#print axioms PellWide.band
#print axioms PellWide.half
#print axioms PellWide.every_band
#print axioms PellWide.midpoint_bound
#print axioms PellWide.weight_pos
#print axioms PellWide.weight_max
#print axioms PellWide.hole
#print axioms PellWide.out
#print axioms PellWide.integral
#print axioms PellWide.no_prefix
#print axioms PellWide.not_micp
#print axioms PellWide.all_bands_negative
#print axioms PellWide.fixed_denominators

namespace PellTail
open Lift PellMid PellWide
noncomputable section
set_option maxHeartbeats 2200000

/-- Throw away the first N steps but keep the full cap. -/
def cut (N : ℕ) : Set Plane := T ∩ (cap ∪ {p | p.1 ≤ t N})

lemma tip_tail {N i : ℕ} (e : N ≤ i) : PellWide.tip i ∈ cut N :=
  ⟨tip_in i,.inr (t_anti e)⟩

theorem compact (N : ℕ) : IsCompact (cut N) := by
  exact PellWide.compact.inter_right
    ((isClosed_le (continuous_fst.pow 2) continuous_snd).union
      (isClosed_le continuous_fst continuous_const))

lemma convex_left (N : ℕ) : Convex ℝ {p : Plane | p.1 ≤ t N} := by
  intro p hp q hq a b ha hb e
  change p.1 ≤ t N at hp
  change q.1 ≤ t N at hq
  change a*p.1+b*q.1 ≤ t N
  nlinarith only [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb,
    congrArg (· * t N) e]

theorem star (N : ℕ) : StarConvex ℝ (0,1) (cut N) := by
  rintro p ⟨hp,r|r⟩ a b ha hb e
  · exact ⟨PellWide.star hp ha hb e,
      .inl (convex_cap (by norm_num [cap]) r ha hb e)⟩
  · exact ⟨PellWide.star hp ha hb e,
      .inr (convex_left N (t_pos N).le r ha hb e)⟩

lemma index {N : ℕ} {p : Plane} (u : p ∈ cut N) (v : p ∉ cap) :
    ∃ i, N ≤ i ∧ p ∈ spike i := by
  obtain ⟨j,w,x⟩ := u.1.2.resolve_left v
  rcases le_total N j with h|h
  · exact ⟨j,h,w,x⟩
  · exact ⟨N,le_rfl,u.2.resolve_left v,(h_anti h).trans x⟩

theorem two (N : ℕ) {δ : ℝ} (pos : 0 < δ) (s : ∀ i ≥ N, loss i ≤ δ^2/2) :
    SafeBand (cut N) δ 2 := by
  classical
  let color : cut N → Fin 2 := fun p => if p.val ∈ cap then 0 else 1
  refine ⟨color,?_⟩
  intro p q same a b ha hb e
  have h : p.val ∈ cap ↔ q.val ∈ cap := by
    by_cases u : p.val ∈ cap <;> by_cases v : q.val ∈ cap <;> simp_all [color]
  have A := pos.le.trans ha
  have B := pos.le.trans hb
  by_cases u : p.val ∈ cap
  · have c := convex_cap u (h.mp u) A B e
    exact ⟨⟨box_convex p.property.1.1 q.property.1.1 A B e,.inl c⟩,.inl c⟩
  have v := mt h.mpr u
  refine ⟨?_,.inr (convex_left N (p.property.2.resolve_left u)
    (q.property.2.resolve_left v) A B e)⟩
  apply safe (N:=N) (p:=⟨p.val,p.property.1⟩) (q:=⟨q.val,q.property.1⟩)
    (some none) (index p.property u) (index q.property v) A B e
  intro i hi
  apply (s i hi).trans
  rw [sq]
  exact div_le_div_of_nonneg_right (mul_le_mul ha hb pos.le A) (by norm_num)

lemma room (N d : ℕ) : N + (denom (N+d))^d < size (N+d) := by
  let m := denom (N+d)
  have a : N+2 ≤ m := by unfold m denom; omega
  have g : m^d ≤ m^(N+d) := Nat.pow_le_pow_right (by omega) (by omega)
  have b : 1 ≤ m^(N+d) := Nat.one_le_pow _ _ (by omega)
  change N + m^d < m^(N+d+1)+1
  rw [pow_succ]
  nlinarith only [mul_le_mul a b (by omega : 0 ≤ 1) (by omega : 0 ≤ m),g,a,b,
    Nat.mul_le_mul_right (m^(N+d)) a,Nat.mul_le_mul_left N b]


lemma integral {r : ℕ} (d : ℕ) (u v : Witness r)
    (same : (fun k => PellWide.residue d (u k)) = (fun k => PellWide.residue d (v k))) :
    ∃ w : Witness r, embed w = (1-weight d) • embed u + weight d • embed v := by
  let m := denom d
  let w : Witness r := fun k => u k + (v k-u k)/(m:ℤ)
  refine ⟨w,?_⟩
  funext k
  have e := congrArg Fin.val (congrFun same k)
  change (u k % (m:ℤ)).toNat = (v k % (m:ℤ)).toNat at e
  have pos : 0 < (m:ℤ) := by unfold m denom; positivity
  have he : u k ≡ v k [ZMOD (m:ℤ)] := by
    change u k % (m:ℤ) = v k % (m:ℤ)
    have a := Int.emod_nonneg (u k) pos.ne'
    have b := Int.emod_nonneg (v k) pos.ne'
    omega
  have r : (m:ℤ) * (w k-u k) = v k-u k := by
    dsimp only [w]
    rw [add_sub_cancel_left]
    exact Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp he)
  have z : (m:ℝ)*((w k:ℝ)-(u k:ℝ)) = (v k:ℝ)-(u k:ℝ) := by exact_mod_cast r
  change (w k:ℝ) = (1-1/(m:ℝ))*(u k:ℝ)+(1/(m:ℝ))*(v k:ℝ)
  have nz : (m:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp
  linarith

theorem not_micp (N : ℕ) : ¬ MICP (cut N) := by
  rintro ⟨p,d,K,_,cv,rep⟩
  let D := N+d
  let n := (denom D)^d+1
  let f : Fin n → ℕ := fun i => N+i.val
  have mem' : ∀ i, PellWide.tip (f i) ∈ cut N := fun i => tip_tail (Nat.le_add_right N _)
  choose z y mem using fun i => (rep _).mp (mem' i)
  let code : Fin n → (Fin d → Fin (denom D)) :=
    fun i k => PellWide.residue D (z i k)
  have blocked : ∀ a b : Fin n, a < b → code a = code b → False := by
    intro a b lt same
    obtain ⟨w,ew⟩ := integral D (z a) (z b) same
    have m := cv (mem a) (mem b) (by linarith [weight_max D] : 0 ≤ 1-weight D)
      (weight_pos D).le (by ring)
    have lt' : f a < f b := Nat.add_lt_add_left (show a.val < b.val from lt) N
    have r : f a < size D := by
      have t : a.val ≤ denom D ^ d := Nat.le_of_lt_succ a.isLt
      exact lt_of_le_of_lt (Nat.add_le_add_left t N) (room N d)
    apply out D lt' r
    have bad : (1-weight D) • PellWide.tip (f a) + weight D • PellWide.tip (f b) ∈ cut N := by
      apply (rep _).mpr
      exact ⟨w,(1-weight D) • y a + weight D • y b,by rw [ew]; exact m⟩
    exact bad.1
  have inj : Function.Injective code := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (blocked i j h e).elim
    · exact h
    · exact (blocked j i h e.symm).elim
  have bound : n ≤ (denom D)^d := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
  exact (Nat.not_succ_le_self _) bound

theorem two_color_counterexample {δ : ℝ} (pos : 0 < δ) :
    ∃ X : Set Plane, X ⊆ T ∧ IsCompact X ∧ StarConvex ℝ (0,1) X ∧
      SafeBand X δ 2 ∧ ¬ MICP X := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/δ^2)
  refine ⟨cut (size k),Set.inter_subset_left,compact _,star _,two _ pos ?_,not_micp _⟩
  intro i hi
  apply (loss_tail hi).trans
  have klt : 8/δ^2 < (denom k:ℝ) := by
    apply hk.trans_le
    exact_mod_cast (show k ≤ denom k by unfold denom; omega)
  rw [div_lt_iff₀ (by positivity)] at klt
  rw [div_le_iff₀ (by unfold denom; positivity)]
  nlinarith

theorem two_color_grid (M : ℕ) (hM : 2 ≤ M) :
    ∃ X : Set Plane, IsCompact X ∧ StarConvex ℝ (0,1) X ∧ ¬ MICP X ∧
      ∃ c : X → Fin 2, ∀ p q : X, c p = c q →
      ∀ m k : ℕ, 0 < k → k < m → m ≤ M →
        ((k:ℝ)/m) • p.val + (1-(k:ℝ)/m) • q.val ∈ X := by
  have pos : 0 < M := by omega
  obtain ⟨X,_,a,b,⟨c,hc⟩,f⟩ := two_color_counterexample (δ:=1/(M:ℝ)) (by positivity)
  refine ⟨X,a,b,f,c,?_⟩
  intro p q same m k hk hkm hm
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m from hkm)
  have h3 : 0 < (m:ℝ) := by linarith
  have h4 := one_div_le_one_div_of_le h3 (show (m:ℝ) ≤ M by exact_mod_cast hm)
  apply hc p q same _ _ (h4.trans (div_le_div_of_nonneg_right h1 h3.le)) _ (by ring)
  apply h4.trans
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ h3]
  linarith

end
end PellTail

#print axioms PellTail.tip_tail
#print axioms PellTail.compact
#print axioms PellTail.convex_left
#print axioms PellTail.star
#print axioms PellTail.index
#print axioms PellTail.two
#print axioms PellTail.room
#print axioms PellTail.integral
#print axioms PellTail.not_micp
#print axioms PellTail.two_color_counterexample
#print axioms PellTail.two_color_grid

end CompactCounterexample
