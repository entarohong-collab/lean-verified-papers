module

public import Q1.SharpLoss
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section


namespace Lift
set_option maxHeartbeats 1800000

abbrev Bits (b : ℕ) := Fin b → Bool
abbrev Code (b : ℕ) := Fin b → ℝ
abbrev Witness (b : ℕ) := Fin b → ℤ
variable {b : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {I : Type}

def embed (z : Witness b) : Code b := fun j => (z j : ℝ)
def tag (z : Bits b) : Witness b := fun j => if z j then 1 else 0

/-- The observed coordinates are integral data embedded by f. Only the
auxiliary integer coordinates are counted. All real auxiliaries may be projected out. -/
def Model (f : I → E) (D P : I → Prop) (b : ℕ) : Prop :=
  ∃ K : Set (E × Code b), Convex ℝ K ∧
    ∀ i, D i → (P i ↔ ∃ z : Witness b, (f i, embed z) ∈ K)

theorem project {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : I → E} {D P : I → Prop} {K : Set ((E × Code b) × F)}
    (conv : Convex ℝ K)
    (h : ∀ i, D i → (P i ↔ ∃ z : Witness b, ∃ y : F, ((f i,embed z),y) ∈ K)) :
    Model f D P b := by
  refine ⟨{x | ∃ y, (x,y) ∈ K}, ?_, h⟩
  rintro x ⟨y,hy⟩ u ⟨v,hv⟩ a d ha hd e
  exact ⟨a • y + d • v,conv hy hv ha hd e⟩

def parity (z : Witness b) : Bits b := fun j => decide (z j % 2 = 0)

theorem mid {K : Set (E × Code b)} (conv : Convex ℝ K) {x y t : E}
    {z w : Witness b} (hx : (x,embed z) ∈ K) (hy : (y,embed w) ∈ K)
    (p : parity z = parity w) (e : t = (1/2 : ℝ) • x + (1/2 : ℝ) • y) :
    ∃ u : Witness b, (t, embed u) ∈ K := by
  let u : Witness b := fun j => (z j+w j)/2
  have he : embed u = (1/2 : ℝ) • embed z + (1/2 : ℝ) • embed w := by
    funext j
    have a : z j % 2 = 0 ↔ w j % 2 = 0 := by
      simpa [parity] using congrArg (fun v : Bool => v = true) (congrFun p j)
    have q : 2*u j=z j+w j := by unfold u; omega
    have q' : 2*(u j:ℝ)=(z j:ℝ)+(w j:ℝ) := by exact_mod_cast q
    change (u j:ℝ) = (1/2 : ℝ)*(z j:ℝ)+(1/2 : ℝ)*(w j:ℝ)
    linarith
  refine ⟨u,?_⟩
  rw [e, he]
  exact conv hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem lower {f : I → E} {D P : I → Prop} {A : Type} [Fintype A]
    (M : Model f D P b) (g : A → I) (pass : ∀ i, D (g i) ∧ P (g i))
    (bad : ∀ i j, i ≠ j → ∃ t, D t ∧ ¬ P t ∧
       f t = (1/2 : ℝ) • f (g i)+(1/2 : ℝ) • f (g j)) :
    Fintype.card A ≤ 2^b := by
  obtain ⟨K,C,H⟩ := M
  choose z hz using fun i => (H (g i) (pass i).1).mp (pass i).2
  have inj : Function.Injective (fun i => parity (z i)) := by
    intro i j eq
    by_contra ne
    obtain ⟨t,d,n,e⟩ := bad i j ne
    exact n ((H t d).mpr (mid C (hz i) (hz j) eq e))
  simpa [Bits,Fintype.card_fun] using Fintype.card_le_of_injective _ inj

end Lift

namespace Lift
set_option maxHeartbeats 2400000
variable {b : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {I : Type}

lemma forceBit {a d x y : ℝ} (ha : 0 < a) (hd : 0 < d) (e : a+d=1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    {u : ℤ} (h : a*x+d*y=(u:ℝ)) : x=u ∧ y=u := by
  have l : (0:ℝ) ≤ u := by nlinarith only [h,mul_nonneg ha.le hx.1,mul_nonneg hd.le hy.1]
  have k : (u:ℝ) ≤ 1 := by nlinarith only [h,e,mul_le_mul_of_nonneg_left hx.2 ha.le,mul_le_mul_of_nonneg_left hy.2 hd.le]
  have z : u=0 ∨ u=1 := by
    have L : 0 ≤ u := by exact_mod_cast l
    have K : u ≤ 1 := by exact_mod_cast k
    omega
  rcases z with rfl|rfl
  · push_cast at h ⊢
    have s : a*x=0 ∧ d*y=0 := by
      constructor <;> nlinarith only [h,mul_nonneg ha.le hx.1,mul_nonneg hd.le hy.1]
    exact ⟨(mul_eq_zero.mp s.1).resolve_left ha.ne',(mul_eq_zero.mp s.2).resolve_left hd.ne'⟩
  · push_cast at h ⊢
    have s : a*(1-x)=0 ∧ d*(1-y)=0 := by
      constructor <;> nlinarith only [h,e,mul_nonneg ha.le (sub_nonneg.mpr hx.2),
        mul_nonneg hd.le (sub_nonneg.mpr hy.2)]
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp s.1).resolve_left ha.ne')).symm,
       (sub_eq_zero.mp ((mul_eq_zero.mp s.2).resolve_left hd.ne')).symm⟩

/-- At every integral label require membership in the corresponding
convex branch. At fractional non-vertices the cube alone suffices. -/
def tagged (S : Witness b → Set E) : Set (E × Code b) :=
  {x | (∀ j, 0 ≤ x.2 j ∧ x.2 j ≤ 1) ∧ ∀ z, x.2 = embed z → x.1 ∈ S z}

theorem tagged_convex (S : Witness b → Set E) (h : ∀ z, Convex ℝ (S z)) :
    Convex ℝ (tagged S) := by
  rintro ⟨x,v⟩ ⟨hx,hx'⟩ ⟨y,w⟩ ⟨hy,hy'⟩ a d ha hd e
  change (∀ j, 0 ≤ a*v j+d*w j ∧ a*v j+d*w j ≤ 1) ∧
    ∀ z, a • v+d • w=embed z → a • x+d • y ∈ S z
  change ∀ j, 0 ≤ v j ∧ v j ≤ 1 at hx
  change ∀ j, 0 ≤ w j ∧ w j ≤ 1 at hy
  constructor
  · intro j
    constructor
    · exact add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hd (hy j).1)
    · nlinarith only [e,mul_le_mul_of_nonneg_left (hx j).2 ha,mul_le_mul_of_nonneg_left (hy j).2 hd]
  intro z eq
  rcases ha.eq_or_lt with ez|pa
  · have ed : d=1 := by linarith
    simp only [← ez,ed,zero_smul,one_smul,zero_add] at eq ⊢
    exact hy' z eq
  rcases hd.eq_or_lt with ez|pd
  · have ea : a=1 := by linarith
    simp only [← ez,ea,zero_smul,one_smul,add_zero] at eq ⊢
    exact hx' z eq
  have r (j : Fin b) : v j = (z j:ℝ) ∧ w j = (z j:ℝ) :=
    forceBit pa pd e (hx j) (hy j) (congrFun eq j)
  exact h z (hx' z (funext fun j => (r j).1)) (hy' z (funext fun j => (r j).2)) ha hd e

theorem upper {f : I → E} {D P : I → Prop} {A : Type} [Fintype A]
    (space : Fintype.card A ≤ 2^b) (T : A → Set E) (ct : ∀ a, Convex ℝ (T a))
    (ok : ∀ i, D i → (P i ↔ ∃ a, f i ∈ T a)) : Model f D P b := by
  classical
  have sz : Fintype.card A ≤ Fintype.card (Bits b) := by simpa [Bits,Fintype.card_fun] using space
  obtain ⟨L⟩ := Function.Embedding.nonempty_of_card_le sz
  let S := fun z : Witness b => {x : E | ∃ a, z=tag (L a) ∧ x ∈ T a}
  have ci : Function.Injective (fun a => tag (L a)) := by
    intro i j e
    apply L.injective
    funext k
    have ee := congrFun e k
    change (if L i k then (1:ℤ) else 0) = (if L j k then 1 else 0) at ee
    cases hi : L i k <;> cases hj : L j k <;> simp [hi,hj] at ee ⊢
  have cs : ∀ z, Convex ℝ (S z) := by
    rintro z x ⟨i,hi,xi⟩ y ⟨j,hj,yj⟩ a d ha hd eq
    have h : i=j := ci (hi.symm.trans hj)
    subst j
    exact ⟨i,hi,ct i xi yj ha hd eq⟩
  refine ⟨tagged S,tagged_convex _ cs,?_⟩
  intro i h
  rw [ok i h]
  constructor
  · rintro ⟨a,p⟩
    refine ⟨tag (L a),?_,?_⟩
    · intro j
      change 0 ≤ (tag (L a) j:ℝ) ∧ (tag (L a) j:ℝ) ≤ 1
      cases e : L a j <;> norm_num [tag,e]
    · intro z e
      have ez : tag (L a) = z := by
        funext k
        have t : (tag (L a) k:ℝ) = (z k:ℝ) := congrFun e k
        exact_mod_cast t
      exact ⟨a,ez.symm,p⟩
  · rintro ⟨z,_,q⟩
    obtain ⟨a,_,v⟩ := q z rfl
    exact ⟨a,v⟩

theorem hide {f : I → E} {D P : I → Prop} (G : I → ℤ → Prop)
    (iff : ∀ i, D i → (P i ↔ ∃ q, G i q))
    (M : Model (fun t : I × ℤ => (f t.1,(t.2:ℝ))) (fun t => D t.1) (fun t => G t.1 t.2) b) :
    Model f D P (b+1) := by
  obtain ⟨K,h,c⟩ := M
  refine ⟨{x | ((x.1,x.2 0),fun j : Fin b => x.2 j.succ) ∈ K},?_,?_⟩
  · intro x hx y hy a d ha hd eq
    exact h hx hy ha hd eq
  intro i hD
  rw [iff i hD]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨z,hz⟩ := (c (i,q) hD).mp hq
    let w : Witness (b+1) := Fin.cons q z
    refine ⟨w,?_⟩
    change ((f i,(w 0:ℝ)),fun j : Fin b => (w j.succ:ℝ)) ∈ K
    simp only [w,Fin.cons_zero,Fin.cons_succ]
    exact hz
  · rintro ⟨z,hz⟩
    exact ⟨z 0,(c (i,z 0) hD).mpr ⟨fun j => z j.succ,hz⟩⟩
end Lift

namespace Lift
set_option maxHeartbeats 2400000

def box (T : ℕ) := Finset.Icc 1 T ×ˢ Finset.Icc 1 T
def good (T : ℕ) := (box T).filter fun p => Nat.Coprime p.1 p.2
def blocked (T : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | n+1 => blocked T n ∪ ((box (T/(n+2))).image fun p => ((n+2)*p.1,(n+2)*p.2))

lemma box_card (T : ℕ) : (box T).card = T^2 := by
  simp [box,Nat.card_Icc,pow_two]

lemma blocked_mem (T n k x y : ℕ) (hk : 2 ≤ k) (hu : k ≤ n+1)
    (h : (x,y) ∈ box (T/k)) : (k*x,k*y) ∈ blocked T n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocked,Finset.mem_union]
    by_cases e : k=n+2
    · subst k; exact .inr (Finset.mem_image.mpr ⟨(x,y),h,rfl⟩)
    · exact .inl (ih (by omega))

lemma split_box (T n : ℕ) (h : T ≤ n+1) : box T ⊆ good T ∪ blocked T n := by
  rintro ⟨x,y⟩ v
  rw [Finset.mem_union]
  by_cases p : Nat.Coprime x y
  · exact .inl (Finset.mem_filter.mpr ⟨v,p⟩)
  right
  simp only [box,Finset.mem_product,Finset.mem_Icc] at v
  let k := Nat.gcd x y
  have kx : k ∣ x := Nat.gcd_dvd_left x y
  have ky : k ∣ y := Nat.gcd_dvd_right x y
  have lo : 2 ≤ k := by
    have a : 0 < k := Nat.gcd_pos_of_pos_left y v.1.1
    have b : k ≠ 1 := p
    omega
  have hi : k ≤ n+1 := by have := Nat.le_of_dvd v.1.1 kx; omega
  obtain ⟨a,ea⟩ := kx
  obtain ⟨b,eb⟩ := ky
  have hk : 0 < k := by omega
  have ax : 1 ≤ a := by by_contra! g; rw [show a=0 by omega,mul_zero] at ea; omega
  have by' : 1 ≤ b := by by_contra! g; rw [show b=0 by omega,mul_zero] at eb; omega
  rw [ea,eb]
  apply blocked_mem T n k a b lo hi
  simp only [box,Finset.mem_product,Finset.mem_Icc]
  exact ⟨⟨ax,(Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; omega)⟩,
    by',(Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; omega)⟩

lemma count_step (T n : ℕ) :
    (blocked T (n+1)).card ≤ (blocked T n).card + (T/(n+2))^2 := by
  rw [blocked]
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (le_refl _) (Finset.card_image_le.trans (box_card _).le)

lemma count_bound (T n : ℕ) :
    4*(n+2)*(blocked T (n+1)).card + 4*T^2 ≤ 3*(n+2)*T^2 := by
  induction n with
  | zero =>
    have u := count_step T 0
    have z : (blocked T 0).card = 0 := rfl
    have a := Nat.pow_le_pow_left (Nat.div_mul_le_self T 2) 2
    rw [z,zero_add, show 0+2=2 by rfl] at u
    nlinarith only [u,a]
  | succ n ih =>
    have a := Nat.mul_le_mul_left (n+3) ih
    have u := Nat.mul_le_mul_left (4*(n+3)*(n+2)) (count_step T (n+1))
    have q := Nat.pow_le_pow_left (Nat.div_mul_le_self T (n+3)) 2
    have q' : (n+2)*(n+3)*(T/(n+3))^2 ≤ T^2 := by
      nlinarith only [q,Nat.zero_le ((n+3)*(T/(n+3))^2)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n+2 by omega)
    rw [show n+1+2=n+3 by omega] at u
    nlinarith only [a,u,q']

theorem coprime_many (T : ℕ) : T^2 ≤ 4*(good T).card := by
  have v := (Finset.card_le_card (split_box T (T+1) (by omega))).trans (Finset.card_union_le _ _)
  rw [box_card] at v
  have b : 4*(blocked T (T+1)).card ≤ 3*T^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < T+2 by omega)
    nlinarith only [count_bound T T,Nat.zero_le (T^2)]
  omega

end Lift

namespace Lift
set_option maxHeartbeats 2500000
open PellLoss
abbrev Triple := ℤ × ℤ × ℤ
abbrev V3 := ℝ × ℝ × ℝ
def pt (i : Triple) : V3 := (i.1,i.2.1,i.2.2)
def Window (D : ℕ) (i : Triple) : Prop :=
  0 < i.1 ∧ 0 ≤ i.2.1 ∧ i.1 ≤ i.2.2 ∧ 4*i.2.1+5*i.2.2 ≤ D
def Accept (i : Triple) : Prop := Pass 0 i.1 0 i.2.1 i.2.2
def CModel (D b : ℕ) := Model pt (Window D) Accept b
def pair (x y : V3) : ℝ := x.2.1*y.2.1+x.2.2*y.2.2-2*x.1*y.1

lemma pair_symm (x y : V3) : pair x y=pair y x := by unfold pair; ring

lemma halfspace (x : V3) : Convex ℝ {y | 0 ≤ pair x y} := by
  intro u hu v hv a b ha hb _
  change 0 ≤ pair x u at hu
  change 0 ≤ pair x v at hv
  change 0 ≤ pair x (a • u + b • v)
  have e : pair x (a • u + b • v) = a*pair x u + b*pair x v := by
    simp [pair,smul_eq_mul]; ring
  rw [e]; exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

lemma positive_hull {s : Set V3} (h : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ pair x y)
    (z : V3) (hz : z ∈ convexHull ℝ s) : 0 ≤ pair z z := by
  have a (x : V3) (hx : x ∈ s) : 0 ≤ pair x z :=
    convexHull_min (fun y hy => h x hx y hy) (halfspace x) hz
  exact convexHull_min (fun x hx => show 0 ≤ pair z x by rw [pair_symm]; exact a x hx)
    (halfspace z) hz

lemma small_det (D c d a b j : ℤ) (hD : 0 < D) (hd : 0 < d) (hb : 0 < b)
    (dD : d ≤ D) (bD : b ≤ D)
    (e : D*c/d=j) (g : D*a/b=j) : (c*b-d*a)^2 < d*b := by
  have x : j*d ≤ D*c := by rw [← e]; exact Int.ediv_mul_le _ hd.ne'
  have y : j*b ≤ D*a := by rw [← g]; exact Int.ediv_mul_le _ hb.ne'
  have x' := (Int.ediv_le_iff_le_mul hd).mp e.le
  have y' := (Int.ediv_le_iff_le_mul hb).mp g.le
  have s : D*(c*b-d*a) < d*b := by
    nlinarith only [mul_lt_mul_of_pos_right x' hb,mul_le_mul_of_nonneg_right y hd.le]
  have t : D* -(c*b-d*a) < d*b := by
    nlinarith only [mul_lt_mul_of_pos_right y' hd,mul_le_mul_of_nonneg_right x hb.le]
  have ac : D*|c*b-d*a| < d*b := by
    rcases le_total (c*b-d*a) 0 with hn|hn
    · rw [abs_of_nonpos hn]; exact t
    · rw [abs_of_nonneg hn]; exact s
  have u : |c*b-d*a| < d := by
    by_contra! w
    nlinarith only [ac,mul_le_mul_of_nonneg_left w hD.le,mul_le_mul_of_nonneg_left bD hd.le]
  have v : |c*b-d*a| < b := by
    by_contra! w
    nlinarith only [ac,mul_le_mul_of_nonneg_left w hD.le,mul_le_mul_of_nonneg_right dD hb.le]
  rw [← sq_abs, pow_two]
  exact (mul_le_mul_of_nonneg_right u.le (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left v hd)

lemma pairwise_int (r c d u a b : ℤ)
    (_hr : 0 < r) (hu : 0 < u) (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 < d) (hb : 0 < b)
    (h : 2*r^2 ≤ c^2+d^2) (g : 2*u^2 ≤ a^2+b^2) (s : (c*b-d*a)^2 < d*b) :
    2*r*u ≤ c*a+d*b := by
  by_contra! bad
  have k : c*a+d*b+1 ≤ 2*r*u := by omega
  have q := pow_le_pow_left₀ (by positivity : 0 ≤ c*a+d*b+1) k 2
  have m := mul_le_mul h g (by positivity) (by positivity)
  nlinarith only [s,q,m,mul_nonneg hc ha,mul_pos hd hb]

lemma accepted_iff {D : ℕ} {i : Triple} (h : Window D i) :
    Accept i ↔ 2*i.1^2 ≤ i.2.1^2+i.2.2^2 :=
  slice _ _ _ h.1 h.2.1 h.2.2.1

def bucket (D : ℕ) (i : Triple) : ℤ :=
  if i.2.1 ≥ i.2.2 then D else (D:ℤ)*i.2.1/i.2.2

lemma bucket_range {D : ℕ} {i : Triple} (h : Window D i) :
    0 ≤ bucket D i ∧ bucket D i ≤ D := by
  rcases i with ⟨r,c,d⟩
  change 0 < r ∧ 0 ≤ c ∧ r ≤ d ∧ 4*c+5*d ≤ (D:ℤ) at h
  simp only [bucket]
  split
  · omega
  · have p : 0 < d := by omega
    exact ⟨Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) p.le,
      (Int.ediv_le_iff_le_mul p).mpr (by nlinarith [mul_le_mul_of_nonneg_left (show c ≤ d by omega) (show (0:ℤ) ≤ D by omega)])⟩

lemma bucket_dot {D : ℕ} {i j : Triple} (hi : Window D i) (hj : Window D j)
    (pi : Accept i) (pj : Accept j) (e : bucket D i = bucket D j) :
    0 ≤ pair (pt i) (pt j) := by
  have h := (accepted_iff hi).mp pi
  have g := (accepted_iff hj).mp pj
  rcases i with ⟨r,c,d⟩
  rcases j with ⟨u,a,b⟩
  simp only [Window, bucket] at hi hj e h g
  obtain ⟨hr,hc,hd,de⟩ := hi
  obtain ⟨hu,ha,hb,be⟩ := hj
  have dp : 0 < d := by omega
  have bp : 0 < b := by omega
  have Dp : (0:ℤ) < D := by omega
  have lt (x y : ℤ) (p : 0 < y) (t : x < y) : (D:ℤ)*x/y < D := by
    apply (Int.ediv_lt_iff_lt_mul p).mpr
    exact mul_lt_mul_of_pos_left t Dp
  have res : 2*r*u ≤ c*a+d*b := by
    split at e <;> split at e
    · have t := mul_le_mul hd hb hu.le dp.le
      have v := mul_le_mul (show d ≤ c by omega) (show b ≤ a by omega) bp.le hc
      nlinarith only [t,v]
    · have := lt a b bp (by omega); omega
    · have := lt c d dp (by omega); omega
    · exact pairwise_int _ _ _ _ _ _ hr hu hc ha dp bp h g
        (small_det D c d a b _ Dp dp bp (by omega) (by omega) e rfl)
  change 0 ≤ (c:ℝ)*a+(d:ℝ)*b-2*(r:ℝ)*u
  exact sub_nonneg.mpr (by exact_mod_cast res)

def layer (D : ℕ) (j : Fin (D+1)) : Set V3 :=
  {x | ∃ i, Window D i ∧ Accept i ∧ bucket D i=j.val ∧ pt i=x}

theorem coeff_upper (D b : ℕ) (space : D+1 ≤ 2^b) : CModel D b := by
  apply upper (A:=Fin (D+1)) (by simpa using space)
    (fun j => convexHull ℝ (layer D j)) (fun _ => convex_convexHull _ _)
  intro i hi
  constructor
  · intro p
    obtain ⟨l,u⟩ := bucket_range hi
    let j : Fin (D+1) := ⟨(bucket D i).toNat,by omega⟩
    exact ⟨j,subset_convexHull ℝ _ ⟨i,hi,p,Int.toNat_of_nonneg l |>.symm,rfl⟩⟩
  · rintro ⟨j,e⟩
    have m : 0 ≤ pair (pt i) (pt i) := by
      refine positive_hull ?_ _ e
      rintro _ ⟨x,hx,px,bx,rfl⟩ _ ⟨y,hy,py,by',rfl⟩
      exact bucket_dot hx hy px py (bx.trans by'.symm)
    rw [accepted_iff hi]
    simp only [pair,pt,sub_nonneg] at m
    have w : 2*i.1*i.1 ≤ i.2.1*i.2.1+i.2.2*i.2.2 := by exact_mod_cast m
    nlinarith only [w]

end Lift

namespace Lift
open PellLoss
set_option maxHeartbeats 2600000

def R (x y : ℤ) := (x+3*y)^2+y^2
def C (x y : ℤ) := (x+3*y)^2-2*(x+3*y)*y-y^2
def W (x y : ℤ) := (x+3*y)^2+2*(x+3*y)*y-y^2
def doubled (p : ℕ × ℕ) : Triple :=
  (2*R p.1 p.2, 2*C p.1 p.2, 2*W p.1 p.2)
def center (p q : ℕ × ℕ) : Triple :=
  (R p.1 p.2+R q.1 q.2, C p.1 p.2+C q.1 q.2,W p.1 p.2+W q.1 q.2)

lemma boundary (x y : ℤ) : C x y^2+W x y^2=2*R x y^2 := by
  unfold R C W; ring

lemma boundary_good {T D : ℕ} (bound : 512*T^2 ≤ D) {p : ℕ × ℕ} (h : p ∈ good T) :
    Window D (doubled p) ∧ Accept (doubled p) := by
  obtain ⟨x,y⟩ := p
  simp only [good,Finset.mem_filter,box,Finset.mem_product,Finset.mem_Icc] at h
  have a : (1:ℤ) ≤ x := by omega
  have b : (1:ℤ) ≤ y := by omega
  have xT : (x:ℤ) ≤ T := by omega
  have yT : (y:ℤ) ≤ T := by omega
  have s : 512*(T:ℤ)^2 ≤ D := by exact_mod_cast bound
  have j : Window D (doubled (x,y)) := by
    simp only [Window,doubled,C,W,R]
    have m := mul_nonneg (by omega : (0:ℤ) ≤ x) (by omega : (0:ℤ) ≤ y)
    have k := mul_le_mul xT yT (by omega) (by omega)
    have g := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ x) xT 2
    have f := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ y) yT 2
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith only [sq_nonneg ((x:ℤ)+3*y),pow_pos (show (0:ℤ) < y by omega) 2]
    · nlinarith only [m,sq_nonneg (x:ℤ),sq_nonneg (y:ℤ)]
    · nlinarith only [m,sq_nonneg (y:ℤ)]
    · nlinarith only [s,k,g,f,sq_nonneg (T:ℤ)]
  refine ⟨j,(accepted_iff j).mpr ?_⟩
  simp only [doubled]
  nlinarith only [boundary (x:ℤ) y]

lemma diff_ratios {T : ℕ} {p q : ℕ × ℕ} (hp : p ∈ good T) (hq : q ∈ good T)
    (ne : p ≠ q) : (p.1:ℤ)*q.2-(q.1:ℤ)*p.2 ≠ 0 := by
  intro eq
  have e : p.1*q.2=q.1*p.2 := by exact_mod_cast sub_eq_zero.mp eq
  simp only [good,Finset.mem_filter,box,Finset.mem_product,Finset.mem_Icc] at hp hq
  have x : p.1 ∣ q.1 := hp.2.dvd_of_dvd_mul_right (e ▸ dvd_mul_right p.1 q.2)
  have y : q.1 ∣ p.1 := hq.2.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right q.1 p.2)
  have s := Nat.dvd_antisymm x y
  rw [← s] at e
  exact ne (Prod.ext s (Nat.eq_of_mul_eq_mul_left hp.1.1.1 e).symm)

lemma center_gap (x y a b : ℤ) :
    2*(R x y+R a b)^2-(C x y+C a b)^2-(W x y+W a b)^2=8*(x*b-a*y)^2 := by
  unfold R C W; ring

lemma center_window {D : ℕ} {p q : ℕ × ℕ} (h : Window D (doubled p)) (k : Window D (doubled q)) :
    Window D (center p q) := by
  simp only [Window,center,doubled] at *
  omega

lemma center_bad {D T : ℕ} (space : 512*T^2 ≤ D) {p q : ℕ × ℕ}
    (hp : p ∈ good T) (hq : q ∈ good T) (ne : p ≠ q) :
    Window D (center p q) ∧ ¬ Accept (center p q) ∧
      pt (center p q)=(1/2:ℝ) • pt (doubled p)+(1/2:ℝ) • pt (doubled q) := by
  have h := center_window (boundary_good space hp).1 (boundary_good space hq).1
  refine ⟨h,?_,?_⟩
  · rw [accepted_iff h]
    have u := sq_pos_of_ne_zero (diff_ratios hp hq ne)
    have a := center_gap p.1 p.2 q.1 q.2
    simp only [center]
    linarith only [u,a]
  · ext <;> simp [pt,center,doubled]

theorem coeff_lower {D b T : ℕ} (space : 512*T^2 ≤ D) (M : CModel D b) :
    T^2 ≤ 4*2^b := by
  classical
  have g : Fintype.card (↥(good T)) ≤ 2^b := by
    apply lower M (fun p : ↥(good T) => doubled p.val) (fun p => boundary_good space p.property)
    intro i j ne
    exact ⟨center i.val j.val,center_bad space i.property j.property (fun e => ne (Subtype.ext e))⟩
  rw [Fintype.card_coe] at g
  exact (coprime_many T).trans (Nat.mul_le_mul_left _ g)

end Lift

namespace Lift
open PellLoss
set_option maxHeartbeats 2300000
abbrev Input := ℤ × ℤ
def xy (x : Input) : ℝ × ℝ := (x.1,x.2)
def within (D : ℕ) (x : Input) := 0 < x.1 ∧ 0 < x.2 ∧ x.2 ≤ D
def okay (x : Input) := Affordable x.1 x.2
def BModel (D b : ℕ) := Model xy (within D) okay b
def cost (i : ℕ) : ℤ := 5*(seq i).2+4
def special (i : ℕ) : Input := ((seq i).1, cost i)
def Cut (D m : ℕ) : Prop := ∀ i, cost i ≤ D ↔ i<m

lemma orbit_seq {r d : ℤ} (h : Orbit r d) : ∃ i, seq i=(r,d) := by
  induction h with
  | start => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨i,e⟩ := ih
    exact ⟨i+1,by rw [seq,e]⟩

lemma cost_growth (i : ℕ) : (2:ℤ)^i ≤ cost i ∧ cost i ≤ 2^(4*(i+1)) := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨p,q,e⟩ := (orbit_exact _ _).mp (seq_mem i)
    have b : (seq i).1 ≤ (seq i).2 := by
      by_contra! bad
      nlinarith only [e,pow_le_pow_left₀ (show 0 ≤ (seq i).2+1 by omega)
        (show (seq i).2+1 ≤ (seq i).1 by omega) 2,q,sq_nonneg (seq i).1]
    have g : 2*cost i ≤ cost (i+1) ∧ cost (i+1) ≤ 16*cost i := by
      unfold cost
      rw [seq]
      dsimp only
      omega
    rw [pow_succ,show 4*(i+1+1) = 4*(i+1)+4 by omega,pow_add]
    norm_num
    omega

theorem cut_exists (D : ℕ) : ∃ m, Cut D m := by
  have e : ∃ i, (D:ℤ) < cost i := by
    refine ⟨Nat.log 2 D + 1, lt_of_lt_of_le ?_ (cost_growth _).1⟩
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  let m := Nat.find e
  have me : (D:ℤ) < cost m := Nat.find_spec e
  refine ⟨m,?_⟩
  intro i
  constructor
  · intro h
    by_contra! l
    have a : (seq m).2 ≤ (seq i).2 := seq_strict.monotone l
    exact (not_le_of_gt me) (le_trans (show cost m ≤ cost i by unfold cost; omega) h)
  · intro h
    exact le_of_not_gt (Nat.find_min e h)

theorem budget_lower {D m b : ℕ} (c : Cut D m) (M : BModel D b) : m ≤ 2^b := by
  have pass (i : Fin m) : within D (special i) ∧ okay (special i) := by
    obtain ⟨p,q,_⟩ := (orbit_exact _ _).mp (seq_mem i)
    exact ⟨⟨p,show 0 < 5*(seq i).2+4 by omega,(c _).mpr i.isLt⟩,seq_budget i⟩
  change m ≤ 2^b
  rw [← Fintype.card_fin m]
  apply lower M (fun i : Fin m => special i) pass
  intro i j ne
  obtain ⟨a,N,h,k,u,v,r⟩ := midpoint_forbidden i j (fun e => ne (Fin.ext e))
  have l := (c _).mpr i.isLt
  have t := (c _).mpr j.isLt
  unfold cost at l t
  refine ⟨(a,N),⟨h,k,show N ≤ D by omega⟩,r,?_⟩
  have e : 2*(a:ℝ) = ((seq i).1:ℝ)+((seq j).1:ℝ) := by exact_mod_cast u
  have f : 2*(N:ℝ) = (5*((seq i).2:ℝ)+4)+(5*((seq j).2:ℝ)+4) := by exact_mod_cast v
  ext <;> simp [xy,special,cost] <;> linarith

def G (x : Input) (q : ℤ) : Prop :=
  5*q ≤ x.2 ∧ x.2 ≤ 5*q+4 ∧ (2*x.1^2 ≤ q^2 ∨ (x.2=5*q+4 ∧ q^2+1=2*x.1^2))

lemma budget_split {D : ℕ} (x : Input) (h : within D x) : okay x ↔ ∃ q, G x q := by
  unfold okay G
  unfold within at h
  constructor
  · intro a
    let q := x.2/5
    have l : 5*q ≤ x.2 ∧ x.2 ≤ 5*q+4 := by unfold q; omega
    have z := (budget x.1 q (x.2-5*q) h.1 (by omega) (by omega) (by omega)).mp
    rw [show 5*q+(x.2-5*q)=x.2 by omega] at z
    have zz := z a
    refine ⟨q,l.1,l.2,?_⟩
    split at zz <;> omega
  · rintro ⟨q,l,u,w⟩
    have z := (budget x.1 q (x.2-5*q) h.1 (by omega) (by omega) (by omega)).mpr
    rw [show 5*q+(x.2-5*q)=x.2 by omega] at z
    apply z
    split <;> omega

abbrev VQ := (ℝ × ℝ) × ℝ
def regular : Set VQ :=
  {v | 5*v.2 ≤ v.1.2 ∧ v.1.2 ≤ 5*v.2+4 ∧ Real.sqrt 2 * v.1.1 ≤ v.2}

lemma regular_convex : Convex ℝ regular := by
  rintro ⟨⟨r,H⟩,q⟩ ⟨l,u,v⟩ ⟨⟨s,N⟩,w⟩ ⟨j,k,m⟩ a d ha hd e
  simp only [regular,Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] at *
  refine ⟨?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left l ha,mul_le_mul_of_nonneg_left j hd]
  · nlinarith only [mul_le_mul_of_nonneg_left u ha,mul_le_mul_of_nonneg_left k hd,e]
  · nlinarith only [mul_le_mul_of_nonneg_left v ha,mul_le_mul_of_nonneg_left m hd]

lemma regular_ok (x : Input) (q : ℤ) (h : 0 < x.1) (h' : 0 < x.2) :
    (xy x,(q:ℝ)) ∈ regular ↔ 5*q ≤ x.2 ∧ x.2 ≤ 5*q+4 ∧ 2*x.1^2 ≤ q^2 := by
  have hr : (0:ℝ) < x.1 := by exact_mod_cast h
  have r : 0 ≤ Real.sqrt 2 * x.1 := by positivity
  have e : (Real.sqrt 2 * (x.1:ℝ))^2 = 2*(x.1:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change (5*(q:ℝ) ≤ x.2 ∧ (x.2:ℝ) ≤ 5*q+4 ∧ Real.sqrt 2*(x.1:ℝ) ≤ q) ↔ _
  constructor
  · rintro ⟨l,u,k⟩
    have t := pow_le_pow_left₀ r k 2
    rw [e] at t
    exact ⟨by exact_mod_cast l,by exact_mod_cast u,by exact_mod_cast t⟩
  · rintro ⟨l,u,k⟩
    refine ⟨by exact_mod_cast l,by exact_mod_cast u,?_⟩
    have t : 2*(x.1:ℝ)^2 ≤ (q:ℝ)^2 := by exact_mod_cast k
    have z : (0:ℝ) ≤ q := by exact_mod_cast (show 0 ≤ q by omega)
    nlinarith only [e,t,r,z]

def branch (m : ℕ) : Option (Fin m) → Set VQ
  | none => regular
  | some j => {(xy (special j),((seq j).2:ℝ))}

theorem budget_upper {D m b : ℕ} (c : Cut D m) (space : m+1 ≤ 2^b) : BModel D (b+1) := by
  apply hide G (fun i h => budget_split i h)
  apply upper (A:=Option (Fin m)) (by simpa using space) (branch m) ?_
  · rintro ⟨x,q⟩ h
    change within D x at h
    change G x q ↔ ∃ j, (xy x,(q:ℝ)) ∈ branch m j
    constructor
    · rintro ⟨l,u,w|⟨t,z⟩⟩
      · exact ⟨none,(regular_ok x q h.1 h.2.1).mpr ⟨l,u,w⟩⟩
      · have qp : 0 < q := by
          have : 0 ≤ q := by have := h.2.1; omega
          by_contra! bad
          rw [show q=0 by omega] at z
          omega
        obtain ⟨i,p⟩ := orbit_seq ((orbit_exact _ _).mpr ⟨h.1,qp,z⟩)
        have cd : cost i ≤ D := by unfold cost; rw [p]; change 5*q+4 ≤ (D:ℤ); rw [← t]; exact h.2.2
        refine ⟨some ⟨i,(c i).mp cd⟩,?_⟩
        change (xy x,(q:ℝ)) = (xy (special i),((seq i).2:ℝ))
        simp [special,xy,cost,p,t]
    · rintro ⟨_|j,v⟩
      · obtain ⟨l,u,k⟩ := (regular_ok x q h.1 h.2.1).mp v
        exact ⟨l,u,.inl k⟩
      · change (xy x,(q:ℝ)) = (xy (special j),((seq j).2:ℝ)) at v
        have a : x.1 = (seq j).1 := by
          have e : (x.1:ℝ)=((seq j).1:ℝ) := congrArg (fun p : VQ => p.1.1) v
          exact_mod_cast e
        have s : x.2 = cost j := by
          have e : (x.2:ℝ)=(cost j:ℝ) := congrArg (fun p : VQ => p.1.2) v
          exact_mod_cast e
        have w : q = (seq j).2 := by
          have e : (q:ℝ)=((seq j).2:ℝ) := congrArg Prod.snd v
          exact_mod_cast e
        have z := ((orbit_exact _ _).mp (seq_mem j)).2.2
        unfold G
        rw [a,s,w]
        unfold cost
        omega
  · intro j
    cases j with
    | none => exact regular_convex
    | some j =>
      change Convex ℝ ({(xy (special j),((seq j).2:ℝ))} : Set VQ)
      exact convex_singleton _

end Lift

namespace Lift
set_option maxHeartbeats 1900000

def Minimal (F : ℕ → Prop) (b : ℕ) : Prop :=
  F b ∧ ∀ n, F n → b ≤ n

lemma least {F : ℕ → Prop} {n : ℕ} (h : F n) : ∃ b, Minimal F b := by
  classical
  have e : ∃ j, F j := ⟨n,h⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ k => Nat.find_min' e k⟩

lemma below_power {D n : ℕ} (h : 0 < D) (t : D < 2^n) : Nat.log 2 D < n := by
  by_contra! q
  exact (not_le_of_gt t) ((Nat.le_log_iff_pow_le (by decide : 1 < 2) h.ne').mp q)

theorem count_pell {D m : ℕ} (h : 0 < D) (c : Cut D m) :
    m ≤ Nat.log 2 D + 1 ∧ Nat.log 2 D < 4*(m+1) := by
  have a : (D:ℤ) < cost m := lt_of_not_ge (fun t => (Nat.lt_irrefl m) ((c m).mp t))
  have b : D < 2^(4*(m+1)) := by exact_mod_cast a.trans_le (cost_growth m).2
  refine ⟨?_, below_power h b⟩
  by_contra! g
  have e := (c (Nat.log 2 D+1)).mpr (by omega)
  have k : 2^(Nat.log 2 D+1) ≤ D := by exact_mod_cast (cost_growth _).1.trans e
  have f := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  omega

theorem budget_exact_window {D m : ℕ} (c : Cut D m) :
    ∃ b, Minimal (BModel D) b ∧ Nat.clog 2 m ≤ b ∧ b ≤ Nat.clog 2 (m+1)+1 := by
  have a := budget_upper c (Nat.le_pow_clog (by decide : 1 < 2) (m+1))
  obtain ⟨b,h⟩ := least a
  exact ⟨b,h,(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (budget_lower c h.1),h.2 _ a⟩

theorem budget_rank (D : ℕ) (h : 2 ≤ D) :
    ∃ b, Minimal (BModel D) b ∧ Nat.log 2 (Nat.log 2 D) ≤ b+2 ∧
      b ≤ Nat.log 2 (Nat.log 2 D)+3 := by
  obtain ⟨m,c⟩ := cut_exists D
  obtain ⟨b,k,_,_⟩ := budget_exact_window c
  obtain ⟨l,u⟩ := count_pell (by omega : 0 < D) c
  have a := budget_lower c k.1
  have t : 1 ≤ Nat.log 2 D := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h
  have j : 0 < 2^b := Nat.two_pow_pos b
  refine ⟨b,k,?_,?_⟩
  · have g : Nat.log 2 D < 2^(b+3) := by rw [pow_add]; omega
    have r := below_power (by omega : 0 < Nat.log 2 D) g
    omega
  · have r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 D)
    have d : m+1 ≤ 2^(Nat.log 2 (Nat.log 2 D)+2) := by
      rw [show Nat.log 2 (Nat.log 2 D)+2 = (Nat.log 2 (Nat.log 2 D)).succ+1 by omega,pow_succ]
      omega
    exact k.2 _ (budget_upper c d)

theorem coeff_rank (D : ℕ) (h : 0 < D) :
    ∃ b, Minimal (CModel D) b ∧ Nat.log 2 D ≤ b+12 ∧ b ≤ Nat.log 2 D+1 := by
  have a : CModel D (Nat.log 2 D+1) :=
    coeff_upper _ _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D)
  obtain ⟨b,k⟩ := least a
  let T := Nat.sqrt (D/512)
  have t : 512*T^2 ≤ D := by
    rw [mul_comm]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 512)).mp
    rw [pow_two]
    exact Nat.sqrt_le _
  have r : D < 512*((T+1)*(T+1)) := by
    have q : D/512 < (T+1)*(T+1) := Nat.lt_succ_sqrt _
    omega
  have u := coeff_lower t k.1
  have j : 0 < 2^b := Nat.two_pow_pos b
  have g : D < 2^(b+13) := by
    rw [pow_add]
    have z : (T+1)*(T+1) ≤ 2*T^2+2 := by
      by_cases ht : T < 2
      · have hh : T=0 ∨ T=1 := by omega
        rcases hh with h0|h0 <;> rw [h0] <;> decide
      · nlinarith only [Nat.mul_le_mul_left T (show 2 ≤ T by omega)]
    norm_num
    omega
  have w := below_power h g
  exact ⟨b,k,by omega,k.2 _ a⟩

theorem global_coeff (b : ℕ) : ¬ ∀ D, CModel D b := by
  intro h
  obtain ⟨n,k,l,_⟩ := coeff_rank (2^(b+13)) (by positivity)
  have a := k.2 _ (h _)
  have z : b+13 ≤ Nat.log 2 (2^(b+13)) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity)).mpr le_rfl
  omega

theorem global_budget (b : ℕ) : ¬ ∀ D, BModel D b := by
  intro h
  have y : 0 < 2^(b+3) := Nat.two_pow_pos _
  have p : 2 ≤ 2^(2^(b+3)) :=
    show (2:ℕ)^1 ≤ 2^(2^(b+3)) from Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2^(b+3) by omega)
  obtain ⟨n,k,l,_⟩ := budget_rank _ p
  have a := k.2 _ (h _)
  have t : 2^(b+3) ≤ Nat.log 2 (2^(2^(b+3))) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity)).mpr le_rfl
  have z : b+3 ≤ Nat.log 2 (Nat.log 2 (2^(2^(b+3)))) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr t
  omega

end Lift

#print axioms Lift.project
#print axioms Lift.mid
#print axioms Lift.lower
#print axioms Lift.forceBit
#print axioms Lift.tagged_convex
#print axioms Lift.upper
#print axioms Lift.hide
#print axioms Lift.box_card
#print axioms Lift.blocked_mem
#print axioms Lift.split_box
#print axioms Lift.count_step
#print axioms Lift.count_bound
#print axioms Lift.coprime_many
#print axioms Lift.pair_symm
#print axioms Lift.halfspace
#print axioms Lift.positive_hull
#print axioms Lift.small_det
#print axioms Lift.pairwise_int
#print axioms Lift.accepted_iff
#print axioms Lift.bucket_range
#print axioms Lift.bucket_dot
#print axioms Lift.coeff_upper
#print axioms Lift.boundary
#print axioms Lift.boundary_good
#print axioms Lift.diff_ratios
#print axioms Lift.center_gap
#print axioms Lift.center_window
#print axioms Lift.center_bad
#print axioms Lift.coeff_lower
#print axioms Lift.orbit_seq
#print axioms Lift.cost_growth
#print axioms Lift.cut_exists
#print axioms Lift.budget_lower
#print axioms Lift.budget_split
#print axioms Lift.regular_convex
#print axioms Lift.regular_ok
#print axioms Lift.budget_upper
#print axioms Lift.least
#print axioms Lift.below_power
#print axioms Lift.count_pell
#print axioms Lift.budget_exact_window
#print axioms Lift.budget_rank
#print axioms Lift.coeff_rank
#print axioms Lift.global_coeff
#print axioms Lift.global_budget
