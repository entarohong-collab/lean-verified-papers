module

public import Q1.ExternalTests

@[expose] public section


/-!
Optimal loss of a triplet in the three-test cone of A5.
All decisions are over integers. The positive root is specified by its two
exact inequalities, so no floating point or root approximation is used.
-/
namespace PellLoss
set_option maxHeartbeats 2600000

def dim (s c d : ℤ) : ℤ := 3*s+4*c+5*d
def cube (r s c d : ℤ) : ℤ :=
  c^3+3*c^2*d+6*c*d^2+2*d^3+3*s*(c+d)^2+3*d*s^2+s^3
  -3*(2*c-s)*r*(r+s)

def CeilRoot (r k : ℤ) : Prop := 0 < k ∧ (k-1)^2 < 2*r^2 ∧ 2*r^2 ≤ k^2

def Admissible (r s c d : ℤ) : Prop :=
  0 ≤ s ∧ 0 ≤ c ∧ 0 ≤ d ∧ r ≤ c+d ∧
  2*r*(r+s) ≤ c^2+d^2 ∧ 0 ≤ cube r s c d

lemma graph_gap (r s c d : ℤ) (hr : 0 < r) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (q : 2*r*(r+s) ≤ c^2+d^2) (h : 2*dim s c d ≤ 15*r)
    (branch : 2*d < c) : 3*d ≤ c ∧ 3*s ≤ c := by
  unfold dim at h
  have hm := mul_le_mul h (show 2*(3*s+4*c+5*d)+15*s ≤ 15*(r+s) by omega)
    (by positivity) (by positivity)
  have D : -97*c^2+320*c*d+432*c*s-25*d^2+540*d*s+252*s^2 ≤ 0 := by
    nlinarith only [q,hm]
  have u := mul_nonneg (show 0 ≤ c-2*d by omega) hd
  have t := mul_nonneg hc hs
  have v := mul_nonneg hd hs
  have z : 0 < c^2 := pow_pos (by omega) _
  constructor
  · by_contra! bad
    nlinarith only [D,u,t,v,z,sq_nonneg s,mul_le_mul_of_nonneg_left bad.le hc]
  · by_contra! bad
    nlinarith only [D,u,v,z,sq_nonneg s,mul_nonneg hc hd,mul_le_mul_of_nonneg_left bad.le hc]

lemma cubic_gap (r s c d : ℤ) (hr : 0 < r) (hs : 0 ≤ s) (hc : 0 < c)
    (hd : 0 ≤ d) (h : 2*dim s c d ≤ 15*r) (h3 : 3*d ≤ c) (h4 : 3*s ≤ c) :
    cube r s c d < 0 := by
  unfold dim at h
  have hm := mul_le_mul h (show 2*(3*s+4*c+5*d)+15*s ≤ 15*(r+s) by omega)
    (by positivity) (by positivity)
  have hb := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*c-s by omega)
  have hpol : 75*cube r s c d ≤
      -53*c^3-95*c^2*d-143*c^2*s+250*c*d^2+70*c*d*s-36*c*s^2+
        150*d^3+325*d^2*s+495*d*s^2+201*s^3 := by
    unfold cube; nlinarith only [hb]
  have d2 := pow_le_pow_left₀ (by omega : 0 ≤ 3*d) h3 2
  have d3 := pow_le_pow_left₀ (by omega : 0 ≤ 3*d) h3 3
  have s2 := pow_le_pow_left₀ (by omega : 0 ≤ 3*s) h4 2
  have ds := mul_le_mul h3 h4 (by omega) hc.le
  have a : 250*c*d^2+150*d^3 < 53*c^3 := by
    nlinarith only [d3,mul_le_mul_of_nonneg_left d2 hc.le,pow_pos hc 3]
  have b : 70*c*d+325*d^2+495*d*s+201*s^2 ≤ 143*c^2 := by
    nlinarith only [d2,s2,ds,mul_le_mul_of_nonneg_left h3 hc.le,sq_nonneg c]
  nlinarith only [hpol,a,mul_le_mul_of_nonneg_right b hs,
    mul_nonneg (sq_nonneg c) hd,mul_nonneg hc.le (sq_nonneg s)]

lemma headroom (r k : ℤ) (hr : 6 ≤ r) (root : CeilRoot r k) : 2*k ≤ 3*r := by
  by_contra! h
  have a : 3*r-1 ≤ 2*(k-1) := by omega
  have t := pow_le_pow_left₀ (show 0 ≤ 3*r-1 by omega) a 2
  nlinarith only [t, root.2.1,mul_nonneg (show 0 ≤ r-6 by omega) (show 0 ≤ r by omega)]

end PellLoss

namespace PellLoss
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def upto : ℕ → (ℤ → Bool) → Bool
| 0, f => f 0
| n+1, f => upto n f && f (↑n+1)

lemma upto_ok (n : ℕ) (f : ℤ → Bool) (h : upto n f = true) (x : ℤ)
    (l : 0 ≤ x) (u : x ≤ n) : f x = true := by
  induction n with
  | zero =>
    have e : x = 0 := by omega
    simpa [e, upto] using h
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    by_cases e : x = ↑n+1
    · rw [e]; exact h.2
    · exact ih h.1 (by omega)

def small (r k : ℤ) : Bool :=
  upto 10 fun c => upto 4 fun d => upto 13 fun s =>
    decide (c ≤ 2*d ∨ 5*k < dim s c d ∨ c^2+d^2 < 2*r*(r+s) ∨ cube r s c d < 0)

lemma small_cases (r k : ℤ) (hr : 0 < r) (hu : r ≤ 5) (root : CeilRoot r k) :
    k ≤ 8 ∧ small r k = true := by
  obtain ⟨hk,h1,h2⟩ := root
  interval_cases r
  all_goals
    first
    | have e : k = 2 := by nlinarith
    | have e : k = 3 := by nlinarith
    | have e : k = 5 := by nlinarith
    | have e : k = 6 := by nlinarith
    | have e : k = 8 := by nlinarith
  all_goals subst k; decide +kernel

lemma no_other_branch (r k s c d : ℤ) (hr : 0 < r) (root : CeilRoot r k)
    (ok : Admissible r s c d) (h : dim s c d ≤ 5*k) : c ≤ 2*d := by
  obtain ⟨hs,hc,hd,_,q,m⟩ := ok
  by_contra! branch
  by_cases hl : 6 ≤ r
  · have h' : 2*dim s c d ≤ 15*r := by have := headroom r k hl root; omega
    obtain ⟨e,f⟩ := graph_gap r s c d hr hs hc hd q h' branch
    exact (not_lt_of_ge m) (cubic_gap r s c d hr hs (by omega) hd h' e f)
  · obtain ⟨hk,u⟩ := small_cases r k hr (by omega) root
    unfold dim at h
    unfold small at u
    have a := upto_ok 10 _ u c hc (by omega)
    have b := upto_ok 4 _ a d hd (by omega)
    have t := upto_ok 13 _ b s hs (by omega)
    have t' : c ≤ 2*d ∨ 5*k < dim s c d ∨ c^2+d^2 < 2*r*(r+s) ∨ cube r s c d < 0 := of_decide_eq_true t
    unfold dim at t'
    omega

end PellLoss

namespace PellLoss
set_option maxHeartbeats 2000000

lemma box (r k s c d : ℤ) (hr : 0 < r) (root : CeilRoot r k)
    (ok : Admissible r s c d) (h : dim s c d ≤ 5*k) (hc2 : c ≤ 2*d) :
    (s=0 ∧ c=0 ∧ d=k) ∨ (s=0 ∧ c=1 ∧ d=k-1 ∧ (k-1)^2+1=2*r^2) := by
  obtain ⟨hs,hc,hd,_,q,_⟩ := ok
  unfold dim at h
  have q' : 2*r^2 ≤ c^2+d^2 := by nlinarith only [q,mul_nonneg hr.le hs]
  have f := root.2.1
  have l : 0 ≤ k-d := by omega
  have u : k-d ≤ 4 := by
    by_contra! big
    have a : 5*c ≤ 8*(k-d-1) := by omega
    have e : 0 ≤ k-d-1 := by omega
    nlinarith only [mul_le_mul_of_nonneg_right a hc, mul_le_mul_of_nonneg_right a e,
      mul_le_mul_of_nonneg_right hc2 e,sq_nonneg (k-d-1),q',f]
  have z : k-d ≤ 3 := by
    by_contra! e
    have w : k = d+4 := by omega
    rw [w] at f
    by_cases a : c ≤ 4
    · nlinarith only [q',f,mul_le_mul_of_nonneg_right a hc,hc2,hd]
    · have b : c = 5 := by omega
      rw [b] at q'
      nlinarith only [f,q',show 3 ≤ d by omega]
  have zz : k-d ≤ 2 := by
    by_contra! e
    have w : k = d+3 := by omega
    rw [w] at f
    have a : c ≤ 3 := by omega
    nlinarith only [q',f,mul_le_mul_of_nonneg_right a hc,hc2,a]
  have zzz : k-d ≤ 1 := by
    by_contra! e
    have w : k = d+2 := by omega
    rw [w] at f
    by_cases a : c ≤ 1
    · nlinarith only [q',f,pow_le_pow_left₀ hc a 2,hd]
    · have b : c = 2 := by omega
      rw [b] at q'
      have t : d ≤ 1 := by nlinarith only [q',f]
      have j : d = 1 := by omega
      rw [j] at q' f
      by_cases e' : r ≤ 1
      · nlinarith only [pow_le_pow_left₀ hr.le e' 2,f]
      · nlinarith only [pow_le_pow_left₀ (show (0:ℤ) ≤ 2 by decide) (show 2 ≤ r by omega) 2,q']
  by_cases a : k=d
  · left; omega
  · right
    have b : d = k-1 := by omega
    rw [b] at q'
    have t : c = 1 := by
      by_contra! g
      have : c = 0 := by omega
      rw [this] at q'
      nlinarith only [q',f]
    rw [t] at q'
    exact ⟨by omega,t,b,by omega⟩

def Pass (o r s c d : ℤ) : Prop :=
  Five.validZ o (-r) (r+s) c d = true ∧
  0 ≤ (Five.scoresZ o (-r) (r+s) c d).1 ∧
  0 ≤ (Five.scoresZ o (-r) (r+s) c d).2.1 ∧
  0 ≤ (Five.scoresZ o (-r) (r+s) c d).2.2

lemma bridge (r s c d : ℤ) (hr : 0 < r) :
    Pass 0 r s c d ↔ Admissible r s c d := by
  have l : Five.validZ 0 (-r) (r+s) c d = true ↔
      0 ≤ s ∧ 0 ≤ c ∧ 0 ≤ d ∧ r ≤ c+d := by
    unfold Five.validZ
    dsimp only
    rw [decide_eq_true_eq]
    simp only [abs_eq_max_neg]
    omega
  have t : Five.scoresZ 0 (-r) (r+s) c d =
      (0,c^2+d^2-2*r*(r+s),60*cube r s c d) := by
    simp only [Five.scoresZ,cube,Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩ <;> ring
  unfold Pass Admissible
  rw [l,t]
  simp only
  omega

end PellLoss

namespace PellLoss
set_option maxHeartbeats 2000000

def correction (r k : ℤ) : ℤ := if (k-1)^2+1 = 2*r^2 then 1 else 0
def best (r k : ℤ) : ℤ := 5*k-correction r k

theorem near (r k s c d : ℤ) (hr : 0 < r) (root : CeilRoot r k)
    (h : dim s c d ≤ 5*k) :
    Pass 0 r s c d ↔ (s=0 ∧ c=0 ∧ d=k) ∨
      (s=0 ∧ c=1 ∧ d=k-1 ∧ (k-1)^2+1=2*r^2) := by
  rw [bridge _ _ _ _ hr]
  constructor
  · intro ok
    exact box r k s c d hr root ok h (no_other_branch r k s c d hr root ok h)
  · obtain ⟨hk,_,hi⟩ := root
    have lt : r < k := by
      by_contra! h'
      nlinarith only [hi,pow_le_pow_left₀ hk.le h' 2,pow_pos hr 2]
    rintro (⟨rfl,rfl,ek⟩ | ⟨rfl,rfl,e,pell⟩)
    · subst d
      refine ⟨by omega,by omega,by omega,by omega,by nlinarith only [hi],?_⟩
      simp only [cube]
      nlinarith only [pow_pos hk 3]
    · have f : d^2+1=2*r^2 := by rw [e,pell]
      have hd : 1 ≤ d := by omega
      refine ⟨by omega,by omega,by omega,by omega,by nlinarith only [f],?_⟩
      unfold cube
      nlinarith only [f, hd, pow_nonneg (by omega : 0 ≤ d) 3,sq_nonneg d]

theorem optimal (r k s c d : ℤ) (hr : 0 < r) (root : CeilRoot r k) (p : Pass 0 r s c d) :
    best r k ≤ dim s c d ∧ (dim s c d = best r k ↔
        s=0 ∧ c=correction r k ∧ d=k-correction r k) := by
  by_cases h : dim s c d ≤ 5*k
  · have a := (near r k s c d hr root h).mp p
    unfold best correction dim
    split <;> omega
  · unfold dim at h
    unfold best correction dim
    split <;> omega

theorem attain (r k : ℤ) (hr : 0 < r) (root : CeilRoot r k) :
    Pass 0 r 0 (correction r k) (k-correction r k) ∧
    dim 0 (correction r k) (k-correction r k) = best r k := by
  constructor
  · apply (near r k _ _ _ hr root ?_).mpr
    · unfold correction; split <;> omega
    · unfold dim correction; split <;> omega
  · unfold best dim; ring

theorem exists_root (r : ℤ) (hr : 0 < r) : ∃ k, CeilRoot r k := by
  have a : ∃ n : ℕ, 2*r^2 ≤ (n:ℤ)^2 := by
    refine ⟨(2*r).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    nlinarith [sq_nonneg r]
  classical
  let n := Nat.find a
  have eq : 2*r^2 ≤ (n:ℤ)^2 := Nat.find_spec a
  have pos : 0 < (n:ℤ) := by
    by_contra! h
    have z : (n:ℤ) = 0 := by omega
    rw [z] at eq
    nlinarith only [eq,pow_pos hr 2]
  refine ⟨n,pos,?_,eq⟩
  have m := Nat.find_min a (m := n-1) (by change n-1 < n; omega)
  have ee : ((n-1:ℕ):ℤ) = (n:ℤ)-1 := by omega
  rw [ee] at m
  exact lt_of_not_ge m

theorem pell_next (r d : ℤ) (hr : 0 < r) (hd : 0 < d) (e : d^2+1=2*r^2) :
    let r' := 2*d+3*r
    let d' := 3*d+4*r
    r < r' ∧ 0 < d' ∧ d'^2+1 = 2*r'^2 ∧ CeilRoot r' (d'+1) ∧
      best r' (d'+1) = 5*d'+4 := by
  dsimp only
  have a : (3*d+4*r)^2+1 = 2*(2*d+3*r)^2 := by nlinarith only [e]
  refine ⟨by omega,by omega,a,⟨by omega,?_,?_⟩,?_⟩
  · nlinarith only [a]
  · nlinarith only [a,hr,hd]
  · unfold best correction
    rw [add_sub_cancel_right, ite_eq_left a]; ring

theorem slice (r c d : ℤ) (hr : 0 < r) (hc : 0 ≤ c) (hd : r ≤ d) :
    Pass 0 r 0 c d ↔ 2*r^2 ≤ c^2+d^2 := by
  rw [bridge _ _ _ _ hr]
  have m : 0 ≤ cube r 0 c d := by
    unfold cube
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hd 2) hc,
      pow_nonneg hc 3,mul_nonneg (sq_nonneg c) (hr.le.trans hd),pow_nonneg (hr.le.trans hd) 3]
  unfold Admissible
  have e : 2*r*(r+0)=2*r^2 := by ring
  rw [e]; omega

end PellLoss

namespace PellLoss
set_option maxHeartbeats 2200000

lemma basic (o r s c d : ℤ) (p : Pass o r s c d) :
    0 ≤ o ∧ 0 ≤ s ∧ 0 ≤ d ∧ r ≤ c+d ∧ 2*r*(r+s) ≤ o^2+c^2+d^2 := by
  obtain ⟨v,g,q,_⟩ := p
  unfold Five.validZ at v
  dsimp only at v
  rw [decide_eq_true_eq] at v
  simp only [abs_eq_max_neg] at v
  simp only [Five.scoresZ] at g q
  refine ⟨g,by omega,by omega,by omega,?_⟩
  nlinarith only [q]

theorem unrestricted (o r s c d : ℤ) (hr : 0 < r) (p : Pass o r s c d) :
    5*r ≤ o+dim s c d ∧ (o+dim s c d = 5*r ↔ o=r ∧ s=0 ∧ c=r ∧ d=0) := by
  obtain ⟨ho,hs,hd,hT,q⟩ := basic o r s c d p
  unfold dim
  by_cases h : o+(3*s+4*c+5*d) ≤ 5*r
  · have hc : 0 ≤ c := by omega
    have t : 0 ≤ c+d-r := by omega
    have e : o ≤ r-4*(c+d-r) := by omega
    have a := pow_le_pow_left₀ ho e 2
    have b := mul_le_mul_of_nonneg_right (show 4*(c+d-r) ≤ r by omega) t
    have z : r*(c+d-r) ≤ 0 := by
      nlinarith only [a,b,q,mul_nonneg hc hd,mul_nonneg hr.le hs]
    have u : c+d=r := by
      by_contra! j
      exact (not_lt_of_ge z) (mul_pos hr (show 0 < c+d-r by omega))
    have i : r ≤ o := by
      by_contra! bad
      have k : o^2 < r^2 := by nlinarith only [mul_pos (sub_pos.mpr bad) (show 0 < r+o by omega)]
      nlinarith only [q,congrArg (fun x : ℤ => x^2) u,k,mul_nonneg hc hd,mul_nonneg hr.le hs]
    omega
  · omega

theorem free_attain (r : ℤ) (hr : 0 < r) : Pass r r 0 r 0 ∧ r+dim 0 r 0=5*r := by
  have v : Five.validZ r (-r) (r+0) r 0 = true := by
    unfold Five.validZ
    dsimp only
    rw [decide_eq_true_eq]
    simp only [abs_eq_max_neg]
    omega
  have e : Five.scoresZ r (-r) (r+0) r 0 = (r,0,300*r^3) := by
    simp only [Five.scoresZ,Prod.mk.injEq]
    refine ⟨trivial,?_,?_⟩ <;> ring
  unfold Pass dim
  rw [e]
  exact ⟨⟨v,hr.le,le_rfl,by dsimp; positivity⟩,by ring⟩

theorem addition_failure :
    Pass 0 5 0 1 7 ∧ Pass 0 5 0 5 5 ∧ ¬Pass 0 10 0 6 12 ∧ ¬Pass 0 5 0 3 6 := by
  rw [slice _ _ _ (by decide) (by decide) (by decide),
      slice _ _ _ (by decide) (by decide) (by decide),
      slice _ _ _ (by decide) (by decide) (by decide),
      slice _ _ _ (by decide) (by decide) (by decide)]
  decide +kernel

theorem pell_prev (r d : ℤ) (hr : 1 < r) (hd : 0 < d) (e : d^2+1=2*r^2) :
    0 < 3*r-2*d ∧ 3*r-2*d < r ∧ 0 < 3*d-4*r ∧
      (3*d-4*r)^2+1=2*(3*r-2*d)^2 ∧
      2*(3*d-4*r)+3*(3*r-2*d)=r ∧ 3*(3*d-4*r)+4*(3*r-2*d)=d := by
  have m : 3 ≤ r := by
    by_contra! z
    have h : r = 2 := by omega
    rw [h] at e
    by_cases u : d ≤ 2
    · nlinarith only [e,pow_le_pow_left₀ hd.le u 2]
    · nlinarith only [e,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) (by omega : 3 ≤ d) 2]
  have a : 2*d < 3*r := by
    by_contra! h
    nlinarith only [pow_le_pow_left₀ (by omega : 0 ≤ 3*r) h 2,e,sq_nonneg r]
  have b : r < d := by
    by_contra! h
    nlinarith only [pow_le_pow_left₀ hd.le h 2,e,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) m 2]
  have c : 4*r < 3*d := by
    by_contra! h
    nlinarith only [pow_le_pow_left₀ (by omega : 0 ≤ 3*d) h 2,e,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) m 2]
  exact ⟨by omega,by omega,by omega,by nlinarith only [e],by ring,by ring⟩

end PellLoss

namespace PellLoss
set_option maxHeartbeats 1800000

/-- An inverse decision rule for degree budgets. -/
theorem budget (r q t : ℤ) (hr : 0 < r) (hq : 0 ≤ q) (ht : 0 ≤ t) (hu : t ≤ 4) :
    (∃ s c d, Pass 0 r s c d ∧ dim s c d ≤ 5*q+t) ↔
      2*r^2 ≤ q^2 + (if t=4 then 1 else 0) := by
  obtain ⟨k,root⟩ := exists_root r hr
  have hk := root.1
  have a := root.2.1
  have b := root.2.2
  have eq : (∃ s c d, Pass 0 r s c d ∧ dim s c d ≤ 5*q+t) ↔ best r k ≤ 5*q+t := by
    constructor
    · rintro ⟨s,c,d,p,h⟩
      exact (optimal _ _ _ _ _ hr root p).1.trans h
    · intro h
      obtain ⟨p,e⟩ := attain _ _ hr root
      exact ⟨_,_,_,p,e.le.trans h⟩
  rw [eq]
  unfold best correction
  rcases lt_trichotomy q (k-1) with l|l|l
  · have m := pow_le_pow_left₀ hq (show q ≤ k-2 by omega) 2
    have u : q^2+1 < 2*r^2 := by nlinarith only [a,m,show 2 ≤ k by omega]
    split <;> split <;> omega
  · rw [l]
    split <;> split <;> omega
  · have m := pow_le_pow_left₀ hk.le (show k ≤ q by omega) 2
    split <;> split <;> omega

theorem gap (r s c d : ℤ) (hr : 0 < r) (p : Pass 0 r s c d) :
    50*r^2 ≤ (dim s c d)^2 := by
  obtain ⟨k,root⟩ := exists_root r hr
  have hk := root.1
  have b := root.2.2
  have h := (optimal _ _ _ _ _ hr root p).1
  unfold best correction at h
  split at h
  next a =>
    have hh : 2 ≤ k := by
      by_contra! z
      have e : k=1 := by omega
      rw [e] at a
      omega
    nlinarith only [a,hh,pow_le_pow_left₀ (by omega : 0 ≤ 5*k-1) h 2]
  next =>
    nlinarith only [b,pow_le_pow_left₀ (by omega : 0 ≤ 5*k-0) h 2]

end PellLoss

namespace PellLoss
set_option maxHeartbeats 1400000

inductive Orbit : ℤ → ℤ → Prop where
  | start : Orbit 1 1
  | step {r d : ℤ} : Orbit r d → Orbit (2*d+3*r) (3*d+4*r)

theorem orbit_exact (r d : ℤ) : Orbit r d ↔ 0 < r ∧ 0 < d ∧ d^2+1=2*r^2 := by
  constructor
  · intro w
    induction w with
    | start => decide
    | step _ ih =>
      obtain ⟨a,b,c⟩ := ih
      exact ⟨by omega, by omega, by nlinarith only [c]⟩
  · suffices ∀ n : ℕ, ∀ x y : ℤ, x ≤ n → 0 < x → 0 < y → y^2+1=2*x^2 → Orbit x y by
      rintro ⟨a,b,c⟩
      exact this r.toNat r d (by omega) a b c
    intro n
    induction n with
    | zero => intro x y h hx; omega
    | succ n ih =>
      intro x y h a b c
      by_cases u : x=1
      · subst x
        have v : y=1 := by
          by_contra! w
          nlinarith only [c,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (show 2 ≤ y by omega) 2]
        subst y
        exact .start
      · obtain ⟨p,q,j,t,e,f⟩ := pell_prev x y (by omega) b c
        have v := Orbit.step (ih _ _ (by omega) p j t)
        rw [e,f] at v
        exact v

theorem exception_exact (r k : ℤ) (hr : 0 < r) (root : CeilRoot r k) :
    correction r k = 1 ↔ Orbit r (k-1) := by
  rw [orbit_exact]
  have h := root.1
  have b := root.2.2
  have m : 1 < k := by
    by_contra! z
    have e : k=1 := by omega
    rw [e] at b
    nlinarith only [b,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) (show 1 ≤ r by omega) 2]
  unfold correction
  split <;> omega

end PellLoss

namespace PellLoss
set_option maxHeartbeats 2200000

def Affordable (r N : ℤ) : Prop :=
  ∃ s c d, Pass 0 r s c d ∧ dim s c d ≤ N

def seq : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => let t := seq n
           (2*t.2+3*t.1, 3*t.2+4*t.1)

theorem seq_mem (i : ℕ) : Orbit (seq i).1 (seq i).2 := by
  induction i with
  | zero => exact .start
  | succ i ih => exact .step ih

theorem seq_strict : StrictMono (fun n => (seq n).2) := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨h,g,_⟩ := (orbit_exact _ _).mp (seq_mem i)
  change (seq i).2 < 3*(seq i).2+4*(seq i).1
  omega

theorem seq_odd (i : ℕ) : (seq i).1 % 2 = 1 ∧ (seq i).2 % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [seq]
    dsimp only
    omega

theorem seq_budget (i : ℕ) : Affordable (seq i).1 (5*(seq i).2+4) := by
  obtain ⟨h,g,e⟩ := (orbit_exact _ _).mp (seq_mem i)
  apply (budget _ _ 4 h g.le (by decide) le_rfl).mpr
  simpa using e.ge

lemma strictly_inside (r d u v : ℤ) (hr : 0 < r) (hu : 0 < u)
    (b : d^2+1=2*r^2) (c : v^2+1=2*u^2) (hne : d ≠ v) :
    (d+v)^2+4 < 2*(r+u)^2 := by
  have e : (1+d*v)^2 < (2*r*u)^2 := by
    have z : 0 < (d-v)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have t := congrArg₂ (fun x y : ℤ => x*y) b c
    nlinarith only [z,t]
  have k : 1+d*v < 2*r*u := by
    by_contra! h
    exact (not_le_of_gt e) (pow_le_pow_left₀ (by positivity : 0 ≤ 2*r*u) h 2)
  nlinarith only [k,b,c]

theorem midpoint_forbidden (i j : ℕ) (hne : i ≠ j) :
    ∃ a N : ℤ, 0 < a ∧ 0 < N ∧ 2*a = (seq i).1+(seq j).1 ∧
      2*N = (5*(seq i).2+4)+(5*(seq j).2+4) ∧ ¬ Affordable a N := by
  obtain ⟨hr,hd,f⟩ := (orbit_exact _ _).mp (seq_mem i)
  obtain ⟨hu,hv,g⟩ := (orbit_exact _ _).mp (seq_mem j)
  have ne : (seq i).2 ≠ (seq j).2 := fun e => hne (seq_strict.injective e)
  have z := strictly_inside _ _ _ _ hr hu f g ne
  have oi := seq_odd i
  have oj := seq_odd j
  let a := ((seq i).1+(seq j).1)/2
  let b := ((seq i).2+(seq j).2)/2
  have eq : 2*a=(seq i).1+(seq j).1 := by unfold a; omega
  have e : 2*b=(seq i).2+(seq j).2 := by unfold b; omega
  refine ⟨a,5*b+4,by omega,by omega,eq,by omega,?_⟩
  intro p
  have h := (budget a b 4 (by omega) (by omega) (by decide) le_rfl).mp p
  simp only [↓reduceIte] at h
  rw [← e,← eq] at z
  nlinarith only [z,h]

/-- In every finite coloring, two affordable pairs of the same color have
    an integral midpoint outside the affordable set. -/
theorem obstruction {κ : Type*} [Finite κ] (label : ℤ → ℤ → κ) :
    ∃ r n u m a N : ℤ, Affordable r n ∧ Affordable u m ∧ label r n = label u m ∧
      0 < a ∧ 0 < N ∧ 2*a=r+u ∧ 2*N=n+m ∧ ¬ Affordable a N := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => label (seq k).1 (5*(seq k).2+4))
  obtain ⟨a,N,h,g,s,t,no⟩ := midpoint_forbidden i j ne
  exact ⟨_,_,_,_,a,N,seq_budget i,seq_budget j,eq,h,g,s,t,no⟩

/-- Necessary lattice condition on a convex relation after projecting away
all continuous auxiliaries and restricting all remaining coordinates to integers. -/
def MidClosed (m : ℕ) (R : ℤ → ℤ → (Fin m → ℤ) → Prop) : Prop :=
  ∀ r n u k a N z w t, R r n z → R u k w → 2*a=r+u → 2*N=n+k →
      (∀ i, 2*t i=z i+w i) → R a N t

theorem no_lift (m : ℕ) (R : ℤ → ℤ → (Fin m → ℤ) → Prop) (closed : MidClosed m R) :
    ¬(∀ r n, 0 < r → 0 < n → (Affordable r n ↔ ∃ z, R r n z)) := by
  intro h
  classical
  have ex : ∀ i, ∃ z, R (seq i).1 (5*(seq i).2+4) z := by
    intro i
    obtain ⟨a,b,_⟩ := (orbit_exact _ _).mp (seq_mem i)
    exact (h _ _ a (by omega)).mp (seq_budget i)
  choose f hf using ex
  obtain ⟨i,j,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i k => decide (f i k % 2 = 0))
  obtain ⟨a,N,ha,hN,s,t,no⟩ := midpoint_forbidden i j ne
  apply no
  apply (h _ _ ha hN).mpr
  refine ⟨fun k => (f i k+f j k)/2, closed _ _ _ _ _ _ _ _ _ (hf i) (hf j) s t ?_⟩
  intro k
  have e := congrFun same k
  change decide (f i k % 2 = 0) = decide (f j k % 2 = 0) at e
  have e' : f i k % 2 = 0 ↔ f j k % 2 = 0 := by
    simpa using congrArg (fun v : Bool => v = true) e
  omega

end PellLoss

#print axioms PellLoss.graph_gap
#print axioms PellLoss.cubic_gap
#print axioms PellLoss.headroom
#print axioms PellLoss.small_cases
#print axioms PellLoss.no_other_branch
#print axioms PellLoss.box
#print axioms PellLoss.bridge
#print axioms PellLoss.near
#print axioms PellLoss.optimal
#print axioms PellLoss.attain
#print axioms PellLoss.exists_root
#print axioms PellLoss.pell_next
#print axioms PellLoss.slice
#print axioms PellLoss.basic
#print axioms PellLoss.unrestricted
#print axioms PellLoss.free_attain
#print axioms PellLoss.addition_failure
#print axioms PellLoss.pell_prev
#print axioms PellLoss.budget
#print axioms PellLoss.gap
#print axioms PellLoss.orbit_exact
#print axioms PellLoss.exception_exact
#print axioms PellLoss.seq_mem
#print axioms PellLoss.seq_strict
#print axioms PellLoss.seq_odd
#print axioms PellLoss.seq_budget
#print axioms PellLoss.strictly_inside
#print axioms PellLoss.midpoint_forbidden
#print axioms PellLoss.obstruction
#print axioms PellLoss.no_lift
