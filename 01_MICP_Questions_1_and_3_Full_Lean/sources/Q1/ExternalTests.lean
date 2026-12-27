module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-!
# External powers of locally genuine characters

Spin.integer_criterion and Five.exact_three are unconditional implications from numerical hypotheses.
Spin.subgroup_criterion and Five.subgroup_three include the explicit finite-target inputs.
ExtTest.quotient_spin and ExtTest.quotient_five apply to any finite group mapping onto that target.
-/

/-!
Inequalities for products of two conjugate values. All exponents are unbounded.
No numerical interval evaluation is used.
-/
namespace Spin
set_option maxHeartbeats 1800000

theorem endpoints {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r s : ℕ) :
    x^r*y^s + y^r*x^s ≤ x^(r+s)+y^(r+s) := by
  rw [pow_add, pow_add]
  rcases le_total x y with h | h
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h r))
      (sub_nonneg.mpr (pow_le_pow_left₀ hx h s))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h r))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy h s))]

private theorem cube_increasing {x y : ℝ} (h : x ≤ y) : x^3 ≤ y^3 := by
  have hq : 0 ≤ x^2+x*y+y^2 := by nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hq]

theorem fourth {u w S : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (h : 24*u ≤ 1+20*w) (hS : S ≤ 1/4 + 2*u) :
    12*u*S ≤ 1+20*w^2 := by
  have t := mul_le_mul_of_nonneg_left hS hu
  by_cases hs : 24*u ≤ 1
  · nlinarith only [t, hs, hu, mul_le_mul_of_nonneg_right hs hu, sq_nonneg w]
  have hh := pow_le_pow_left₀ (show 0 ≤ 24*u-1 by linarith) (show 24*u-1 ≤ 20*w by linarith) 2
  have pos := mul_nonneg (show 0 ≤ 1-4*u by linarith) (show 0 ≤ 21-24*u by linarith)
  nlinarith only [t, hh, pos]

theorem sixth {u w S : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (h : 24*u ≤ 1+20*w) (h0 : 0 ≤ S) (hS : S ≤ 1/4+2*u) :
    12*u*(S^2-2*u^2) ≤ 1+20*w^3 := by
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hS 2) hu
  have hh := cube_increasing (show 24*u-1 ≤ 20*w by linarith)
  have pos := mul_nonneg (show 0 ≤ 1-4*u by linarith)
    (show 0 ≤ 399+1368*u-1056*u^2 by nlinarith [mul_le_mul_of_nonneg_left hu' hu])
  nlinarith only [t, hh, pos]

theorem eighth {u S : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (h0 : 2*u ≤ S) (hS : S ≤ 1/4+2*u) :
    S^3-3*u^2*S ≤ 18/64 := by
  let T : ℝ := 1/4+2*u
  have st : S ≤ T := hS
  have huS : u^2 ≤ S^2 := pow_le_pow_left₀ hu (by linarith) 2
  have hST : S^2 ≤ S*T := by nlinarith [mul_le_mul_of_nonneg_left st (show 0 ≤ S by linarith)]
  have hTT : S^2 ≤ T^2 := pow_le_pow_left₀ (by linarith) st 2
  have f := mul_nonneg (sub_nonneg.mpr st)
    (show 0 ≤ T^2+T*S+S^2-3*u^2 by linarith)
  have m : S^3-3*u^2*S ≤ T^3-3*u^2*T := by nlinarith only [f]
  apply m.trans
  dsimp [T]
  nlinarith only [hu', pow_le_pow_left₀ hu hu' 2, pow_le_pow_left₀ hu hu' 3]

theorem all_moments {x y u w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hw : 0 ≤ w) (he : x*y = u^2)
    (h2 : 2*u ≤ x+y)
    (region : x+y ≤ 1/4+2*u ∨ x+y+2*u ≤ 9/20)
    (h : 24*u ≤ 1+20*w) (n : ℕ) :
    12*u*(x^n+y^n) ≤ 1+20*w^(n+1) := by
  have hs : x+y ≤ 3/4 := by rcases region with hr|hr <;> linarith
  have xl : x ≤ 1 := by linarith
  have yl : y ≤ 1 := by linarith
  by_cases hz : n = 0
  · subst n; simp only [pow_zero, Nat.zero_add, pow_one]; linarith
  have hn : 1 ≤ n := by omega
  have hh := pow_nonneg hw (n+1)
  rcases region with hr | hr
  · by_cases h1 : n = 1
    · subst n; simp only [pow_one]; exact fourth hu hu' h hr
    by_cases h₂ : n = 2
    · subst n
      have e : x^2+y^2 = (x+y)^2-2*u^2 := by nlinarith only [he]
      rw [e]; exact sixth hu hu' h (by linarith) hr
    have h3 : 3 ≤ n := by omega
    have t := eighth hu hu' h2 hr
    have e : x^3+y^3 = (x+y)^3-3*u^2*(x+y) := by rw [← he]; ring
    have b : x^n+y^n ≤ 18/64 := by
      refine (add_le_add (pow_le_pow_of_le_one hx xl h3) (pow_le_pow_of_le_one hy yl h3)).trans ?_
      rw [e]; exact t
    nlinarith only [mul_le_mul_of_nonneg_left b hu, hu', hh]
  · have b : x^n + y^n ≤ x+y := by
      simpa using add_le_add (pow_le_pow_of_le_one hx xl hn) (pow_le_pow_of_le_one hy yl hn)
    have hsm : x+y ≤ 9/20 := by linarith
    have hum : u ≤ 9/80 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left (b.trans hsm) hu, hum, hh]

end Spin

namespace Spin

set_option maxHeartbeats 1800000

/-- Sixty times a normalized twisted diagonal mean for a nonempty block. -/
def block (z p q : ℝ) (i j : ℕ) : ℝ :=
  if Even (i+j) then 1+20*z^(i+j)+12*(p^i*q^j+q^i*p^j) else 0

def Tests (z p q : ℝ) : Prop :=
  ∀ i j : ℕ, 0 < i+j → 0 ≤ block z p q i j

theorem bounds {p q δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hs : p+q = (5*δ-1)/2) (ht : (p-q)^2 ≤ 5*(1-δ)^2/4) :
    -(p*q) ≤ 1/4 ∧
    (p^2+q^2 ≤ 1/4+2*(-(p*q)) ∨ p^2+q^2+2*(-(p*q)) ≤ 9/20) := by
  have hv := congrArg (fun a : ℝ => a^2) hs
  constructor
  · nlinarith only [hv, ht, sq_nonneg δ]
  by_cases hb : δ ≤ 2/5
  · left; nlinarith only [hv, mul_nonneg hd (show 0 ≤ 2/5-δ by linarith)]
  right
  nlinarith [mul_nonneg (show 0 ≤ δ-2/5 by linarith) (show 0 ≤ 1-δ by linarith)]

private theorem mixed {p q z : ℝ} (hu : -(p*q) ≤ 1/4)
    (hr : p^2+q^2 ≤ 1/4+2*(-(p*q)) ∨ p^2+q^2+2*(-(p*q)) ≤ 9/20)
    (h : 0 ≤ 1+20*z^2+24*p*q) (r s : ℕ) :
    0 ≤ 1+20*(z^2)^(r+s+1)+12*(p*q)*((p^2)^r*(q^2)^s+(q^2)^r*(p^2)^s) := by
  rcases le_total 0 (p*q) with hp|hp
  · have he : 0 ≤ (p^2)^r*(q^2)^s+(q^2)^r*(p^2)^s := by positivity
    have hz : 0 ≤ (z^2)^(r+s+1) := by positivity
    nlinarith only [hz, mul_nonneg hp he]
  have hn := neg_nonneg.mpr hp
  have hm := all_moments (sq_nonneg p) (sq_nonneg q) hn hu (sq_nonneg z)
    (by ring) (by nlinarith [sq_nonneg (p+q)]) hr (by linarith) (r+s)
  have ht := mul_le_mul_of_nonneg_left (endpoints (sq_nonneg p) (sq_nonneg q) r s) hn
  nlinarith only [ht,hm]

theorem block_equivalence {p q z δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hs : p+q = (5*δ-1)/2) (ht : (p-q)^2 ≤ 5*(1-δ)^2/4) :
    Tests z p q ↔ 0 ≤ 1+20*z^2+24*p*q := by
  constructor
  · intro h
    have t := h 1 1 (by decide)
    rw [block, ite_eq_left (by decide : Even (1+1 : ℕ))] at t
    norm_num at t
    nlinarith only [t]
  intro h i j _
  unfold block
  split
  next he =>
    rcases Nat.even_or_odd i with hi|hi
    · have hj : Even j := by
        obtain ⟨m,hm⟩ := he
        obtain ⟨l,hl⟩ := hi
        exact ⟨m-l, by omega⟩
      exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (he.pow_nonneg z)))
        (mul_nonneg (by norm_num) (add_nonneg
          (mul_nonneg (hi.pow_nonneg p) (hj.pow_nonneg q))
          (mul_nonneg (hi.pow_nonneg q) (hj.pow_nonneg p))))
    · obtain ⟨r, rfl⟩ := hi
      have hj : Odd j := by
        obtain ⟨m,hm⟩ := he
        exact ⟨m-r-1, by omega⟩
      obtain ⟨s, rfl⟩ := hj
      obtain ⟨hu,hr⟩ := bounds hd hd' hs ht
      have v := mixed hu hr h r s
      rw [show 2*r+1+(2*s+1)=2*(r+s+1) by omega, pow_mul z, pow_succ p,
        pow_succ q, pow_succ q, pow_succ p, pow_mul, pow_mul, pow_mul, pow_mul]
      convert v using 1; ring
  next => exact le_rfl

end Spin

namespace Spin
set_option maxHeartbeats 2400000

/-- Half the degree. Coordinates are ordered U, U', W, V. -/
def half (a b c d : ℝ) : ℝ := a+b+2*c+3*d
def val3 (a b c d : ℝ) : ℝ := 3*(c+d)-half a b c d
noncomputable def val5 (a b c d : ℝ) : ℝ :=
  (5*d-half a b c d+Real.sqrt 5*(a-b))/2
def score (a b c d : ℝ) : ℝ := 2*a*b+c^2+d^2

def SpinTests (a b c d : ℝ) : Prop :=
  let N := 2*half a b c d
  Tests (val3 a b c d / N) (val5 a b c d / N) (val5 b a c d / N)

theorem graph_identity (a b c d : ℝ) :
    (2*half a b c d)^2 + 20*(val3 a b c d)^2 +
    24*val5 a b c d * val5 b a c d = 60*score a b c d := by
  unfold val3 val5 score half
  linear_combination -6*(a-b)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

theorem criterion (a b c d : ℝ) (hn : 0 < half a b c d)
    (hd : 0 ≤ d) (ha : 0 ≤ a+c+d) (hb : 0 ≤ b+c+d) :
    SpinTests a b c d ↔ 0 ≤ 2*a*b+c^2+d^2 := by
  let n := half a b c d
  have np : 0 < n := hn
  have nd : d ≤ n := by unfold n half; linarith
  have dd : d/n ≤ 1 := (div_le_one np).mpr nd
  have dd0 : 0 ≤ d/n := div_nonneg hd np.le
  have hs : val5 a b c d/(2*n)+val5 b a c d/(2*n) = (5*(d/n)-1)/2 := by
    rw [← add_div]
    have e : val5 a b c d + val5 b a c d = 5*d-n := by
      unfold val5 n half
      ring
    rw [e]
    field_simp
  have ht : (val5 a b c d/(2*n)-val5 b a c d/(2*n))^2 ≤ 5*(1-d/n)^2/4 := by
    rw [← sub_div]
    have e : val5 a b c d - val5 b a c d = Real.sqrt 5 * (a-b) := by
      unfold val5 half; ring
    rw [e,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    have t : (a-b)^2 ≤ (n-d)^2 := by
      unfold n half
      nlinarith only [mul_nonneg ha hb]
    field_simp
    nlinarith only [t]
  change Tests (val3 a b c d/(2*n)) (val5 a b c d/(2*n)) (val5 b a c d/(2*n)) ↔
    0 ≤ score a b c d
  rw [block_equivalence dd0 dd hs ht]
  have e : 1+20*(val3 a b c d/(2*n))^2 +
      24*(val5 a b c d/(2*n))*(val5 b a c d/(2*n)) =
      60*score a b c d/(2*n)^2 := by
    have g := graph_identity a b c d
    change (2*n)^2 + 20*(val3 a b c d)^2 +
      24*val5 a b c d*val5 b a c d = 60*score a b c d at g
    rw [← g]
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  simp

theorem integer_criterion (a b c d : ℤ)
    (hn : 0 < a+b+2*c+3*d) (hd : 0 ≤ d) (ha : 0 ≤ a+c+d) (hb : 0 ≤ b+c+d) :
    SpinTests a b c d ↔ 0 ≤ 2*a*b+c^2+d^2 := by
  rw [criterion _ _ _ _ (by unfold half; exact_mod_cast hn) (by exact_mod_cast hd)
    (by exact_mod_cast ha) (by exact_mod_cast hb)]
  norm_cast

#print axioms Spin.integer_criterion
end Spin

namespace ExtTest
open scoped ComplexConjugate
set_option maxHeartbeats 900000

variable {H G : Type} [Group H] [Group G]

/-- A Gram realization of a positive type function. Characters of unitary
representations have such a realization using the matrix entries. -/
def Gram (u : H → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : H → I → ℂ), ∀ x y,
    u (x⁻¹*y) = ∑ i, conj (v x i) * v y i

def Phase (w : H →* ℂ) : Prop := ∀ x, w x⁻¹ = conj (w x)

lemma Phase.mul {w v : H →* ℂ} (hw : Phase w) (hv : Phase v) : Phase (w*v) := by
  intro x
  simp only [MonoidHom.mul_apply, hw x, hv x, map_mul]

lemma Phase.gram {w : H →* ℂ} (hw : Phase w) : Gram (fun x => w x) := by
  refine ⟨Unit, inferInstance, fun x _ => w x, ?_⟩
  intro x y
  simp [hw x]

lemma Gram.mul {u w : H → ℂ} (hu : Gram u) (hw : Gram w) :
    Gram (fun x => u x * w x) := by
  obtain ⟨I,t,v,h⟩ := hu
  obtain ⟨J,s,z,k⟩ := hw
  let _ : Fintype I := t
  let _ : Fintype J := s
  refine ⟨I × J, inferInstance, fun x i => v x i.1 * z x i.2, ?_⟩
  intro x y
  dsimp only
  rw [h, k, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  simp only [map_mul]
  ring

lemma Gram.nonneg [Fintype H] {u : H → ℂ} (hu : Gram u) :
    0 ≤ ∑ x, (u x).re := by
  obtain ⟨I,t,v,h⟩ := hu
  let _ : Fintype I := t
  have one (x : H) : ∑ y, (u (x⁻¹*y)).re = ∑ y, (u y).re :=
    Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ (fun _ => rfl)
  have t0 : 0 ≤ ∑ x : H, ∑ y : H, (u (x⁻¹*y)).re := by
    simp_rw [h,Complex.re_sum]
    conv_rhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun i _ => ?_
    simp_rw [← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  simp_rw [one] at t0
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t0
  exact nonneg_of_mul_nonneg_right t0 (by exact_mod_cast Fintype.card_pos (α := H))

def prod (X : G → ℝ) (L : List (H →* G)) (x : H) : ℝ :=
  (L.map fun f => X (f x)).prod

def wt (X : G → ℝ) (L : List (H →* G)) (w : H →* ℂ) (x : H) : ℝ :=
  (w x).re * prod X L x

lemma prod_gram {X : G → ℝ} (L : List (H →* G))
    (h : ∀ f ∈ L, Gram fun x => (X (f x) : ℂ)) : Gram fun x => (prod X L x : ℂ) := by
  induction L with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ _ => 1, ?_⟩
    intro x y; simp [prod]
  | cons f L ih =>
    have k := (h f (by simp)).mul (ih (fun g hg => h g (by simp [hg])))
    simpa [prod] using k

lemma proper_sum [Fintype H] {X : G → ℝ} (L : List (H →* G)) (w : H →* ℂ)
    (hw : Phase w) (h : ∀ f ∈ L, Gram fun x => (X (f x) : ℂ)) :
    0 ≤ ∑ x, wt X L w x := by
  simpa [wt, Complex.mul_re] using (hw.gram.mul (prod_gram L h)).nonneg

end ExtTest

namespace ExtTest
set_option maxHeartbeats 1200000

variable {H G : Type} [Group H] [Group G]

/-- A constructive version of perfectness for the block argument. -/
def Commutators (G : Type) [Group G] : Prop :=
  ∀ a : G, ∃ x y : G, x*y*x⁻¹*y⁻¹ = a

def Free (f g : H →* G) : Prop := ∀ a, ∃ x, f x = a ∧ g x = 1

lemma kill_list (cg : Commutators G) {f : H →* G} (hf : Function.Surjective f)
    (L : List (H →* G)) (hL : ∀ g ∈ L, Free f g) (w : H →* ℂ) (a : G) :
    ∃ x, f x = a ∧ w x = 1 ∧ ∀ g ∈ L, g x = 1 := by
  obtain ⟨b,c,hbc⟩ := cg a
  induction L generalizing a b c with
  | nil =>
    obtain ⟨x,hx⟩ := hf b
    obtain ⟨y,hy⟩ := hf c
    refine ⟨x*y*x⁻¹*y⁻¹, by simp only [map_mul,map_inv,hx,hy,hbc], ?_, by simp⟩
    rw [show x*y*x⁻¹*y⁻¹ = (x*y)*(y*x)⁻¹ by simp [mul_assoc],
      map_mul,show w (x*y)=w (y*x) by simp [mul_comm],← map_mul,mul_inv_cancel,map_one]
  | cons g L ih =>
    obtain ⟨x,hx,hg⟩ := hL g (by simp) b
    obtain ⟨d,e,hde⟩ := cg c
    obtain ⟨y,hy,_,hr⟩ := ih (fun k hk => hL k (by simp [hk])) c d e hde
    refine ⟨x*y*x⁻¹*y⁻¹, by simp only [map_mul,map_inv,hx,hy,hbc], ?_, ?_⟩
    · rw [show x*y*x⁻¹*y⁻¹ = (x*y)*(y*x)⁻¹ by simp [mul_assoc],
        map_mul,show w (x*y)=w (y*x) by simp [mul_comm],← map_mul,mul_inv_cancel,map_one]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|ht
      · simp [hg]
      · simp [hr k ht]

lemma factor_mean [Fintype H] [Fintype G] (f : H →* G) (D : G → ℝ) (R : H → ℝ)
    (hl : ∀ a : G, ∃ k : H, f k = a ∧ ∀ x : H, R (k*x) = R x)
    (hd : 0 ≤ ∑ a, D a) (hr : 0 ≤ ∑ x, R x) :
    0 ≤ ∑ x, D (f x) * R x := by
  have trans (a : G) : ∑ x, D (f x)*R x = ∑ x, D (a*f x)*R x := by
    obtain ⟨k,hk,hR⟩ := hl a
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ ?_
    intro x; change _ = D (f (k*x)) * R (k*x)
    rw [map_mul,hk,hR]
  have right (x : H) : ∑ a, D (a*f x) = ∑ a, D a :=
    Fintype.sum_equiv (Equiv.mulRight (f x)) _ _ (fun _ => rfl)
  have e : (Fintype.card G : ℝ) * (∑ x, D (f x)*R x) = (∑ a, D a)*(∑ x, R x) := by
    calc
      _ = ∑ _a : G, ∑ x, D (f x)*R x := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ a : G, ∑ x, D (a*f x)*R x := Fintype.sum_congr _ _ trans
      _ = _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        refine Fintype.sum_congr _ _ (fun x => ?_)
        rw [← Finset.sum_mul, right]
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<Fintype.card G by exact_mod_cast Fintype.card_pos (α := G))
  rw [e]; exact mul_nonneg hd hr

end ExtTest

namespace ExtTest
set_option maxHeartbeats 1400000

variable {H G : Type} [Group H] [Group G]

/-- A surjective first projection either separates the second, or the
second value is a linear twist of one of the two orbit functions. -/
def PairLaw (H : Type) [Group H] (X Y : G → ℝ) : Prop :=
  ∀ f g : H →* G, Function.Surjective f →
    (∀ a, ∃ x, f x = a ∧ g x = 1) ∨
    ∃ v : H →* ℂ, Phase v ∧
      ((∀ x, (X (g x) : ℂ) = v x * (X (f x) : ℂ)) ∨
       (∀ x, (X (g x) : ℂ) = v x * (Y (f x) : ℂ)))

lemma wt_cons (X : G → ℝ) (g : H →* G) (L : List (H →* G)) (w : H →* ℂ) (x : H) :
    wt X (g::L) w x = X (g x) * wt X L w x := by
  simp only [wt,prod,List.map_cons,List.prod_cons]; ring

lemma wt_phase {X : G → ℝ} {g : H →* G} {w v : H →* ℂ} {x : H}
    {z : ℝ} (hz : (X (g x) : ℂ) = v x * (z : ℂ)) (L : List (H →* G)) :
    wt X (g::L) w x = z * wt X L (w*v) x := by
  have he := congrArg Complex.re (congrArg (fun a : ℂ => w x * a) hz)
  change (w x * (X (g x) : ℂ)).re = (w x * (v x * (z : ℂ))).re at he
  rw [← mul_assoc] at he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at he
  simp only [wt,prod,List.map_cons,List.prod_cons,MonoidHom.mul_apply,Complex.mul_re]
  rw [← mul_assoc,he]; ring

theorem collect {X Y : G → ℝ} (law : PairLaw H X Y)
    {f : H →* G} (hf : Function.Surjective f) (L : List (H →* G)) (w : H →* ℂ)
    (hw : Phase w) :
    ∃ (r s : ℕ) (T : List (H →* G)) (u : H →* ℂ),
      T.length ≤ L.length ∧ Phase u ∧
      (∀ g ∈ T, ∀ a, ∃ x, f x = a ∧ g x = 1) ∧
      ∀ x, wt X L w x = (X (f x))^r * (Y (f x))^s * wt X T u x := by
  induction L generalizing w with
  | nil =>
    exact ⟨0,0,[],w,le_rfl,hw,by simp,by simp⟩
  | cons g L ih =>
    rcases law f g hf with h | ⟨v,hv,hv'⟩
    · obtain ⟨r,s,T,u,hT,hu,hs,he⟩ := ih w hw
      refine ⟨r,s,g::T,u,by simpa using hT,hu,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|h'
        · exact h
        · exact hs _ h'
      · intro x; rw [wt_cons,wt_cons,he]; ring
    · obtain ⟨r,s,T,u,hT,hu,hs,he⟩ := ih (w*v) (hw.mul hv)
      rcases hv' with h|h
      · refine ⟨r+1,s,T,u,by simp; omega,hu,hs,?_⟩
        intro x; rw [wt_phase (h x),he,pow_succ]; ring
      · refine ⟨r,s+1,T,u,by simp; omega,hu,hs,?_⟩
        intro x; rw [wt_phase (h x),he,pow_succ]; ring

end ExtTest

namespace ExtTest
set_option maxHeartbeats 1800000
variable {H G : Type} [Group H] [Group G]

def Local (H : Type) [Group H] (X : G → ℝ) : Prop :=
  ∀ f : H →* G, ¬ Function.Surjective f → Gram fun x => (X (f x) : ℂ)

def AllBlocks [Fintype G] (X Y : G → ℝ) : Prop :=
  ∀ i j : ℕ, 0 < i+j → 0 ≤ ∑ a : G, X a ^ i * Y a ^ j

/-- All external tests, parametrized by the coordinate maps of a finite group.
This permits the coordinate map into the direct product to have a kernel. -/
def External (X : G → ℝ) : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (L : List (H →* G)) (w : H →* ℂ),
    Phase w → 0 ≤ ∑ x, wt X L w x

lemma choose_full {X : G → ℝ} {L : List (H →* G)}
    {f : H →* G} (hf : f ∈ L) :
    ∃ T : List (H →* G), T.length < L.length ∧
    ∀ (w : H →* ℂ) x, wt X L w x = X (f x) * wt X T w x := by
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hf
  refine ⟨A++B, by simp, ?_⟩
  intro w x
  simp only [wt,prod,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
  ring

lemma wt_translate {X : G → ℝ} {L : List (H →* G)} {w : H →* ℂ}
    {k : H} (hk : w k = 1) (h : ∀ g ∈ L, g k = 1) (x : H) :
    wt X L w (k*x) = wt X L w x := by
  have e : L.map (fun g => X (g (k*x))) = L.map (fun g => X (g x)) := by
    refine List.map_congr_left fun g hg => ?_
    rw [map_mul,h g hg,one_mul]
  unfold wt prod
  rw [e,map_mul,hk,one_mul]

theorem reduce [Fintype G] [Fintype H] {X Y : G → ℝ}
    (cg : Commutators G) (law : PairLaw H X Y) (loc : Local H X)
    (h : AllBlocks X Y) (L : List (H →* G)) (w : H →* ℂ) (hw : Phase w) :
    0 ≤ ∑ x, wt X L w x := by
  by_cases hf : ∃ f ∈ L, Function.Surjective f
  · obtain ⟨f,hf,hfull⟩ := hf
    obtain ⟨A,hA,ha⟩ := choose_full (X := X) hf
    obtain ⟨r,s,T,u,hT,hu,hs,he⟩ := collect law hfull A w hw
    have htl : T.length < L.length := lt_of_le_of_lt hT hA
    have ih := reduce cg law loc h T u hu
    let D := fun g : G => X g ^ (r+1) * Y g ^ s
    have eq (x : H) : wt X L w x = D (f x) * wt X T u x := by
      rw [ha,he]
      dsimp [D]
      rw [pow_succ]; ring
    simp_rw [eq]
    refine factor_mean f D (wt X T u) ?_ (h (r+1) s (by omega)) ih
    intro a
    obtain ⟨k,hk,hku,hkt⟩ := kill_list cg hfull T hs u a
    exact ⟨k,hk,wt_translate hku hkt⟩
  · exact proper_sum L w hw (fun f hf' => loc f (fun hs => hf ⟨f,hf',hs⟩))
termination_by L.length

theorem all_external [Fintype G] {X Y : G → ℝ} (cg : Commutators G)
    (law : ∀ (H : Type) [Group H] [Fintype H], PairLaw H X Y)
    (loc : ∀ (H : Type) [Group H] [Fintype H], Local H X)
    (h : AllBlocks X Y) : External X := by
  intro H _ _ L w hw
  exact reduce cg (law H) (loc H) h L w hw

theorem external_blocks [Fintype G] {X : G → ℝ} (tau : G →* G)
    (h : External X) : AllBlocks X (fun x => X (tau x)) := by
  intro i j _
  have he := h G (List.replicate i (MonoidHom.id G) ++ List.replicate j tau) 1
    (by intro x; simp)
  simpa [wt,prod,List.prod_replicate] using he

#print axioms ExtTest.reduce
#print axioms ExtTest.external_blocks
end ExtTest

namespace ExtTest
set_option maxHeartbeats 1200000
variable {G H : Type} [Group G] [Group H]

/-- The local input is only about actual proper subgroups of the fixed target. -/
def ProperGram (X : G → ℝ) : Prop :=
  ∀ S : Subgroup G, S ≠ ⊤ → Gram fun x : S => (X x.val : ℂ)

/-- The structural certificate involves only subgroups of two copies of G. -/
def Pairs (X Y : G → ℝ) : Prop :=
  ∀ S : Subgroup (G × G), (∀ a, ∃ b, (a,b) ∈ S) →
   (∀ a, (a,1) ∈ S) ∨
   ∃ v : S →* ℂ, Phase v ∧
     ((∀ x : S, (X x.val.2 : ℂ) = v x * (X x.val.1 : ℂ)) ∨
      (∀ x : S, (X x.val.2 : ℂ) = v x * (Y x.val.1 : ℂ)))

lemma local_of_proper {X : G → ℝ} (h : ProperGram X) : Local H X := by
  intro f hf
  have e : f.range ≠ ⊤ := fun eq => hf (MonoidHom.range_eq_top.mp eq)
  obtain ⟨I,t,v,he⟩ := h f.range e
  refine ⟨I,t,fun x => v (f.rangeRestrict x), ?_⟩
  intro x y
  have b := he (f.rangeRestrict x) (f.rangeRestrict y)
  rw [← map_inv,← map_mul] at b
  exact b

lemma law_of_pairs {X Y : G → ℝ} (h : Pairs X Y) : PairLaw H X Y := by
  intro f g hf
  let p := f.prod g
  have hp : ∀ a, ∃ b, (a,b) ∈ p.range := by
    intro a
    obtain ⟨x,rfl⟩ := hf a
    exact ⟨g x,x,rfl⟩
  rcases h p.range hp with hfree|⟨v,hv,he⟩
  · left
    intro a
    obtain ⟨x,hx⟩ := hfree a
    exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  right
  refine ⟨v.comp p.rangeRestrict, ?_, ?_⟩
  · intro x; rw [MonoidHom.comp_apply,MonoidHom.comp_apply,map_inv,hv]
  · rcases he with l|r
    · exact Or.inl (fun x => l (p.rangeRestrict x))
    · exact Or.inr (fun x => r (p.rangeRestrict x))

/-- Parametrizing a subgroup by its jointly injective coordinate maps.
Repeated maps are allowed and only nonempty direct powers are tested. -/
def SubgroupTests (X : G → ℝ) : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (L : List (H →* G)),
    L ≠ [] → (∀ x y, (∀ f ∈ L, f x = f y) → x = y) →
    ∀ w : H →* ℂ, Phase w → 0 ≤ ∑ x, wt X L w x

lemma External.subgroups {X : G → ℝ} (h : External X) : SubgroupTests X := by
  intro H _ _ L _ _ w hw; exact h H L w hw

theorem subgroup_graph [Fintype G] {X : G → ℝ} (tau : G →* G)
    (h : SubgroupTests X) : 0 ≤ ∑ x : G, X x * X (tau x) := by
  have e := h G [MonoidHom.id G,tau] (by simp)
    (fun x y hxy => hxy (MonoidHom.id G) (by simp)) 1 (by intro x; simp)
  simpa [wt,prod] using e

theorem subgroups_of_blocks [Fintype G] {X Y : G → ℝ} (cg : Commutators G)
    (pairs : Pairs X Y) (loc : ProperGram X) (h : AllBlocks X Y) :
    SubgroupTests X :=
  (all_external cg (fun _ _ _ => law_of_pairs pairs)
    (fun _ _ _ => local_of_proper loc) h).subgroups

#print axioms ExtTest.subgroups_of_blocks
end ExtTest

namespace Spin
open ExtTest
set_option maxHeartbeats 2300000
variable {G : Type} [Group G] [Fintype G]

/-- A class histogram, independent of the moment or positivity tests.
X is the character divided by its degree. -/
def Histogram (X Y : G → ℝ) (z p q : ℝ) : Prop :=
  ∀ F : ℝ → ℝ → ℝ, (∑ g : G, F (X g) (Y g)) =
    F 1 1 + F (-1) (-1) + 30*F 0 0 +
    20*(F z z + F (-z) (-z)) +
    12*(F p q + F (-p) (-q) + F q p + F (-q) (-p))

omit [Group G] in
lemma hist_power {X Y : G → ℝ} {z p q : ℝ}
    (e : Histogram X Y z p q) (i j : ℕ) (h : 0 < i+j) :
    (∑ g, X g^i * Y g^j) = 2 * block z p q i j := by
  have k := e (fun a b => a^i * b^j)
  have zero : (0:ℝ)^i * 0^j = 0 := by rw [← pow_add,zero_pow h.ne']
  change (∑ g, X g^i * Y g^j) = _ at k
  rw [k]
  simp only [zero,one_pow,← pow_add,mul_zero,add_zero,one_mul]
  have e1 (a b : ℝ) : (-a)^i*(-b)^j = (-1:ℝ)^(i+j)*(a^i*b^j) := by
    rw [pow_add, show -a = (-1:ℝ)*a by ring, show -b = (-1:ℝ)*b by ring,
      mul_pow,mul_pow]; ring
  rw [e1 p q, e1 q p]
  rcases Nat.even_or_odd (i+j) with he | ho
  · rw [block, ite_eq_left he, he.neg_pow, he.neg_pow, one_pow]; ring
  · have hn : ¬ Even (i+j) := by
      rintro ⟨r,hr⟩; obtain ⟨s,hs⟩ := ho; omega
    rw [block, ite_eq_right hn, ho.neg_pow, ho.neg_pow, one_pow]; ring

omit [Group G] in
theorem hist_tests {X Y : G → ℝ} {z p q : ℝ} (e : Histogram X Y z p q) :
    AllBlocks X Y ↔ Tests z p q := by
  constructor
  · intro h i j hij
    have t := h i j hij
    rw [hist_power e i j hij] at t
    linarith
  · intro h i j hij
    rw [hist_power e i j hij]
    exact mul_nonneg (by norm_num) (h i j hij)

/-- External tests on all finite sources. The assumptions record the structural
facts about the target and the normalized class histogram. -/
theorem external_criterion (X : G → ℝ) (tau : G →* G)
    (cg : Commutators G)
    (law : ∀ (H : Type) [Group H] [Fintype H], PairLaw H X (fun g => X (tau g)))
    (loc : ∀ (H : Type) [Group H] [Fintype H], Local H X)
    (a b c d : ℝ) (hn : 0 < half a b c d)
    (hd : 0 ≤ d) (ha : 0 ≤ a+c+d) (hb : 0 ≤ b+c+d)
    (hist : Histogram X (fun g => X (tau g))
      (val3 a b c d/(2*half a b c d))
      (val5 a b c d/(2*half a b c d))
      (val5 b a c d/(2*half a b c d))) :
    External X ↔ 0 ≤ 2*a*b+c^2+d^2 := by
  rw [← criterion a b c d hn hd ha hb]
  unfold SpinTests
  dsimp only
  rw [← hist_tests hist]
  exact ⟨external_blocks tau, all_external cg law loc⟩

#print axioms Spin.external_criterion
end Spin

open ExtTest
namespace Spin
variable {G : Type} [Group G] [Fintype G]

/-- Sufficient and necessary for the original nonempty subgroup tests.
Only fixed-target data occur among the structural inputs. -/
theorem subgroup_criterion (X : G → ℝ) (tau : G →* G)
    (cg : Commutators G) (pairs : Pairs X (fun g => X (tau g))) (loc : ProperGram X)
    (a b c d : ℝ) (hn : 0 < half a b c d)
    (hd : 0 ≤ d) (ha : 0 ≤ a+c+d) (hb : 0 ≤ b+c+d)
    (hist : Histogram X (fun g => X (tau g))
      (val3 a b c d/(2*half a b c d))
      (val5 a b c d/(2*half a b c d))
      (val5 b a c d/(2*half a b c d))) :
    SubgroupTests X ↔ 0 ≤ 2*a*b+c^2+d^2 := by
  constructor
  · intro H
    have e := hist_power hist 1 1 (by decide)
    have q := subgroup_graph tau H
    simp only [pow_one,block] at e
    norm_num at e
    have t := graph_identity a b c d
    let n := half a b c d
    have nn : 0 < n := hn
    have yn : 0 ≤ (2*n)^2 * (∑ x, X x * X (tau x)) := mul_nonneg (sq_nonneg _) q
    rw [e] at yn
    unfold n at yn
    field_simp at yn
    unfold score at t
    nlinarith only [t,yn]
  · intro H
    exact (external_criterion X tau cg (fun _ _ _ => law_of_pairs pairs)
      (fun _ _ _ => local_of_proper loc) a b c d hn hd ha hb hist).mpr H |>.subgroups

end Spin

namespace ExtTest
variable {G K : Type} [Group G] [Group K]

theorem pullback (p : K →* G) {X : G → ℝ} (h : External X) :
    External (fun k => X (p k)) := by
  intro H _ _ L w hw
  simpa [wt,prod,List.map_map,Function.comp_def] using
    h H (L.map fun f => p.comp f) w hw

/-- A split epimorphism preserves and reflects the test, for all external powers. -/
theorem split_iff (p : K →* G) (s : G →* K) (e : ∀ g, p (s g) = g) (X : G → ℝ) :
    External (fun k => X (p k)) ↔ External X := by
  refine ⟨fun h => ?_, pullback p⟩
  have h' := pullback s h
  simpa only [e] using h'

theorem direct_product (K : Type) [Group K] (X : G → ℝ) :
    External (fun k : G × K => X k.1) ↔ External X :=
  split_iff (MonoidHom.fst G K) (MonoidHom.inl G K) (fun _ => rfl) X

end ExtTest

#print axioms Spin.subgroup_criterion
#print axioms ExtTest.direct_product

namespace Five
set_option maxHeartbeats 2400000

/-- Necessary inequalities from the A4, S3 and D10 restrictions.
d is the fraction of eigenvalues fixed by a 5-cycle. -/
structure Local (x y p q d : ℝ) : Prop where
  d0 : 0 ≤ d
  d1 : d ≤ 1
  sum : p+q = (5*d-1)/2
  diff : (p-q)^2 ≤ 5*(1-d)^2/4
  lo : -d ≤ x
  hi : x ≤ d
  inv : -(1/3) ≤ x
  three : -(1/2) ≤ y
  tet : -(1+3*x)/8 ≤ y
  tet' : y ≤ (1+3*x)/4

def B (x y p q : ℝ) (i j : ℕ) : ℝ :=
  1+15*x^(i+j)+20*y^(i+j)+12*(p^i*q^j+q^i*p^j)

def Low (x y p q : ℝ) : Prop :=
  ∀ i j : ℕ, 0 < i+j → i+j ≤ 3 → 0 ≤ B x y p q i j

variable {x y p q d : ℝ}

lemma small_u (h : Local x y p q d)
    (t : Low x y p q) : -(p*q) ≤ (3+10*d+35*d^2)/32 := by
  have h1 := t 1 1 (by decide) (by decide)
  norm_num [B] at h1
  have xx : x^2 ≤ d^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ d+x by linarith [h.lo]) (show 0 ≤ d-x by linarith [h.hi])]
  have yy : y^2 ≤ ((1+3*d)/4)^2 := by
    have l : -((1+3*d)/4) ≤ y := by linarith [h.hi,h.tet,h.d0]
    have r : y ≤ (1+3*d)/4 := by linarith [h.hi,h.tet']
    nlinarith only [mul_nonneg (show 0 ≤ (1+3*d)/4+y by linarith)
      (show 0 ≤ (1+3*d)/4-y by linarith)]
  nlinarith only [h1,xx,yy]

lemma small_even (h : Local x y p q d) (hd : d ≤ 1/5)
    (t : Low x y p q) (neg : p*q ≤ 0) :
    12*(-(p*q))*(p^2+q^2) ≤ 1 ∧ p^2+q^2 ≤ 1 := by
  have hu := small_u h t
  have s := h.sum
  have eq : p^2+q^2 = ((5*d-1)/2)^2+2*(-(p*q)) := by rw [← s]; ring
  have d0 := h.d0
  by_cases low : d ≤ 1/10
  · have e : -(p*q) ≤ 7/50 := by nlinarith [pow_le_pow_left₀ d0 low 2]
    have f : p^2+q^2 ≤ 53/100 := by nlinarith [mul_le_mul_of_nonneg_left low d0]
    exact ⟨by nlinarith only [e,mul_le_mul_of_nonneg_left f (neg_nonneg.mpr neg)], by linarith⟩
  · have e : -(p*q) ≤ 1/5 := by nlinarith [pow_le_pow_left₀ d0 hd 2]
    have g := mul_nonneg (show 0 ≤ d-1/10 by linarith) (show 0 ≤ 1/5-d by linarith)
    have f : p^2+q^2 ≤ 2/5 := by nlinarith only [eq,hu,g,hd]
    exact ⟨by nlinarith only [e,mul_le_mul_of_nonneg_left f (neg_nonneg.mpr neg)], by linarith⟩

lemma large_region (h : Local x y p q d) (hd : 1/5 ≤ d) (neg : p*q ≤ 0) :
    d ≤ 9/20 ∧ -(p*q) ≤ 1/5 ∧ p^2+q^2 ≤ 2/5 := by
  have e : (p+q)^2 = ((5*d-1)/2)^2 := by rw [h.sum]
  have t := h.diff
  have d2 : d ≤ 9/20 := by
    by_contra! b
    nlinarith only [e,t,neg,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/20) b.le 2]
  refine ⟨d2,?_,?_⟩
  · nlinarith only [e,t,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/5) hd 2]
  · have m := mul_nonneg (show 0 ≤ d-1/5 by linarith) (show 0 ≤ 9/20-d by linarith)
    nlinarith only [m,hd,t,e]

lemma cubic_mono {a b : ℝ} (h : a ≤ b) : a^3 ≤ b^3 := by
  have hq : 0 ≤ a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hq]

lemma small_bound {a b : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/5)
    (hs : a+b = (5*d-1)/2)
    (hu : -(a*b) ≤ (3+10*d+35*d^2)/32)
    (hc : 0 ≤ 1+15*x^3+20*y^3+12*(a^3+b^3))
    (hx : x ≤ d) (hy : y ≤ (1+3*x)/4) : -(3/5) ≤ a := by
  by_contra! bad
  by_cases low : d ≤ 1/10
  · have hbx : x ≤ 1/10 := hx.trans low
    have hby : y ≤ 13/40 := by linarith
    have hab : b ≤ -a-1/4 := by linarith
    have e : a^3+b^3 ≤ -(173/1000) := by
      nlinarith only [cubic_mono hab,bad,
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) (show 3/5 ≤ -a by linarith) 2]
    linarith only [hc,e,cubic_mono hbx,cubic_mono hby]
  · have e : -(a*b) ≤ 1/5 := by nlinarith [pow_le_pow_left₀ hd hd' 2]
    have hb : 7/20 ≤ b := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right bad.le (show 0 ≤ b by linarith), hb, e]

lemma small_abs (h : Local x y p q d) (hd : d ≤ 1/5) (t : Low x y p q) :
    |p| ≤ 3/5 ∧ |q| ≤ 3/5 := by
  have hc := t 3 0 (by decide) (by decide)
  norm_num [B] at hc
  have u := small_u h t
  have l := small_bound h.d0 hd h.sum u hc h.hi h.tet'
  have r := small_bound (a:=q) (b:=p) h.d0 hd (by linarith [h.sum])
    (by rw [mul_comm]; exact u) (by linarith) h.hi h.tet'
  exact ⟨abs_le.mpr ⟨l,by linarith [h.sum]⟩,abs_le.mpr ⟨r,by linarith [h.sum]⟩⟩

end Five

namespace Five
set_option maxHeartbeats 1200000

variable {p q r : ℝ} {i j n : ℕ}

lemma power_abs (a : |p| ≤ r) (b : |q| ≤ r) (hr : r ≤ 1) (h : n ≤ i+j) :
    |p^i*q^j| ≤ r^n := by
  have z := (abs_nonneg _).trans a
  rw [abs_mul,abs_pow,abs_pow]
  apply le_trans _ (pow_le_pow_of_le_one z hr h)
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a i)
    (pow_le_pow_left₀ (abs_nonneg _) b j) (by positivity) (by positivity)

lemma power_lower {x a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : -a ≤ x) (hn : 5 ≤ n) : -(a^5) ≤ x^n := by
  rcases le_total 0 x with hx|hx
  · exact le_trans (neg_nonpos.mpr (by positivity)) (pow_nonneg hx _)
  apply le_trans (neg_le_neg (pow_le_pow_of_le_one ha ha' hn))
  rw [← neg_le]
  apply le_trans (neg_le_abs _)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonpos hx]; linarith) _

lemma opposite_bounds {c : ℝ} (h : p*q ≤ 0) (hk : Odd (i+j))
    (a : |p^i*q^j| ≤ c) (b : |q^i*p^j| ≤ c) : -c ≤ p^i*q^j+q^i*p^j := by
  have e : (p^i*q^j)*(q^i*p^j) = (p*q)^(i+j) := by rw [pow_add,mul_pow,mul_pow]; ring
  have t : (p*q)^(i+j) ≤ 0 := by
    have b0 := hk.neg_pow (p*q)
    have b1 := pow_nonneg (neg_nonneg.mpr h) (i+j)
    linarith
  have aa := (abs_le.mp a).1
  have bb := (abs_le.mp b).1
  rcases le_total 0 (p^i*q^j) with u|u
  · linarith
  rcases le_total 0 (q^i*p^j) with v|v
  · linarith
  by_contra! bad
  have m := mul_pos_of_neg_of_neg (show p^i*q^j < 0 by linarith)
    (show q^i*p^j < 0 by linarith)
  linarith

lemma positive_pure (h : 0 ≤ p+q) (hk : Odd n) : 0 ≤ p^n+q^n := by
  rcases le_total 0 p with hp|hp
  · rcases le_total 0 q with hq|hq
    · positivity
    have m := pow_le_pow_left₀ (neg_nonneg.mpr hq) (show -q ≤ p by linarith) n
    rw [hk.neg_pow] at m
    linarith
  have m := pow_le_pow_left₀ (neg_nonneg.mpr hp) (show -p ≤ q by linarith) n
  rw [hk.neg_pow] at m
  linarith

lemma bound_large_odd (h : p*q ≤ 0) (hs : 0 ≤ p+q) (hu : -(p*q) ≤ 1/5)
    (hS : p^2+q^2 ≤ 2/5) (hk : Odd (i+j)) (hn : 5 ≤ i+j) :
    -((1/5)*(16/25)^3 : ℝ) ≤ p^i*q^j+q^i*p^j := by
  have pp : |p| ≤ 16/25 := by
    apply le_of_sq_le_sq _ (by norm_num); rw [sq_abs]; nlinarith [sq_nonneg q]
  have qq : |q| ≤ 16/25 := by
    apply le_of_sq_le_sq _ (by norm_num); rw [sq_abs]; nlinarith [sq_nonneg p]
  have lo : -((1/5)*(16/25)^3 : ℝ) ≤ 0 := by norm_num
  rcases i with _|i
  · simp only [pow_zero,one_mul]
    rw [Nat.zero_add] at hk
    exact lo.trans (positive_pure (by linarith : 0 ≤ q+p) hk)
  rcases j with _|j
  · simp only [pow_zero,mul_one]
    exact lo.trans (positive_pure hs hk)
  have e (x y : ℝ) : x^(i+1)*y^(j+1) = (x*y)*(x^i*y^j) := by
    rw [pow_succ,pow_succ]; ring
  have u : |p*q| ≤ 1/5 := by rwa [abs_of_nonpos h]
  apply opposite_bounds h hk
  · rw [e,abs_mul]
    exact mul_le_mul u (power_abs pp qq (by norm_num) (by omega)) (by positivity) (by norm_num)
  · rw [e,abs_mul,mul_comm q p]
    exact mul_le_mul u (power_abs qq pp (by norm_num) (by omega)) (by positivity) (by norm_num)

lemma even_tail (h : p*q ≤ 0) (hS : p^2+q^2 ≤ 1)
    (h4 : 12*(-(p*q))*(p^2+q^2) ≤ 1) (hk : Even (i+j)) (hn : 4 ≤ i+j) :
    0 ≤ 1+12*(p^i*q^j+q^i*p^j) := by
  rcases Nat.even_or_odd i with hi|hi
  · have hj : Even j := by
      obtain ⟨r,hr⟩ := hi; obtain ⟨s,hs⟩ := hk; exact ⟨s-r,by omega⟩
    have b := add_nonneg (mul_nonneg (hi.pow_nonneg p) (hj.pow_nonneg q))
      (mul_nonneg (hi.pow_nonneg q) (hj.pow_nonneg p))
    linarith
  obtain ⟨r,rfl⟩ := hi
  have hj : Odd j := by obtain ⟨m,hm⟩ := hk; exact ⟨m-r-1,by omega⟩
  obtain ⟨s,rfl⟩ := hj
  have hp : p^2 ≤ 1 := by nlinarith [sq_nonneg q]
  have hq : q^2 ≤ 1 := by nlinarith [sq_nonneg p]
  have m := Spin.endpoints (sq_nonneg p) (sq_nonneg q) r s
  have n0 : 1 ≤ r+s := by omega
  have b : (p^2)^(r+s)+(q^2)^(r+s) ≤ p^2+q^2 := by
    simpa only [pow_one] using add_le_add (pow_le_pow_of_le_one (sq_nonneg p) hp n0)
      (pow_le_pow_of_le_one (sq_nonneg q) hq n0)
  have t := mul_le_mul_of_nonneg_left (m.trans b) (neg_nonneg.mpr h)
  rw [pow_succ p, pow_succ q, pow_succ q, pow_succ p, pow_mul, pow_mul, pow_mul, pow_mul]
  nlinarith only [t,h4]

end Five

namespace Five
set_option maxHeartbeats 2200000
variable {x y p q d : ℝ}

lemma same_sign {i j : ℕ} (hp : p ≤ 0) (hq : q ≤ 0) (e : Even (i+j)) :
    0 ≤ p^i*q^j := by
  have eq : (-p)^i*(-q)^j = (-1:ℝ)^(i+j)*(p^i*q^j) := by
    rw [pow_add, show -p = (-1:ℝ)*p by ring,show -q = (-1:ℝ)*q by ring,mul_pow,mul_pow]
    ring
  rw [e.neg_pow,one_pow,one_mul] at eq
  rw [← eq]
  exact mul_nonneg (pow_nonneg (neg_nonneg.mpr hp) i) (pow_nonneg (neg_nonneg.mpr hq) j)

lemma pos_base (h : Local x y p q d) (i j : ℕ)
    (hn : 5 ≤ i+j) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ B x y p q i j := by
  have t := power_lower (by norm_num) (by norm_num) h.inv hn
  have u := power_lower (by norm_num) (by norm_num) h.three hn
  have v : 0 ≤ p^i*q^j+q^i*p^j := by positivity
  unfold B; linarith only [t,u,v]

lemma all_even (h : Local x y p q d) (l : Low x y p q) (i j : ℕ)
    (hn : 4 ≤ i+j) (e : Even (i+j)) : 0 ≤ B x y p q i j := by
  have m : 0 ≤ 1+12*(p^i*q^j+q^i*p^j) := by
    rcases le_total (p*q) 0 with neg|pos
    · rcases le_total d (1/5) with lo|hi
      · obtain ⟨h4,hS⟩ := small_even h lo l neg
        exact even_tail neg hS h4 e hn
      · obtain ⟨_,hu,hS⟩ := large_region h hi neg
        have h4 : 12*(-(p*q))*(p^2+q^2) ≤ 1 := by
          nlinarith only [hu,mul_le_mul_of_nonneg_left hS (neg_nonneg.mpr neg)]
        exact even_tail neg (by linarith) h4 e hn
    · rcases mul_nonneg_iff.mp pos with ⟨hp,hq⟩|⟨hp,hq⟩
      · positivity
      · linarith only [same_sign hp hq e,same_sign hq hp e]
  unfold B; linarith only [m,e.pow_nonneg x,e.pow_nonneg y]

lemma small_odd (h : Local x y p q d) (l : Low x y p q) (i j : ℕ)
    (hn : 5 ≤ i+j) (e : Odd (i+j)) (hd : d ≤ 1/5) : 0 ≤ B x y p q i j := by
  have xl : -(1/5) ≤ x := by linarith [h.lo]
  have yl : -(1/5) ≤ y := by linarith [h.hi,h.tet]
  have tx := power_lower (by norm_num) (by norm_num) xl hn
  have ty := power_lower (by norm_num) (by norm_num) yl hn
  unfold B
  rcases le_total (p*q) 0 with neg|pos
  · obtain ⟨hp,hq⟩ := small_abs h hd l
    have r := opposite_bounds neg e (power_abs hp hq (by norm_num) hn)
      (power_abs hq hp (by norm_num) hn)
    linarith only [r,tx,ty]
  · rcases mul_nonneg_iff.mp pos with ⟨hp,hq⟩|⟨hp,hq⟩
    · exact pos_base h i j hn hp hq
    · have pa : |p| ≤ 1/2 := by rw [abs_of_nonpos hp]; linarith [h.sum,h.d0]
      have qa : |q| ≤ 1/2 := by rw [abs_of_nonpos hq]; linarith [h.sum,h.d0]
      have v := (abs_le.mp (power_abs pa qa (by norm_num) hn)).1
      have w := (abs_le.mp (power_abs qa pa (by norm_num) hn)).1
      linarith only [v,w,tx,ty]

lemma large_odd (h : Local x y p q d) (i j : ℕ)
    (hn : 5 ≤ i+j) (e : Odd (i+j)) (hd : 1/5 ≤ d) : 0 ≤ B x y p q i j := by
  have hs : 0 ≤ p+q := by linarith [h.sum]
  rcases le_total (p*q) 0 with neg|pos
  · obtain ⟨hd',hu,hS⟩ := large_region h hd neg
    have xl : -(9/20) ≤ x := by linarith [h.lo]
    have yl : -(3/10) ≤ y := by linarith [h.hi,h.tet]
    have tx := power_lower (by norm_num) (by norm_num) xl hn
    have ty := power_lower (by norm_num) (by norm_num) yl hn
    have r := bound_large_odd neg hs hu hS e hn
    unfold B; linarith only [r,tx,ty]
  · rcases mul_nonneg_iff.mp pos with ⟨hp,hq⟩|⟨hp,hq⟩
    · exact pos_base h i j hn hp hq
    · exact pos_base h i j hn (by linarith) (by linarith)

theorem cutoff_three (h : Local x y p q d) :
    (∀ i j : ℕ, 0 < i+j → 0 ≤ B x y p q i j) ↔ Low x y p q := by
  constructor
  · exact fun H i j hpos _ => H i j hpos
  intro l i j hpos
  by_cases h3 : i+j ≤ 3
  · exact l i j hpos h3
  rcases Nat.even_or_odd (i+j) with he|ho
  · exact all_even h l i j (by omega) he
  have hn : 5 ≤ i+j := by obtain ⟨k,hk⟩ := ho; omega
  rcases le_total d (1/5) with hd|hd
  · exact small_odd h l i j hn ho hd
  · exact large_odd h i j hn ho hd

#print axioms Five.cutoff_three
end Five

namespace Five
set_option maxHeartbeats 2000000
variable {x y p q d : ℝ}

lemma base_three (h : Local x y p q d) :
    4/9 ≤ 1+15*x^3+20*y^3 := by
  rcases le_total x 0 with hx|hx
  · have z : 0 ≤ 1+3*x := by linarith [h.inv]
    have xv : x/9 ≤ x^3 := by
      have m := mul_nonneg (show 0 ≤ x+1/3 by linarith [h.inv])
        (show 0 ≤ 1/3-x by linarith)
      nlinarith only [mul_nonneg (neg_nonneg.mpr hx) m]
    have z3 : (1+3*x)^3 ≤ 1+3*x := by
      simpa only [pow_one] using pow_le_pow_of_le_one z (by linarith) (show 1 ≤ 3 by decide)
    nlinarith only [xv,z,z3,cubic_mono h.tet]
  rcases le_total x (1/3) with hb|hb
  · have hy : -(1/4) ≤ y := by linarith [h.tet]
    linarith only [cubic_mono hy,pow_nonneg hx 3]
  · have hy : -(3/4)*x ≤ y := by linarith [h.tet]
    nlinarith only [cubic_mono hy,pow_nonneg hx 3]

lemma mixed_three (h : Local x y p q d) : 0 ≤ B x y p q 2 1 := by
  have t := base_three h
  have e : -(4/9) ≤ 12*(p*q)*(p+q) := by
    rcases le_total (p+q) 0 with hs|hs
    · have ha : -(1/2) ≤ p+q := by linarith [h.sum,h.d0]
      have v : p*q ≤ (p+q)^2/4 := by nlinarith [sq_nonneg (p-q)]
      nlinarith only [cubic_mono ha,mul_le_mul_of_nonpos_right v hs]
    · have eq : (p+q)^2 = ((5*d-1)/2)^2 := by rw [h.sum]
      have m : (5*d^2-1)/4 ≤ p*q := by nlinarith only [eq,h.diff]
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m
        (by norm_num : (0:ℝ) ≤ 12)) hs)
      rw [h.sum]
      have pos := mul_nonneg (sq_nonneg (3*d-1))
        (show 0 ≤ 25/6*d+35/18 by linarith [h.d0])
      nlinarith only [pos]
  norm_num [B]
  nlinarith only [t,e]

def Three (x y p q : ℝ) : Prop :=
  0 ≤ B x y p q 1 0 ∧ 0 ≤ B x y p q 1 1 ∧ 0 ≤ B x y p q 3 0

theorem exact_three (h : Local x y p q d) :
    (∀ i j : ℕ, 0 < i+j → 0 ≤ B x y p q i j) ↔ Three x y p q := by
  rw [cutoff_three h]
  constructor
  · intro l
    exact ⟨l 1 0 (by decide) (by decide),l 1 1 (by decide) (by decide),
      l 3 0 (by decide) (by decide)⟩
  rintro ⟨a,b,c⟩ i j h1 h2
  have e := mixed_three h
  have t : 0 ≤ B x y p q 2 0 := by norm_num [B]; positivity
  have options : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=1) ∨
      (i=2 ∧ j=0) ∨ (i=0 ∧ j=3) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨ (i=3 ∧ j=0) := by omega
  rcases options with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | assumption | (norm_num [B] at a b c e t ⊢; nlinarith only [a,b,c,e,t])

#print axioms Five.exact_three
end Five

namespace Five
open ExtTest
set_option maxHeartbeats 1800000

variable {G : Type} [Group G] [Fintype G]
/-- Normalized two-column class table of A5. -/
def Histogram (X Y : G → ℝ) (x y p q : ℝ) : Prop :=
  ∀ F : ℝ → ℝ → ℝ, (∑ g, F (X g) (Y g)) =
    F 1 1+15*F x x+20*F y y+12*(F p q+F q p)

omit [Group G] in
lemma hist_power {X Y : G → ℝ} {x y p q : ℝ} (e : Histogram X Y x y p q) (i j : ℕ) :
    (∑ g, X g^i * Y g^j) = B x y p q i j := by
  simpa only [one_pow,one_mul,← pow_add,B] using e (fun a b => a^i*b^j)

theorem subgroup_three (X : G → ℝ) (tau : G →* G) (cg : Commutators G)
    (pairs : Pairs X (fun g => X (tau g))) (loc : ProperGram X)
    {x y p q d : ℝ} (l : Five.Local x y p q d)
    (e : Histogram X (fun g => X (tau g)) x y p q) :
    SubgroupTests X ↔ Three x y p q := by
  constructor
  · intro h
    have one := h G [MonoidHom.id G] (by simp)
      (fun a b hab => hab (MonoidHom.id G) (by simp)) 1 (by intro g; simp)
    have three := h G [MonoidHom.id G,MonoidHom.id G,MonoidHom.id G] (by simp)
      (fun a b hab => hab (MonoidHom.id G) (by simp)) 1 (by intro g; simp)
    refine ⟨?_,?_,?_⟩
    · rw [← hist_power e]
      simpa [wt,prod] using one
    · rw [← hist_power e]
      simpa using subgroup_graph tau h
    · rw [← hist_power e]
      simpa [wt,prod,pow_succ,mul_assoc] using three
  intro t
  apply subgroups_of_blocks cg pairs loc
  intro i j hij
  rw [hist_power e]
  exact (exact_three l).mpr t i j hij

#print axioms Five.subgroup_three
end Five

namespace Five
set_option maxHeartbeats 3000000

def deg (o a b c d : ℝ) := o+3*a+3*b+4*c+5*d
def at2 (o a b d : ℝ) := o-a-b+d
def at3 (o c d : ℝ) := o+c-d
def sum5 (o a b c : ℝ) := 2*o+a+b-2*c
noncomputable def at5 (o a b c : ℝ) := (sum5 o a b c + Real.sqrt 5*(a-b))/2
def cubic (n x y s t : ℝ) := n^3+15*x^3+20*y^3+3*s*(s^2+15*t^2)

theorem from_restrictions {n x y s t : ℝ} (hn : 0 < n)
    (d1 : 0 ≤ n+2*s+5*x) (d2 : 0 ≤ n+2*s-5*x)
    (d3 : 0 ≤ 2*n-s+5*t) (d4 : 0 ≤ 2*n-s-5*t)
    (tet1 : 0 ≤ n+3*x+8*y) (tet2 : 0 ≤ n+3*x-4*y) (_tri : 0 ≤ n+2*y) :
    Local (x/n) (y/n) ((s+Real.sqrt 5*t)/2/n) ((s-Real.sqrt 5*t)/2/n)
      ((n+2*s)/(5*n)) := by
  constructor
  · apply div_nonneg _ (by positivity); linarith
  · rw [div_le_one (by positivity)]; linarith
  · field_simp
    ring
  · have e : (s+Real.sqrt 5*t)/2/n - (s-Real.sqrt 5*t)/2/n = Real.sqrt 5*t/n := by ring
    rw [e,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    field_simp
    nlinarith only [mul_nonneg d3 d4]
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith

theorem evaluate (o a b c d : ℝ) (hn : 0 < deg o a b c d) :
    Three (at2 o a b d/deg o a b c d) (at3 o c d/deg o a b c d)
      (at5 o a b c/deg o a b c d) (at5 o b a c/deg o a b c d) ↔
     0 ≤ o ∧ 0 ≤ o^2+2*a*b+c^2+d^2 ∧
     0 ≤ cubic (deg o a b c d) (at2 o a b d) (at3 o c d) (sum5 o a b c) (a-b) := by
  let n := deg o a b c d
  let x := at2 o a b d
  let y := at3 o c d
  let p := at5 o a b c
  let q := at5 o b a c
  have h : 0 < n := hn
  have first : 0 ≤ B (x/n) (y/n) (p/n) (q/n) 1 0 ↔ 0 ≤ o := by
    have e : n*B (x/n) (y/n) (p/n) (q/n) 1 0 = 60*o := by
      norm_num [B]
      field_simp
      unfold p q n x y at5 deg at2 at3 sum5
      ring
    rw [← mul_nonneg_iff_of_pos_left h,e]
    simp
  have second : 0 ≤ B (x/n) (y/n) (p/n) (q/n) 1 1 ↔ 0 ≤ o^2+2*a*b+c^2+d^2 := by
    have e : n^2*B (x/n) (y/n) (p/n) (q/n) 1 1 = 60*(o^2+2*a*b+c^2+d^2) := by
      norm_num [B]
      field_simp
      unfold p q n x y at5 deg at2 at3 sum5
      linear_combination -6*(a-b)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    rw [← mul_nonneg_iff_of_pos_left (pow_pos h 2),e]
    simp
  have third : 0 ≤ B (x/n) (y/n) (p/n) (q/n) 3 0 ↔
      0 ≤ cubic n x y (sum5 o a b c) (a-b) := by
    have e : n^3*B (x/n) (y/n) (p/n) (q/n) 3 0 = cubic n x y (sum5 o a b c) (a-b) := by
      norm_num [B]
      field_simp
      unfold p q at5 cubic sum5
      linear_combination 9*(2*o+a+b-2*c)*(a-b)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    rw [← mul_nonneg_iff_of_pos_left (pow_pos h 3),e]
  exact and_congr first (and_congr second third)

#print axioms Five.from_restrictions
#print axioms Five.evaluate
end Five

namespace ExtTest
variable {G K : Type} [Group G] [Group K] [Fintype G] [Fintype K]
set_option maxHeartbeats 1800000

/-- No section or lift of an automorphism is required. -/
lemma descend (p : K →* G) (hp : Function.Surjective p) (D : G → ℝ)
    (h : 0 ≤ ∑ x, D (p x)) : 0 ≤ ∑ a, D a := by
  have trans (a : G) : (∑ x, D (p x)) = ∑ x, D (a*p x) := by
    obtain ⟨k,rfl⟩ := hp a
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun x => ?_
    change D (p k * p x) = D (p (k*x))
    rw [map_mul]
  have right (x : K) : ∑ a, D (a*p x) = ∑ a, D a :=
    Fintype.sum_equiv (Equiv.mulRight (p x)) _ _ fun _ => rfl
  have e : (Fintype.card G : ℝ) * (∑ x, D (p x)) = (Fintype.card K : ℝ)*(∑ a, D a) := by
    calc
      _ = ∑ _a : G, ∑ x, D (p x) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ a : G, ∑ x, D (a*p x) := Fintype.sum_congr _ _ trans
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [right]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<Fintype.card K by exact_mod_cast Fintype.card_pos (α := K))
  rw [← e]
  exact mul_nonneg (by positivity) h

theorem lift_graph (p : K →* G) (hp : Function.Surjective p)
    (tau : G →* G) (X : G → ℝ) (h : SubgroupTests (fun x => X (p x))) :
    0 ≤ ∑ g, X g * X (tau g) := by
  classical
  let S : Subgroup (K × K) := {
    carrier := {a | p a.2 = tau (p a.1)}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change p x.2 = tau (p x.1) at hx
      change p y.2 = tau (p y.1) at hy
      change p (x.2*y.2) = tau (p (x.1*y.1))
      rw [map_mul,map_mul,hx,hy,map_mul]
    inv_mem' := by
      intro x hx
      change p x.2 = tau (p x.1) at hx
      change p x.2⁻¹ = tau (p x.1⁻¹)
      rw [map_inv,map_inv,map_inv,hx] }
  let l := (MonoidHom.fst K K).comp S.subtype
  let r := (MonoidHom.snd K K).comp S.subtype
  have hs : Function.Surjective (p.comp l) := by
    intro g
    obtain ⟨a,ha⟩ := hp g
    obtain ⟨b,hb⟩ := hp (tau g)
    have hm : (a,b) ∈ S := by change p b = tau (p a); rw [ha,hb]
    exact ⟨⟨(a,b),hm⟩,ha⟩
  let _ : Fintype S := Fintype.ofFinite S
  have eq (x : S) : p (r x) = tau (p (l x)) := x.property
  have jf : ∀ x y, (∀ f ∈ [l,r], f x = f y) → x=y := by
    intro x y e
    exact Subtype.ext (Prod.ext (e l (by simp)) (e r (by simp)))
  have z := h S [l,r] (by simp) jf 1 (by intro t; simp)
  apply descend (p.comp l) hs (fun g => X g * X (tau g))
  simpa [wt,prod,eq] using z

omit [Fintype K] in
theorem lifted_subgroups (p : K →* G) {X Y : G → ℝ} (cg : Commutators G)
    (pairs : Pairs X Y) (loc : ProperGram X) (h : AllBlocks X Y) :
    SubgroupTests (fun k => X (p k)) :=
  (pullback p (all_external cg (fun _ _ _ => law_of_pairs pairs)
    (fun _ _ _ => local_of_proper loc) h)).subgroups

theorem quotient_spin (p : K →* G) (hp : Function.Surjective p)
    (X : G → ℝ) (tau : G →* G)
    (cg : Commutators G) (pairs : Pairs X (fun g => X (tau g))) (loc : ProperGram X)
    (a b c d : ℝ) (hn : 0 < Spin.half a b c d)
    (hd : 0 ≤ d) (ha : 0 ≤ a+c+d) (hb : 0 ≤ b+c+d)
    (hist : Spin.Histogram X (fun g => X (tau g))
      (Spin.val3 a b c d/(2*Spin.half a b c d))
      (Spin.val5 a b c d/(2*Spin.half a b c d))
      (Spin.val5 b a c d/(2*Spin.half a b c d))) :
    SubgroupTests (fun k => X (p k)) ↔ 0 ≤ 2*a*b+c^2+d^2 := by
  constructor
  · intro H
    have e := Spin.hist_power hist 1 1 (by decide)
    have q := lift_graph p hp tau X H
    simp only [pow_one,Spin.block] at e
    norm_num at e
    have t := Spin.graph_identity a b c d
    have yn := mul_nonneg (sq_nonneg (2*Spin.half a b c d)) q
    rw [e] at yn
    field_simp at yn
    unfold Spin.score at t
    nlinarith only [t,yn]
  · intro H
    exact (pullback p ((Spin.external_criterion X tau cg (fun _ _ _ => law_of_pairs pairs)
      (fun _ _ _ => local_of_proper loc) a b c d hn hd ha hb hist).mpr H)).subgroups

theorem quotient_five (p : K →* G) (hp : Function.Surjective p)
    (X : G → ℝ) (tau : G →* G) (cg : Commutators G)
    (pairs : Pairs X (fun g => X (tau g))) (loc : ProperGram X)
    {x y u v d : ℝ} (l : Five.Local x y u v d)
    (e : Five.Histogram X (fun g => X (tau g)) x y u v) :
    SubgroupTests (fun k => X (p k)) ↔ Five.Three x y u v := by
  constructor
  · intro h
    have one := h K [MonoidHom.id K] (by simp)
      (fun a b hab => hab (MonoidHom.id K) (by simp)) 1 (by intro g; simp)
    have three := h K [MonoidHom.id K,MonoidHom.id K,MonoidHom.id K] (by simp)
      (fun a b hab => hab (MonoidHom.id K) (by simp)) 1 (by intro g; simp)
    refine ⟨?_,?_,?_⟩
    · rw [← Five.hist_power e]
      apply descend p hp (fun g => X g ^ 1 * X (tau g)^0)
      simpa [wt,prod] using one
    · rw [← Five.hist_power e]
      simpa using lift_graph p hp tau X h
    · rw [← Five.hist_power e]
      apply descend p hp (fun g => X g ^ 3 * X (tau g)^0)
      simpa [wt,prod,pow_succ,mul_assoc] using three
  intro t
  apply lifted_subgroups p cg pairs loc
  intro i j hij
  rw [Five.hist_power e]
  exact (Five.exact_three l).mpr t i j hij

#print axioms ExtTest.quotient_five
#print axioms ExtTest.quotient_spin
end ExtTest

namespace Five
/-- Integer scores. The third entry is sixty times the third multiplicity. -/
def scoresZ (o a b c d : ℤ) : ℤ × ℤ × ℤ :=
  let n := o+3*a+3*b+4*c+5*d
  let x := o-a-b+d
  let y := o+c-d
  let s := 2*o+a+b-2*c
  (o, o^2+2*a*b+c^2+d^2, n^3+15*x^3+20*y^3+3*s*(s^2+15*(a-b)^2))

/-- Integral proper-restriction cone, written with all three maximal subgroup types. -/
def validZ (o a b c d : ℤ) : Bool :=
  let n := o+3*a+3*b+4*c+5*d
  let x := o-a-b+d
  let y := o+c-d
  let s := 2*o+a+b-2*c
  decide (0 < n ∧ 0 ≤ n+3*x+8*y ∧ 0 ≤ n+3*x-4*y ∧ 0 ≤ n-x ∧
    5*|x| ≤ n+2*s ∧ 5*|a-b| ≤ 2*n-s ∧ 3*|x| ≤ n+2*y ∧ y ≤ n)

def hasScores (o a b c d r s t : ℤ) : Bool :=
  validZ o a b c d && decide (scoresZ o a b c d = (r,s,60*t))

theorem eight_patterns :
    hasScores 1 1 1 (-1) 0 1 4 11 = true ∧
    hasScores (-1) 0 0 1 1 (-1) 3 5 = true ∧
    hasScores 0 1 (-1) 0 1 0 (-1) 2 = true ∧
    hasScores 0 1 (-1) 2 0 0 2 (-4) = true ∧
    hasScores (-1) 2 (-1) 1 1 (-1) (-1) 0 = true ∧
    hasScores (-1) 1 (-1) 1 1 (-1) 1 (-7) = true ∧
    hasScores 0 1 (-1) 1 0 0 (-1) (-5) = true ∧
    hasScores (-1) 2 (-2) 1 1 (-1) (-5) (-43) = true := by
  decide +kernel

#print axioms Five.eight_patterns
end Five
