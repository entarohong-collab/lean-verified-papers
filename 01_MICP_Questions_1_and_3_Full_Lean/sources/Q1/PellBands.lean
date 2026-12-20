import PellMidpoint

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
