import Mathlib

/-!
# The residue test does not characterize mixed-integer convex representability

`R(X,d)`: for every `m ≥ 2` there is a coloring of `X` with `m^d` colors such that for two points
of one color all grid points `(1-k/m) p + (k/m) q`, `0 ≤ k ≤ m`, lie in `X`.
`residue_necessary` proves the classical fact that a representation with `d` integer variables
forces `R(X,d)` (residues of the integer witnesses modulo `m`).

The staircase `T` below has losses `2^{-(i+3)}`. It is compact and star-shaped, it passes the
residue test `R(T,d)` for every `d ≥ 1`, and in fact every band `[1/m, 1-1/m]` needs only
`⌊log₂ m⌋ + 2` colors. Yet no convex set represents it with one integer variable, and it is not a
finite union of convex sets. The scale, the cap and several basic lemmas are copied from
`Standalone.lean` in the Question 1 sources (namespaces PellLoss, Lift, PellMid, PellWide); only the
losses and the obstruction are new.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set

namespace SlowColors
noncomputable section

/-! ### Pell scale, copied -/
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

abbrev Plane := ℝ × ℝ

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

def cap : Set Plane := {p | p.1^2 ≤ p.2}
def unitBox : Set Plane := Set.Icc (0,0) (1,1)

lemma boxed {p : Plane} : p ∈ unitBox ↔
    (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 := Iff.rfl

lemma box_convex : Convex ℝ unitBox := by
  intro p hp q hq a b ha hb e
  obtain ⟨⟨u,v⟩,w,x⟩ := boxed.mp hp
  obtain ⟨⟨i,j⟩,k,l⟩ := boxed.mp hq
  apply boxed.mpr
  change (0 ≤ a*p.1+b*q.1 ∧ 0 ≤ a*p.2+b*q.2) ∧ a*p.1+b*q.1 ≤ 1 ∧ a*p.2+b*q.2 ≤ 1
  refine ⟨⟨by positivity,by positivity⟩,?_,?_⟩ <;> nlinarith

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

/-! ### New losses -/

/-- The new losses: `2^{-(i+3)}`. -/
def loss (i : ℕ) : ℝ := (1/2:ℝ)^(i+3)

lemma loss_pos (i : ℕ) : 0 < loss i := by unfold loss; positivity

lemma loss_anti {i j : ℕ} (e : i ≤ j) : loss j ≤ loss i := by
  unfold loss
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma loss_bound (i : ℕ) : loss i ≤ 1/8 :=
  (loss_anti (Nat.zero_le i)).trans (by norm_num [loss])

def h (i : ℕ) : ℝ := (1-loss i) * (t i)^2
def tip (i : ℕ) : Plane := (t i,h i)
def spike (i : ℕ) : Set Plane := {p | p.1 ≤ t i ∧ h i ≤ p.2}
def T : Set Plane := unitBox ∩ (cap ∪ {p | ∃ i, p ∈ spike i})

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
    T=unitBox ∩ (cap ∪ ⋂ n : ℕ, ({p : Plane | p.1 ≤ t (n+1)} ∪ {p : Plane | h n ≤ p.2})) := by
  ext p
  constructor
  · rintro ⟨b,hp|⟨i,u,v⟩⟩
    · exact ⟨b,.inl hp⟩
    · refine ⟨b,.inr (Set.mem_iInter.mpr ?_)⟩
      intro n
      rcases le_or_gt i n with k|k
      · exact .inr ((h_anti k).trans v)
      · exact .inl (u.trans (t_anti k))
  · rintro ⟨b,hp|hp⟩
    · exact ⟨b,.inl hp⟩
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
    have r := Set.mem_iInter.mp hp i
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
  rcases hp.2 with z|⟨i,x,y⟩
  · exact .inl ((pow_le_pow_left₀ (boxed.mp b).1.1 u 2).trans (le_trans z v))
  · exact .inr ⟨i,u.trans x,y.trans v⟩

theorem star : StarConvex ℝ (0,1) T := by
  intro p hp a b ha hb e
  have c : ((0,1):Plane) ∈ unitBox := boxed.mpr (by norm_num)
  refine up_left hp (box_convex c hp.1 ha hb e) ?_ ?_
  · change a * 0 + b * p.1 ≤ p.1
    nlinarith [(boxed.mp hp.1).1.1]
  · change p.2 ≤ a * 1 + b * p.2
    nlinarith [(boxed.mp hp.1).2.2]

/-! ### Band colorings, adapted from PellWide -/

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
    rcases lt_trichotomy i j with z|rfl|z
    · exact cross p.property q.property s x z ha hb e (tail i r) (tail j w)
    · exact ⟨box,.inr ⟨i,convex_spike i s x ha hb e⟩⟩
    · rw [add_comm]
      exact cross q.property p.property x s z hb ha (by linarith)
        (by rw [mul_comm]; exact tail _ w) (by rw [mul_comm]; exact tail _ r)
  · exact ⟨box,.inr ⟨i.val,convex_spike _ u v ha hb e⟩⟩

/-- One coloring with `n` colors makes all weights in `[δ, 1-δ]` safe. -/
def SafeBand (X : Set Plane) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ c : X → Fin n, ∀ p q : X, c p = c q →
    ∀ a b : ℝ, δ ≤ a → δ ≤ b → a+b=1 → a • p.val + b • q.val ∈ X

lemma band_product {δ a b : ℝ} (ha : δ ≤ a) (hb : δ ≤ b) (e : a+b=1) : δ*(1-δ) ≤ a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem band {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (smallLoss : ∀ i ≥ N, loss i ≤ δ*(1-δ)/2) :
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
  have := band_product ha hb hab
  linarith

/-- Losses beyond `N` are small enough for the band `[1/m, 1-1/m]` once `m ≤ 2^(N+1)`. -/
theorem colors_of (m N : ℕ) (hm : 2 ≤ m) (hN : m ≤ 2^(N+1)) :
    SafeBand T (1/(m:ℝ)) (N+2) := by
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mpos : (0:ℝ) < m := by linarith
  apply band (by positivity) N
  intro i hi
  have Q : (m:ℝ) ≤ 2^(N+1) := by exact_mod_cast hN
  have l1 : loss i ≤ loss N := loss_anti hi
  have l2 : loss N = 1/(4 * 2^(N+1)) := by
    unfold loss
    rw [one_div_pow, pow_add 2 (N+1) 2]
    norm_num
    ring
  have l3 : 1/(4 * (2:ℝ)^(N+1)) ≤ 1/(4*(m:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have l4 : 1/(4*(m:ℝ)) ≤ (1/(m:ℝ))*(1-1/(m:ℝ))/2 := by
    rw [show (1/(m:ℝ))*(1-1/(m:ℝ))/2 = ((m:ℝ)-1)/(2*(m:ℝ)^2) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- The residue count: `m` colors for the band `[1/m, 1-1/m]`. -/
theorem residue_colors (m : ℕ) (hm : 2 ≤ m) : SafeBand T (1/(m:ℝ)) m := by
  have h := colors_of m (m-2) hm (by
    have := @Nat.lt_two_pow_self (m-1)
    rw [show m-2+1 = m-1 by omega]
    omega)
  rwa [show m-2+2 = m by omega] at h

/-- Logarithmically many colors suffice for every band. -/
theorem log_colors (m : ℕ) (hm : 2 ≤ m) : SafeBand T (1/(m:ℝ)) (Nat.log 2 m + 2) :=
  colors_of m (Nat.log 2 m) hm (Nat.lt_pow_succ_log_self (by norm_num) m).le

/-! ### The residue test -/

def ResidueTest (X : Set Plane) (d : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ c : X → Fin (m^d), ∀ p q : X, c p = c q →
    ∀ k : ℕ, k ≤ m → (1-(k:ℝ)/m) • p.val + ((k:ℝ)/m) • q.val ∈ X

lemma band_to_grid {X : Set Plane} {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ m^1)
    (hX : SafeBand X (1/(m:ℝ)) n) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : X → Fin (m^d), ∀ p q : X, c p = c q →
      ∀ k : ℕ, k ≤ m → (1-(k:ℝ)/m) • p.val + ((k:ℝ)/m) • q.val ∈ X := by
  obtain ⟨c,hc⟩ := hX
  have le : n ≤ m^d := hn.trans (Nat.pow_le_pow_right (by omega) hd)
  refine ⟨fun p => Fin.castLE le (c p),?_⟩
  intro p q same k hk
  have same' : c p = c q := Fin.castLE_injective le same
  have mpos : (0:ℝ) < m := by have : (2:ℝ) ≤ m := by exact_mod_cast hm
                              linarith
  rcases Nat.eq_zero_or_pos k with z|kpos
  · subst z; simp [p.property]
  rcases eq_or_lt_of_le hk with z|klt
  · subst z
    have : (k:ℝ)/k = 1 := div_self mpos.ne'
    rw [this]; simp [q.property]
  apply hc p q same' _ _ _ _ (by ring)
  · rw [le_sub_iff_add_le, ← add_div, div_le_one mpos]
    have : (k:ℝ)+1 ≤ m := by exact_mod_cast klt
    linarith
  · rw [div_le_div_iff_of_pos_right mpos]
    exact_mod_cast kpos

theorem passes (d : ℕ) (hd : 1 ≤ d) : ResidueTest T d := fun m hm =>
  band_to_grid hm (by simp) (residue_colors m hm) d hd

/-- Necessity of the residue test, for any convex lift with `d` integer variables. -/
def Realizes {d : ℕ} {F : Type*} (K : Set ((Plane × (Fin d → ℝ)) × F)) (X : Set Plane) :
    Prop := ∀ x, x ∈ X ↔ ∃ z : Fin d → ℤ, ∃ y : F, ((x, fun k => (z k : ℝ)), y) ∈ K

lemma grid_integral {d m : ℕ} (hm : 0 < m) (u v : Fin d → ℤ)
    (same : ∀ k, u k % (m:ℤ) = v k % (m:ℤ)) (j : ℕ) :
    ∃ w : Fin d → ℤ, (fun k => (w k : ℝ)) =
      (1-(j:ℝ)/m) • (fun k => (u k : ℝ)) + ((j:ℝ)/m) • (fun k => (v k : ℝ)) := by
  have dv : ∀ k, (m:ℤ) ∣ v k - u k := fun k => Int.ModEq.dvd (same k)
  choose q hq using dv
  refine ⟨fun k => u k + j * q k, ?_⟩
  funext k
  have mR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : (v k : ℝ) - u k = m * q k := by exact_mod_cast hq k
  have hv : (v k : ℝ) = u k + m * q k := by linarith
  have c : (j:ℝ)/m * (m * q k) = j * q k := by field_simp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [hv]
  linear_combination (-1:ℝ) * c

theorem residue_necessary {d : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × (Fin d → ℝ)) × F)) (cv : Convex ℝ K) (X : Set Plane)
    (rep : Realizes K X) : ResidueTest X d := by
  intro m hm
  choose z y mem using fun p : X => (rep p.val).mp p.property
  let code : X → (Fin d → Fin m) := fun p k =>
    ⟨((z p k) % (m:ℤ)).toNat, by
      have pos : 0 < (m:ℤ) := by omega
      have := Int.emod_lt_of_pos (z p k) pos
      have := Int.emod_nonneg (z p k) pos.ne'
      omega⟩
  have card : Fintype.card (Fin d → Fin m) = m^d := by simp
  let f := Fintype.equivFinOfCardEq card
  refine ⟨fun p => f (code p), ?_⟩
  intro p q same k hk
  have same' : code p = code q := f.injective same
  have res : ∀ i, z p i % (m:ℤ) = z q i % (m:ℤ) := by
    intro i
    have e := congrArg Fin.val (congrFun same' i)
    simp only [code] at e
    have pos : 0 < (m:ℤ) := by omega
    have a := Int.emod_nonneg (z p i) pos.ne'
    have b := Int.emod_nonneg (z q i) pos.ne'
    omega
  obtain ⟨w, ew⟩ := grid_integral (by omega) (z p) (z q) res k
  have mR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have kR : (k:ℝ)/m ≤ 1 := by rw [div_le_one mR]; exact_mod_cast hk
  have cm := cv (mem p) (mem q) (by linarith : (0:ℝ) ≤ 1-(k:ℝ)/m)
    (div_nonneg (Nat.cast_nonneg k) mR.le : (0:ℝ) ≤ (k:ℝ)/m) (by ring)
  apply (rep _).mpr
  refine ⟨w, (1-(k:ℝ)/m) • y p + ((k:ℝ)/m) • y q, ?_⟩
  rw [ew]
  exact cm

/-! ### The obstruction -/

lemma hole (i : ℕ) (p : Plane) (x : t i/10 < p.1) (y : p.2 < h i)
    (b : p.2 < p.1^2) : p ∉ T := by
  rintro ⟨_,z|⟨j,u,v⟩⟩
  · exact b.not_ge z
  · rcases le_or_gt j i with e|e
    · exact y.not_ge ((h_anti e).trans v)
    · linarith only [u,x,t_sep e]

/-- Moving from `tip i` toward any point lower than `tip i` with nonnegative abscissa by a
    weight at most `loss i / 2` leaves `T`. -/
theorem window {i : ℕ} {q : Plane} (q1 : 0 ≤ q.1) (q2 : q.2 < h i) {b : ℝ}
    (b0 : 0 < b) (b1 : b ≤ loss i / 2) : (1-b) • tip i + b • q ∉ T := by
  have b16 : b ≤ 1/16 := by linarith [loss_bound i]
  have w : (1-b) * h i + b * q.2 < h i := by nlinarith
  have x : t i/10 < (1-b)*t i+b*q.1 := by
    nlinarith [mul_le_mul_of_nonneg_right b16 (t_pos i).le, t_pos i, mul_nonneg b0.le q1]
  apply hole i _ x w
  change (1-b)*h i + b*q.2 < ((1-b)*t i + b*q.1)^2
  have aux : 1-loss i ≤ (1-b)^2 := by nlinarith [sq_nonneg b]
  have z : 0 ≤ (1-b)*t i := mul_nonneg (by linarith) (t_pos i).le
  apply lt_of_lt_of_le w
  have l : h i ≤ ((1-b)*t i)^2 := by
    unfold h
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right aux (by positivity)
  exact l.trans (pow_le_pow_left₀ z (le_add_of_nonneg_right (mul_nonneg b0.le q1)) 2)

theorem out {i j : ℕ} (lt : i < j) {b : ℝ} (b0 : 0 < b) (b1 : b ≤ loss i / 2) :
    (1-b) • tip i + b • tip j ∉ T :=
  window (t_pos j).le (h_strict lt) b0 b1

/-- Not a finite union of convex sets. -/
theorem no_finite_cover {I : Type*} [Finite I] (C : I → Set Plane)
    (hC : ∀ i, Convex ℝ (C i)) : T ≠ ⋃ i, C i := by
  intro eq
  have f : ∀ n, ∃ i, tip n ∈ C i := fun n =>
    Set.mem_iUnion.mp (eq ▸ tip_in n : tip n ∈ ⋃ i, C i)
  choose c hc using f
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite c
  have bad : ∀ a b, a < b → c a = c b → False := by
    intro a b lt same
    have b0 : 0 < loss a / 2 := by have := loss_pos a; positivity
    apply out lt b0 le_rfl
    rw [eq]
    exact Set.mem_iUnion.mpr ⟨c a, hC _ (hc a) (by rw [same]; exact hc b)
      (by linarith [loss_bound a] : (0:ℝ) ≤ 1 - loss a / 2) b0.le (by ring)⟩
  rcases lt_or_gt_of_ne ne with z|z
  · exact bad i j z e
  · exact bad j i z e.symm

/-- No convex lift with one integer variable, closed or not, with any continuous part. -/
theorem not_one_integer {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Set ((Plane × (Fin 1 → ℝ)) × F)) (cv : Convex ℝ K) : ¬ Realizes K T := by
  intro rep
  choose z y mem using fun i => (rep (tip i)).mp (tip_in i)
  let w : ℕ → ℤ := fun i => z i 0
  have lift : ∀ (i j : ℕ) (b : ℝ) (z' : ℤ), 0 ≤ b → b ≤ 1 →
      (z' : ℝ) = (1-b) * w i + b * w j → (1-b) • tip i + b • tip j ∈ T := by
    intro i j b z' b0 b1 ez
    apply (rep _).mpr
    refine ⟨fun _ => z', (1-b) • y i + b • y j, ?_⟩
    have m := cv (mem i) (mem j) (by linarith : 0 ≤ 1-b) b0 (by ring)
    convert m using 3
    funext k
    have k0 : k = 0 := Subsingleton.elim k 0
    subst k0
    exact ez
  by_cases rpt : ∃ i j, i < j ∧ w i = w j
  · obtain ⟨i,j,lt,e⟩ := rpt
    have b0 : 0 < loss i / 2 := by have := loss_pos i; positivity
    apply out lt b0 le_rfl
    apply lift i j _ (w i) b0.le (by linarith [loss_bound i])
    rw [e]; ring
  · simp only [not_exists, not_and] at rpt
    have inj : Function.Injective w := by
      intro i j e
      rcases lt_trichotomy i j with z|z|z
      · exact (rpt i j z e).elim
      · exact z
      · exact (rpt j i z e.symm).elim
    have fin : (w ⁻¹' Set.Ioo (w 0 - 16) (w 0 + 16)).Finite :=
      (Set.finite_Ioo _ _).preimage inj.injOn
    obtain ⟨k,hk⟩ := fin.exists_notMem
    have hk' : ¬ (w 0 - 16 < w k ∧ w k < w 0 + 16) := hk
    have k0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with z|z
      · subst z; omega
      · exact z
    let D : ℤ := w k - w 0
    have Dabs : (16:ℤ) ≤ |D| := by
      rcases le_or_gt 0 D with hD|hD
      · rw [abs_of_nonneg hD]; omega
      · rw [abs_of_neg hD]; omega
    have DR : (16:ℝ) ≤ |(D:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Dabs
    have Dpos : (0:ℝ) < |(D:ℝ)| := by linarith
    let b : ℝ := 1/|(D:ℝ)|
    have b0 : 0 < b := by positivity
    have b1 : b ≤ loss 0 / 2 := by
      have : loss 0 / 2 = 1/16 := by norm_num [loss]
      rw [this]
      exact one_div_le_one_div_of_le (by norm_num) DR
    apply out k0 b0 b1
    apply lift 0 k b (w 0 + Int.sign D) b0.le (by linarith [loss_bound 0])
    have sgn : ((Int.sign D : ℤ) : ℝ) * |(D:ℝ)| = D := by
      rw [← Int.cast_abs]; exact_mod_cast Int.sign_mul_abs D
    have eD : (D:ℝ) = (w k:ℝ) - (w 0:ℝ) := by push_cast [D]; ring
    have hb : b * |(D:ℝ)| = 1 := one_div_mul_cancel Dpos.ne'
    push_cast
    linear_combination (-((Int.sign D : ℤ) : ℝ)) * hb + b * sgn + b * eD

/-- Summary. One compact star-shaped planar set passes the residue test for every `d ≥ 1` and
    has logarithmically many band colors, but it admits no convex lift with one integer
    variable and is not a finite union of convex sets. -/
theorem residue_test_insufficient : ∃ X : Set Plane,
    IsCompact X ∧ StarConvex ℝ (0,1) X ∧ (∀ d, 1 ≤ d → ResidueTest X d) ∧
    (∀ m : ℕ, 2 ≤ m → SafeBand X (1/(m:ℝ)) (Nat.log 2 m + 2)) ∧
    (∀ (F : Type) [AddCommGroup F] [Module ℝ F] (K : Set ((Plane × (Fin 1 → ℝ)) × F)),
      Convex ℝ K → ¬ Realizes K X) ∧
    (∀ (n : ℕ) (C : Fin n → Set Plane), (∀ i, Convex ℝ (C i)) → X ≠ ⋃ i, C i) :=
  ⟨T, compact, star, passes, log_colors, fun _ _ _ K cv => not_one_integer K cv,
    fun _ C hC => no_finite_cover C hC⟩

end
end SlowColors

#print axioms SlowColors.compact
#print axioms SlowColors.star
#print axioms SlowColors.residue_colors
#print axioms SlowColors.log_colors
#print axioms SlowColors.passes
#print axioms SlowColors.residue_necessary
#print axioms SlowColors.window
#print axioms SlowColors.no_finite_cover
#print axioms SlowColors.not_one_integer
#print axioms SlowColors.residue_test_insufficient
