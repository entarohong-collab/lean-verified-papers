module

public import Q1.PellBands

@[expose] public section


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
