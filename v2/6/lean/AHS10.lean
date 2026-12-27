module

public import Escape
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section


/- Finite Fourier separation for families of integral slopes.
   Applied to the actual observer relation of AHS Conjecture 10. -/
noncomputable section
namespace AuditC10
open AHSC10 MeasureTheory UnitAddTorus AddCircle Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {ι α : Type} [Fintype ι]

def circuit (v : ι → ℤ) (t : UnitAddCircle) : UnitAddTorus ι := fun i => v i • t

omit [Fintype ι] in
theorem continuous_circuit (v : ι → ℤ) : Continuous (circuit v) :=
  continuous_pi fun i => continuous_id.zsmul (v i)

theorem circuit_character (m v : ι → ℤ) (t : UnitAddCircle) :
    mFourier m (circuit v t) = fourier (∑ i, m i * v i) t := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, circuit, fourier_apply, smul_smul]
  generalize (Finset.univ : Finset ι) = F
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, add_smul, toCircle_add, Circle.coe_mul]

theorem circuit_integral_zero {m : ι → ℤ} (hm : m ≠ 0) :
    (∫ z, mFourier m z) = 0 := by
  simpa only [eq_false_intro (Ne.symm hm), ite_false, ContinuousMap.inner_toLp, ← mFourier_neg,
    ← mFourier_add, neg_zero, zero_add, add_zero] using!
      (orthonormal_iff_ite.mp (orthonormal_mFourier (d := ι))) 0 m

theorem circle_integral_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ t : UnitAddCircle, fourier n t) = 0 := by
  simpa only [eq_false_intro (Ne.symm hn), ite_false, ContinuousMap.inner_toLp, ← fourier_neg,
    ← fourier_add, neg_zero, zero_add, add_zero] using!
      (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ)))) 0 n

/-- No fixed nonzero integral frequency vanishes infinitely often. -/
def Escapes (v : α → ι → ℤ) : Prop :=
  ∀ m : ι → ℤ, m ≠ 0 → ∀ᶠ a in cofinite, (∑ i, m i * v a i) ≠ 0

theorem polynomial_average {v : α → ι → ℤ} (hv : Escapes v)
    (f : C(UnitAddTorus ι, ℂ)) (hf : f ∈ Submodule.span ℂ (range mFourier)) :
    ∀ᶠ a in cofinite, (∫ t, f (circuit (v a) t)) = ∫ z, f z := by
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m,rfl⟩ := hp
    by_cases hm : m = 0
    · subst m
      simp [mFourier_zero]
    filter_upwards [hv m hm] with a ha
    simp_rw [circuit_character, circle_integral_zero ha, circuit_integral_zero hm]
  | zero => simp
  | add f g _ _ if' ig =>
    filter_upwards [if',ig] with a ha hb
    simp only [ContinuousMap.add_apply]
    rw [integral_add, integral_add, ha, hb]
    all_goals first
      | exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      | exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      | exact (f.continuous.comp (continuous_circuit _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      | exact (g.continuous.comp (continuous_circuit _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  | smul c f _ ih =>
    filter_upwards [ih] with a ha
    simp only [ContinuousMap.smul_apply,integral_smul,ha]

theorem int_bound {G : Type} [MeasureSpace G]
    [IsProbabilityMeasure (volume : Measure G)] {f : G → ℂ} {r : ℝ}
    (hr : ∀ z, ‖f z‖ ≤ r) : ‖∫ z, f z‖ ≤ r := by
  simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure G)) (ae_of_all _ hr)

theorem circuit_hits {v : α → ι → ℤ} (hv : Escapes v)
    {W : Set (UnitAddTorus ι)} (hw : IsOpen W) (hn : W.Nonempty) :
    ∀ᶠ a in cofinite, ∃ t, circuit (v a) t ∈ W := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hw z hz
  let b : UnitAddTorus ι → ℝ := fun x => max (r - dist x z) 0
  have hb : Continuous b := by unfold b; fun_prop
  have hpos : 0 < ∫ x, b x := by
    apply hb.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun _ => le_max_right _ _) (x := z)
    simpa only [b, dist_self,sub_zero,max_eq_left hr.le] using hr.ne'
  let f : C(UnitAddTorus ι, ℂ) := ⟨fun x => (b x : ℂ),Complex.continuous_ofReal.comp hb⟩
  have hnz : 0 < ‖∫ z, f z‖ := by
    change 0 < ‖∫ z, (b z : ℂ)‖
    rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
    exact hpos
  let ε := ‖∫ z, f z‖ / 3
  have hε : 0 < ε := by unfold ε; positivity
  have hcl : f ∈ closure (↑(Submodule.span ℂ (range (mFourier (d := ι)))) : Set C(UnitAddTorus ι, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    trivial
  obtain ⟨p,hp,hfp⟩ := Metric.mem_closure_iff.mp hcl ε hε
  have hd (x : UnitAddTorus ι) : ‖f x - p x‖ ≤ ε := by
    rw [dist_eq_norm] at hfp
    exact ((f-p).norm_coe_le_norm x).trans hfp.le
  filter_upwards [polynomial_average hv p hp] with a he
  by_contra! bad
  have h1 : ‖∫ z, p z‖ ≤ ε := by
    rw [← he]
    apply int_bound
    intro t
    have ht := mt (@hsub _) (bad t)
    have hle := le_of_not_gt (show ¬ dist (circuit (v a) t) z < r from ht)
    have hzero : f (circuit (v a) t) = 0 := by
      simp [f,b,max_eq_right (sub_nonpos.mpr hle)]
    simpa [hzero] using hd (circuit (v a) t)
  have h2 : ‖(∫ z, f z) - ∫ z, p z‖ ≤ ε := by
    rw [← integral_sub]
    · exact int_bound hd
    · exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold ε at h1 h2
  linarith [norm_le_norm_sub_add (∫ z, f z) (∫ z, p z)]

end AuditC10
end
noncomputable section
namespace AuditC10
open AHSC10 Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {α : Type}

def LongDirection {n : ℕ} (b : α → Fin n → ℤ) : Prop :=
  ∀ m : Fin n → ℤ, m ≠ 0 → ∀ c : ℤ, ∀ᶠ a in cofinite, (∑ i, m i * b a i) ≠ c

theorem circle_difference (x y : ℝ) (h : (x : UnitAddCircle) = y) :
    ∃ z : ℤ, x = z + y := by
  have hh := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).mp h.symm
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  rw [zsmul_eq_mul, mul_one] at hz
  exact ⟨z, by linarith⟩

theorem real_hits {n : ℕ} {b : α → Fin n → ℤ} (hb : LongDirection b)
    {W : Set (Fin (n+1) → ℝ)} (hw : IsOpen W) (hn : W.Nonempty) :
    ∀ᶠ a in cofinite, ∃ (t : ℝ) (z : Fin n → ℤ),
      Fin.cons (α := fun _ => ℝ) t (fun i => (z i : ℝ) - t * (b a i : ℝ)) ∈ W := by
  let v (a : α) : Fin (n+1) → ℤ := Fin.cons 1 (fun i => -b a i)
  have hv : Escapes v := by
    intro m hm
    by_cases he : Fin.tail m = 0
    · have hc : m 0 ≠ 0 := by
        intro hh
        apply hm
        funext i
        refine Fin.cases hh (fun j => ?_) i
        exact congrFun he j
      have ht (i : Fin n) : m i.succ = 0 := congrFun he i
      filter_upwards with a
      simp [Fin.sum_univ_succ,v,ht,hc]
    filter_upwards [hb (Fin.tail m) he (m 0)] with a ha
    simp only [Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ, mul_one, mul_neg,
      Finset.sum_neg_distrib, ne_eq, add_neg_eq_zero]
    exact Ne.symm ha
  let π : (Fin (n+1) → ℝ) → UnitAddTorus (Fin (n+1)) := fun x i => (x i : UnitAddCircle)
  have ho : IsOpenMap π :=
    IsOpenMap.piMap (f := fun (_ : Fin (n+1)) (x : ℝ) => (x : UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  filter_upwards [circuit_hits hv (ho W hw) (hn.image π)] with a ha
  obtain ⟨t,x,hx,he⟩ := ha
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) t
  have step (i : Fin (n+1)) : ∃ z : ℤ, x i = z + (v a i : ℝ) * r := by
    apply circle_difference
    rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]
    exact congrFun he i
  choose w h using step
  refine ⟨x 0, fun i => w i.succ + w 0 * b a i, ?_⟩
  have eq : Fin.cons (α := fun _ => ℝ) (x 0)
      (fun i => ((w i.succ + w 0 * b a i : ℤ) : ℝ) - x 0 * (b a i : ℝ)) = x := by
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    rw [Fin.cons_succ,h j.succ, h 0]
    simp only [v, Fin.cons_zero, Fin.cons_succ]
    push_cast
    ring
  rwa [eq]

abbrev Body3 (X : Finset Z3) := convexHull ℝ (ofZ3 '' (X : Set Z3))

theorem body_pt {X : Finset Z3} {x : Z3} (h : x ∈ X) : ofZ3 x ∈ Body3 X :=
  subset_convexHull ℝ _ ⟨x,h,rfl⟩

def boxVol (a b c : R3) : ℝ :=
   a.1 * (b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1 * (b.1*c.2.2-b.2.2*c.1) +
   a.2.2 * (b.1*c.2.1-b.2.1*c.1)

theorem cramer3 (a b c : R3) (hn : boxVol a b c ≠ 0) (x : R3) :
    (boxVol x b c / boxVol a b c) • a + (boxVol a x c / boxVol a b c) • b +
      (boxVol a b x / boxVol a b c) • c = x := by
  have eq : boxVol x b c • a + boxVol a x c • b + boxVol a b x • c =
      boxVol a b c • x := by
    ext <;> simp [boxVol] <;> ring
  apply (smul_right_injective _ hn)
  simp only [smul_add,smul_smul,mul_div_cancel₀ _ hn,eq]

theorem body_interior (X : Finset Z3) (hf : FullDim3 X) : (interior (Body3 X)).Nonempty := by
  obtain ⟨p,hp,q,hq,r,hr,s,hz,hd⟩ := hf
  let a := ofZ3 q - ofZ3 p
  let b := ofZ3 r - ofZ3 p
  let c := ofZ3 s - ofZ3 p
  have hn : boxVol a b c ≠ 0 := by
    dsimp [boxVol,a,b,c,ofZ3]
    dsimp [det3Z] at hd
    exact_mod_cast hd
  let w := (1/4:ℝ) • (ofZ3 p + ofZ3 q + ofZ3 r + ofZ3 s)
  let i (x : R3) := boxVol (x-w) b c / boxVol a b c
  let j (x : R3) := boxVol a (x-w) c / boxVol a b c
  let k (x : R3) := boxVol a b (x-w) / boxVol a b c
  have ci : Continuous i := by unfold i boxVol; fun_prop
  have cj : Continuous j := by unfold j boxVol; fun_prop
  have ck : Continuous k := by unfold k boxVol; fun_prop
  refine ⟨w,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hw : i w = 0 ∧ j w = 0 ∧ k w = 0 := by simp [i,j,k,boxVol]
  have pos (f : R3 → ℝ) (h : Continuous f) (h0 : f w = 0) :
      ∀ᶠ x in 𝓝 w, 0 < 1/4 + f x :=
    (isOpen_lt continuous_const (continuous_const.add h)).mem_nhds (by simp [h0])
  filter_upwards [pos i ci hw.1,pos j cj hw.2.1,pos k ck hw.2.2,
    pos (fun x => -(i x + j x + k x)) (by fun_prop) (by simp [hw])] with x hi hj hk he
  apply mem_convexHull_of_exists_fintype
    ![1/4 + -(i x + j x + k x),1/4 + i x,1/4 + j x,1/4 + k x]
    ![ofZ3 p,ofZ3 q,ofZ3 r,ofZ3 s]
  · intro l
    fin_cases l
    exact he.le
    exact hi.le
    exact hj.le
    exact hk.le
  · simp [Fin.sum_univ_succ]; ring
  · intro l
    fin_cases l
    exact ⟨p,hp,rfl⟩
    exact ⟨q,hq,rfl⟩
    exact ⟨r,hr,rfl⟩
    exact ⟨s,hz,rfl⟩
  · have h : i x • a + j x • b + k x • c = x - w := cramer3 a b c hn (x-w)
    simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    calc
      _ = w + (i x • a + j x • b + k x • c) := by
        unfold a b c w
        module
      _ = _ := by rw [h]; abel

theorem large_component {n : ℕ} {b : α → Fin n → ℤ} (hb : LongDirection b)
    (j : Fin n) (M : ℝ) : ∀ᶠ a in cofinite, M < |(b a j : ℝ)| := by
  obtain ⟨K,hK⟩ := exists_int_gt M
  have h (c : ℤ) : ∀ᶠ a in cofinite, b a j ≠ c := by
    let m (i : Fin n) : ℤ := if i = j then 1 else 0
    have hn : m ≠ 0 := fun e => by simpa [m] using congrFun e j
    simpa [m,ite_mul] using hb m hn c
  have e : ∀ᶠ a in cofinite, ∀ i ∈ Icc (-K) K, b a j ≠ i :=
    (eventually_all_finite (finite_Icc _ _)).mpr fun c _ => h c
  filter_upwards [e] with a ha
  by_contra! he
  have le : |b a j| ≤ K := by exact_mod_cast he.trans hK.le
  exact ha _ (abs_le.mp le) rfl

theorem no_tube [Infinite α] {X : Finset Z3} (hl : LatticeConvex3 X)
    (y : α → Z3) (hy : ∀ a, IsObserver3 X (y a))
    {n : ℕ} (j : Fin n) {b : α → Fin n → ℤ} (hb : LongDirection b)
    (hj : ∀ a, b a j = (y a).2.2)
    (F : (Fin (n+1) → ℝ) → R3) (hF : Continuous F)
    (hz : ∀ a t (z : Fin n → ℤ), ∃ w : Z3,
      F (Fin.cons (α := fun _ => ℝ) t (fun i => (z i : ℝ) - t * (b a i : ℝ))) =
      ofZ3 w - t • ofZ3 (y a))
    (s : Fin (n+1) → ℝ) (hs : s 0 ∈ Ioo (0 : ℝ) 1)
    (hi : (1 - s 0)⁻¹ • F s ∈ interior (Body3 X)) : False := by
  let g (u : Fin (n+1) → ℝ) (x : Z3) := |((ofZ3 x).2.2 - (F u).2.2) / u 0|
  obtain ⟨M,hm⟩ := (X.finite_toSet.image (g s)).exists_le
  have hg : ∀ᶠ u in 𝓝 s, ∀ x ∈ X, g u x < M + 1 := by
    apply (Finset.eventually_all _).mpr
    intro x hx
    have hu : ContinuousAt (fun u => g u x) s := by
      have : s 0 ≠ 0 := hs.1.ne'
      unfold g
      fun_prop
    exact hu.eventually (eventually_lt_nhds
      (lt_of_le_of_lt (hm _ ⟨x,hx,rfl⟩) (lt_add_one M)))
  have hc : ContinuousAt (fun u => (1 - u 0)⁻¹ • F u) s := by
    have : 1 - s 0 ≠ 0 := (sub_pos.mpr hs.2).ne'
    exact (ContinuousAt.inv₀ (f := fun u : Fin (n+1) → ℝ => 1 - u 0)
      (continuous_const.sub (continuous_apply _)).continuousAt this).smul hF.continuousAt
  have hw : ∀ᶠ u in 𝓝 s, u 0 ∈ Ioo (0 : ℝ) 1 ∧
      (1 - u 0)⁻¹ • F u ∈ Body3 X ∧ ∀ x ∈ X, g u x < M + 1 :=
    ((isOpen_Ioo.preimage (continuous_apply _)).eventually_mem hs).and
      ((hc.eventually (mem_interior_iff_mem_nhds.mp hi)).and hg)
  obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp hw
  obtain ⟨a,⟨t,z,hit⟩,ha⟩ :=
    ((real_hits hb op ⟨_,mem⟩).and (large_component hb j (M+1))).exists
  obtain ⟨w,eq⟩ := hz a t z
  let u : Fin (n+1) → ℝ := Fin.cons t (fun i => (z i : ℝ) - t * (b a i : ℝ))
  have e : F u = ofZ3 w - t • ofZ3 (y a) := eq
  have ht : t ∈ Ioo (0:ℝ) 1 := (sub hit).1
  have memP : (1-t)⁻¹ • (ofZ3 w - t • ofZ3 (y a)) ∈ Body3 X := by
    rw [← e]
    exact (sub hit).2.1
  have ht' := (sub_pos.mpr ht.2).ne'
  have inX : ofZ3 w ∈ Body3 (insert (y a) X) := by
    have incl : Body3 X ⊆ Body3 (insert (y a) X) :=
      convexHull_mono (image_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
    have c := (convex_convexHull ℝ _)
      (incl memP) (body_pt (Finset.mem_insert_self _ _))
      (sub_pos.mpr ht.2).le ht.1.le (sub_add_cancel 1 t)
    simpa only [smul_inv_smul₀ ht', sub_add_cancel] using c
  rcases (hy a).2 w ((hull_iff _ _).mpr inX) with hx|heq
  · have bound : g u w < M + 1 := (sub hit).2.2 w hx
    have same : g u w = |(b a j : ℝ)| := by
      unfold g
      rw [e,hj]
      simp only [Prod.snd_sub, sub_sub_cancel]
      change |t * ((y a).2.2:ℝ) / t| = _
      rw [mul_div_cancel_left₀ _ ht.1.ne']
    exact not_lt.mpr ha.le (same ▸ bound)
  · subst w
    rw [show ofZ3 (y a) - t • ofZ3 (y a) = (1-t) • ofZ3 (y a) by
          rw [sub_smul,one_smul], inv_smul_smul₀ ht'] at memP
    exact (hy a).1 ((hl _).mp ((hull_iff _ _).mpr memP))

def tube (X : Finset Z3) (q : Z3) : Set R3 :=
  {x | ∃ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ interior (Body3 X),
    x = (1-t) • u + t • ofZ3 q}

theorem tube_open (X : Finset Z3) (q : Z3) : IsOpen (tube X q) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨t,ht,u,hu,rfl⟩
  let f (x : R3) := (1-t)⁻¹ • (x - t • ofZ3 q)
  have hn := (sub_pos.mpr ht.2).ne'
  refine ⟨f ⁻¹' interior (Body3 X),?_,isOpen_interior.preimage (by unfold f; fun_prop),?_⟩
  · intro x hx
    exact ⟨t,ht,f x,hx,by unfold f; rw [smul_inv_smul₀ hn, sub_add_cancel]⟩
  · simpa only [mem_preimage,f,add_sub_cancel_right,inv_smul_smul₀ hn] using hu

theorem tube_convex (X : Finset Z3) (q : Z3) : Convex ℝ (tube X q) := by
  apply convex_iff_openSegment_subset.mpr
  rintro _ ⟨t,ht,u,hu,rfl⟩ _ ⟨s,hs,v,hv,rfl⟩ _ ⟨a,b,ha,hb,hab,rfl⟩
  let c := a*t+b*s
  have h1 : 0 < 1-c := by
    unfold c
    nlinarith [mul_pos ha (sub_pos.mpr ht.2),mul_pos hb (sub_pos.mpr hs.2)]
  have h0 : 0 < c := add_pos (mul_pos ha ht.1) (mul_pos hb hs.1)
  let d := a*(1-t)/(1-c)
  let e := b*(1-s)/(1-c)
  have hd : 0 ≤ d := (div_pos (mul_pos ha (sub_pos.mpr ht.2)) h1).le
  have he : 0 ≤ e := (div_pos (mul_pos hb (sub_pos.mpr hs.2)) h1).le
  have hde : d+e=1 := by
    unfold d e
    rw [← add_div, div_eq_iff h1.ne']
    unfold c
    nlinarith
  refine ⟨c,⟨h0,by linarith⟩,_,(convex_convexHull ℝ _).interior hu hv hd he hde,?_⟩
  rw [smul_add (1-c),smul_smul,smul_smul]
  unfold d e
  rw [mul_div_cancel₀ _ h1.ne',mul_div_cancel₀ _ h1.ne']
  unfold c
  module

theorem tube_closure (X : Finset Z3) (hf : FullDim3 X) (q : Z3) :
    Body3 (insert q X) ⊆ closure (tube X q) := by
  obtain ⟨u,hu⟩ := body_interior X hf
  have seg (z : R3) (hz : z ∈ interior (Body3 X)) :
      segment ℝ z (ofZ3 q) ⊆ closure (tube X q) := by
    apply segment_subset_closure_openSegment.trans
    apply closure_mono
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    exact ⟨b,⟨hb,by linarith⟩,z,hz,by rw [show 1-b=a by linarith]⟩
  apply convexHull_min _ (tube_convex X q).closure
  rintro _ ⟨x,hx,rfl⟩
  rcases Finset.mem_insert.mp hx with rfl|h
  · exact seg _ hu (right_mem_segment _ _ _)
  have inc : openSegment ℝ u (ofZ3 x) ⊆ closure (tube X q) := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    exact seg _ ((convex_convexHull ℝ _).combo_interior_self_mem_interior
      hu (body_pt h) ha hb.le hab) (left_mem_segment _ _ _)
  exact closure_minimal inc isClosed_closure
    (segment_subset_closure_openSegment (right_mem_segment _ _ _))

theorem tube_sep (X : Finset Z3) (hf : FullDim3 X) (q : Z3) {L : Set R3}
    (hL : Convex ℝ L) (hne : L.Nonempty) (hd : Disjoint (tube X q) L) :
    ∃ f : R3 →L[ℝ] ℝ, ∃ u : ℝ, f ≠ 0 ∧
      (∀ x ∈ insert q X, f (ofZ3 x) ≤ u) ∧ ∀ b ∈ L, u ≤ f b := by
  obtain ⟨f,u,hlo,hhi⟩ := geometric_hahn_banach_open (tube_convex X q) (tube_open X q) hL hd
  have hcl : closure (tube X q) ⊆ {x | f x ≤ u} :=
    closure_minimal (fun x hx => (hlo x hx).le) (isClosed_le f.continuous continuous_const)
  refine ⟨f,u,?_,fun _ hx => hcl (tube_closure X hf q (body_pt hx)),hhi⟩
  obtain ⟨w,hw⟩ := body_interior X hf
  have h := hlo _ (show (1-(1/2:ℝ)) • w + (1/2:ℝ) • ofZ3 q ∈ tube X q from
    ⟨1/2,by constructor <;> norm_num,w,hw,rfl⟩)
  intro he
  subst f
  obtain ⟨v,hv⟩ := hne
  have gg := hhi _ hv
  simp at h gg
  linarith

theorem cannot_escape_three [Infinite α] (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (y : α → Z3) (hy : ∀ a, IsObserver3 X (y a))
    (hb : LongDirection (fun a => ![(y a).1,(y a).2.1,(y a).2.2])) : False := by
  obtain ⟨u,hu⟩ := body_interior X hf
  let t : ℝ := 1/2
  let w := (1-t) • u
  apply no_tube hl y hy 2 hb (fun _ => rfl)
    (fun v => (v 1,v 2,v 3)) (by fun_prop) ?_ ![t,w.1,w.2.1,w.2.2]
      (show t ∈ Ioo (0:ℝ) 1 by unfold t; constructor <;> norm_num)
  · change (1-t)⁻¹ • ((1-t) • u) ∈ _
    rwa [inv_smul_smul₀ (show 1-t ≠ 0 by unfold t; norm_num)]
  · intro a t z
    exact ⟨(z 0,z 1,z 2),rfl⟩

theorem avoid_one [Infinite α] (X : Finset Z3) (hl : LatticeConvex3 X)
    (y : α → Z3) (hy : ∀ a, IsObserver3 X (y a)) (q : Z3)
    (hq : ∀ a, (y a).1 = q.1)
    (hb : LongDirection (fun a => ![(y a).2.1,(y a).2.2])) (l : ℤ) :
    Disjoint (tube X q) {x : R3 | x.1 = l} := by
  rw [Set.disjoint_left]
  rintro x ⟨t,ht,u,hu,rfl⟩ h
  let w := (1-t) • u
  have h1 : w.1 = (l : ℝ) - t * q.1 := eq_sub_of_add_eq (show w.1 + t * q.1 = l from h)
  apply no_tube hl y hy 1 hb (fun _ => rfl)
    (fun v => ((l:ℝ) - v 0 * q.1,v 1,v 2)) (by fun_prop) ?_ ![t,w.2.1,w.2.2] ht
  · change (1-t)⁻¹ • ((l : ℝ) - t * q.1,w.2.1,w.2.2) ∈ _
    rw [← h1]
    exact (show (1-t)⁻¹ • ((1-t) • u) ∈ _ by rwa [inv_smul_smul₀ (sub_pos.mpr ht.2).ne'])
  · intro a t z
    rw [← hq a]
    exact ⟨(l,z 0,z 1),rfl⟩

theorem avoid_two [Infinite α] (X : Finset Z3) (hl : LatticeConvex3 X)
    (y : α → Z3) (hy : ∀ a, IsObserver3 X (y a)) (q : Z3)
    (hq : ∀ a, (y a).1 = q.1) (hr : ∀ a, (y a).2.1 = q.2.1)
    (hb : LongDirection (fun a => ![(y a).2.2])) (l m : ℤ) :
    Disjoint (tube X q) {x : R3 | x.1 = l ∧ x.2.1 = m} := by
  rw [Set.disjoint_left]
  rintro x ⟨t,ht,u,hu,rfl⟩ h
  let w := (1-t) • u
  have h1 : w.1 = (l : ℝ) - t * q.1 := eq_sub_of_add_eq (show w.1 + t * q.1 = l from h.1)
  have h2 : w.2.1 = (m : ℝ) - t * q.2.1 := eq_sub_of_add_eq (show w.2.1 + t * q.2.1 = m from h.2)
  apply no_tube hl y hy 0 hb (fun _ => rfl)
    (fun v => ((l:ℝ) - v 0 * q.1,(m:ℝ) - v 0 * q.2.1,v 1))
    (by fun_prop) ?_ ![t,w.2.2] ht
  · change (1-t)⁻¹ • ((l : ℝ) - t * q.1,(m:ℝ) - t * q.2.1,w.2.2) ∈ _
    rw [← h1,← h2]
    exact (show (1-t)⁻¹ • ((1-t) • u) ∈ _ by rwa [inv_smul_smul₀ (sub_pos.mpr ht.2).ne'])
  · intro a t z
    rw [← hq a, ← hr a]
    exact ⟨(l,m,z 0),rfl⟩

theorem linear_terms (f : R3 →L[ℝ] ℝ) (x y z : ℝ) :
    f (x,y,z) = x * f (1,0,0) + y * f (0,1,0) + z * f (0,0,1) := by
  have h : (x,y,z) = x • ((1,0,0):R3) + y • ((0,1,0):R3) + z • ((0,0,1):R3) := by
    ext <;> simp
  rw [h,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

theorem zero_slope {a b c : ℝ} (h : ∀ t : ℝ, c ≤ b + t*a) : a = 0 := by
  by_contra hn
  have ht := h ((c-b-1)/a)
  rw [div_mul_cancel₀ _ hn] at ht
  linarith

/-- Every lattice point has a supporting half-plane (separation is allowed). -/
def Planar (D : Finset Z3) : Prop :=
  ∀ l m : ℤ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ z ∈ D, ((z.1:ℝ)-l)*a + ((z.2.1:ℝ)-m)*b ≤ 0

def Below (D : Finset Z3) : Prop :=
  ∀ l : ℤ, ∃ a : ℝ, a ≠ 0 ∧ ∀ z ∈ D, ((z.1:ℝ)-l)*a ≤ 0

theorem first_sides [Infinite α] (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (y : α → Z3) (hy : ∀ a, IsObserver3 X (y a)) (q : Z3)
    (hq : ∀ a, (y a).1 = q.1)
    (hb : LongDirection (fun a => ![(y a).2.1,(y a).2.2])) : Below (insert q X) := by
  intro l
  have hc : Convex ℝ {x : R3 | x.1 = l} := by
    rintro ⟨u,v,w⟩ (hu : u = _) ⟨r,s,t⟩ (hr : r = _) a b _ _ he
    change a*u+b*r = _
    rw [hu,hr,← add_mul,he,one_mul]
  obtain ⟨f,c,hn,lo,hi⟩ := tube_sep X hf q hc ⟨(l,0,0),rfl⟩ (avoid_one X hl y hy q hq hb l)
  have hy0 : f (0,1,0) = 0 := by
    apply zero_slope (c := c) (b := (l:ℝ) * f (1,0,0))
    intro t
    simpa [linear_terms f (l:ℝ) t 0] using hi (l,t,0) rfl
  have hz0 : f (0,0,1) = 0 := by
    apply zero_slope (c := c) (b := (l:ℝ) * f (1,0,0))
    intro t
    simpa [linear_terms f (l:ℝ) 0 t] using hi (l,0,t) rfl
  refine ⟨f (1,0,0),?_,?_⟩
  · intro hx
    apply hn
    apply ContinuousLinearMap.ext
    rintro ⟨u,v,w⟩
    rw [linear_terms,hx,hy0,hz0]
    simp
  · rintro ⟨u,v,w⟩ h
    have le := (lo _ h).trans (hi (l,0,0) rfl)
    simp only [ofZ3,linear_terms f (u:ℝ) (v:ℝ) (w:ℝ),linear_terms f (l:ℝ) 0 0,hy0,hz0] at le
    dsimp
    linarith

theorem planar_sides [Infinite α] (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X)
    (y : α → Z3) (hy : ∀ a, IsObserver3 X (y a)) (q : Z3)
    (hq : ∀ a, (y a).1 = q.1) (hr : ∀ a, (y a).2.1 = q.2.1)
    (hb : LongDirection (fun a => ![(y a).2.2])) : Planar (insert q X) := by
  intro l m
  have hc : Convex ℝ {x : R3 | x.1 = l ∧ x.2.1 = m} := by
    rintro ⟨u,v,w⟩ ⟨(hu : u = _),(hv : v = _)⟩ ⟨r,s,t⟩ ⟨(hr : r = _),(hs : s = _)⟩ a b _ _ he
    change a*u+b*r = _ ∧ a*v+b*s = _
    rw [hu,hr,hv,hs,← add_mul,← add_mul,he,one_mul,one_mul]
    exact ⟨rfl,rfl⟩
  obtain ⟨f,c,hn,lo,hi⟩ := tube_sep X hf q hc ⟨(l,m,0),rfl,rfl⟩
    (avoid_two X hl y hy q hq hr hb l m)
  have hz0 : f (0,0,1) = 0 := by
    apply zero_slope (c := c) (b := (l:ℝ)*f (1,0,0)+(m:ℝ)*f (0,1,0))
    intro t
    rw [← linear_terms]
    exact hi _ ⟨rfl,rfl⟩
  refine ⟨f (1,0,0),f (0,1,0),?_,?_⟩
  · by_contra! h
    apply hn
    apply ContinuousLinearMap.ext
    rintro ⟨u,v,w⟩
    rw [linear_terms,h.1,h.2,hz0]
    simp
  · rintro ⟨u,v,w⟩ h
    have le := (lo _ h).trans (hi (l,m,0) ⟨rfl,rfl⟩)
    simp only [ofZ3,linear_terms f (u:ℝ) (v:ℝ) (w:ℝ),linear_terms f (l:ℝ) (m:ℝ) 0,hz0] at le
    dsimp
    linarith

end AuditC10
end

#print axioms AuditC10.continuous_circuit
#print axioms AuditC10.circuit_character
#print axioms AuditC10.circuit_integral_zero
#print axioms AuditC10.circle_integral_zero
#print axioms AuditC10.polynomial_average
#print axioms AuditC10.int_bound
#print axioms AuditC10.circuit_hits
#print axioms AuditC10.circle_difference
#print axioms AuditC10.real_hits
#print axioms AuditC10.body_pt
#print axioms AuditC10.cramer3
#print axioms AuditC10.body_interior
#print axioms AuditC10.large_component
#print axioms AuditC10.no_tube
#print axioms AuditC10.tube_open
#print axioms AuditC10.tube_convex
#print axioms AuditC10.tube_closure
#print axioms AuditC10.tube_sep
#print axioms AuditC10.cannot_escape_three
#print axioms AuditC10.avoid_one
#print axioms AuditC10.avoid_two
#print axioms AuditC10.linear_terms
#print axioms AuditC10.zero_slope
#print axioms AuditC10.first_sides
#print axioms AuditC10.planar_sides


/- All but finitely many observers admit a width-one direction.
   The planar argument uses no a priori bound on the volume. -/
noncomputable section
namespace AuditC10
open AHSC10 Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {α : Type}

def chainU (U V : UnimodMap3) : UnimodMap3 where
  t := U.apply V.t
  c1 := (U.apply V.c1 - U.t)
  c2 := (U.apply V.c2 - U.t)
  c3 := (U.apply V.c3 - U.t)
  hdet := by
    have h (x y z : Z3) :
        det3Z (U.apply x - U.t) (U.apply y - U.t) (U.apply z - U.t) =
        det3Z U.c1 U.c2 U.c3 * det3Z x y z := by
      simp only [det3Z, AffMap3.apply, Prod.fst_sub,Prod.snd_sub]
      ring
    rw [h]
    rcases U.hdet with hu|hu <;> rcases V.hdet with hv|hv <;> simp [hu,hv]

theorem chain_eval (U V : UnimodMap3) (x : Z3) :
    (chainU U V).apply x = U.apply (V.apply x) := by
  ext <;> simp [chainU,AffMap3.apply] <;> ring

def frame0 : UnimodMap3 := ⟨⟨(0,0,0),(1,0,0),(0,1,0),(0,0,1)⟩,by decide⟩

@[simp] theorem frame0_eval (x : Z3) : frame0.apply x = x := by simp [frame0,AffMap3.apply]

def Bit (x : ℤ) : Prop := x = 0 ∨ x = 1

def Narrow (D : Finset Z3) : Prop :=
  ∃ U : UnimodMap3, ∀ x ∈ D, Bit (U.apply x).2.2

theorem narrow_back {D : Finset Z3} (U : UnimodMap3)
    (h : Narrow (D.image U.apply)) : Narrow D := by
  obtain ⟨V,hv⟩ := h
  refine ⟨chainU V U,fun x hx => ?_⟩
  rw [chain_eval]
  exact hv _ (Finset.mem_image_of_mem _ hx)

theorem bezout_step (a b : ℤ) :
    ∃ g s t u v : ℤ, 0 ≤ g ∧ g * u = a ∧ g * v = b ∧ s*u + t*v = 1 ∧
      (a ≠ 0 ∨ b ≠ 0 → 0 < g) := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨0,1,0,1,0,by simp [h]⟩
  let g : ℤ := Int.gcd a b
  have hg : 0 < g := by
    have hh := mt (@Int.gcd_eq_zero_iff a b).mp h
    unfold g
    omega
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left a b
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right a b
  refine ⟨g,Int.gcdA a b,Int.gcdB a b,u,v,hg.le,hu.symm,hv.symm,?_,fun _ => hg⟩
  have he : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab _ _
  change a = g*u at hu
  change b = g*v at hv
  apply mul_left_cancel₀ hg.ne'
  linear_combination -he - Int.gcdA a b * hu - Int.gcdB a b * hv

/-- An arbitrary nontrivial integral level set can be made a coordinate level. -/
theorem level_one (a b c : ℤ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ (U : UnimodMap3) (m : ℤ), 0 < m ∧
      ∀ z : Z3, m * (U.apply z).1 = a*z.1 + b*z.2.1 + c*z.2.2 := by
  obtain ⟨g,s,t,u,v,hg,hu,hv,he,hd⟩ := bezout_step a b
  obtain ⟨m,i,j,w,r,_,hw,hr,hf,hp⟩ := bezout_step g c
  let U : UnimodMap3 := ⟨⟨(0,0,0),(u,-t,0),(v,s,0),(0,0,1)⟩,Or.inl (by
    dsimp [det3Z]; linear_combination he)⟩
  let V : UnimodMap3 := ⟨⟨(0,0,0),(w,0,-j),(0,1,0),(r,0,i)⟩,Or.inl (by
    dsimp [det3Z]; linear_combination hf)⟩
  refine ⟨chainU V U,m,hp ?_,fun z => ?_⟩
  · by_cases hc : c = 0
    · exact Or.inl (hd (by tauto)).ne'
    exact Or.inr hc
  rw [chain_eval, ← hu, ← hv, ← hr, ← hw]
  dsimp [V,U,AffMap3.apply]
  ring

theorem level_two (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ (U : UnimodMap3) (m : ℤ), 0 < m ∧
      (∀ z : Z3, (U.apply z).1 = z.1) ∧
      ∀ z : Z3, m * (U.apply z).2.1 = a*z.2.1 + b*z.2.2 := by
  obtain ⟨g,s,t,u,v,_,hu,hv,he,hd⟩ := bezout_step a b
  let U : UnimodMap3 := ⟨⟨(0,0,0),(1,0,0),(0,u,-t),(0,v,s)⟩,Or.inl (by
    dsimp [det3Z]; linear_combination he)⟩
  refine ⟨U,g,hd hn,by simp [U,AffMap3.apply],fun z => ?_⟩
  rw [← hu, ← hv]
  dsimp [U,AffMap3.apply]
  ring

theorem below_strip (D : Finset Z3) (hn : D.Nonempty) (h : Below D) : Narrow D := by
  obtain ⟨x,hx,lo⟩ := D.exists_min_image (fun z => z.1) hn
  let U : UnimodMap3 := ⟨⟨(0,0,-x.1),(0,0,1),(1,0,0),(0,1,0)⟩,by norm_num [det3Z]⟩
  obtain ⟨a,ha,H⟩ := h (x.1+1)
  have hp : 0 < a := by
    have e := H _ hx
    push_cast at e
    exact lt_of_le_of_ne (by linarith) (Ne.symm ha)
  refine ⟨U, fun z hz => ?_⟩
  have hh : z.1 ≤ x.1+1 := by
    by_contra! he
    have hv : ((x.1+1:ℤ):ℝ) < (z.1:ℝ) := by exact_mod_cast he
    exact (H _ hz).not_gt (mul_pos (sub_pos.mpr hv) hp)
  have hw : x.1 ≤ z.1 := lo _ hz
  simp [Bit,U,AffMap3.apply]
  omega

theorem const_fibre {n : ℕ} {b : α → Fin n → ℤ} (h : ¬ LongDirection b) :
    ∃ (m : Fin n → ℤ) (c : ℤ), m ≠ 0 ∧ {a | ∑ i, m i * b a i = c}.Infinite := by
  unfold LongDirection at h
  simp only [eventually_cofinite,ne_eq,not_not] at h
  push Not at h
  obtain ⟨m,hm,c,hc⟩ := h
  exact ⟨m,c,hm,hc⟩

def vObservers (X : Finset Z3) (q : Z3) : Set Z3 :=
  {z | IsObserver3 X z ∧ z.1 = q.1 ∧ z.2.1 = q.2.1}

structure Tower (X : Finset Z3) (q : Z3) : Prop where
  hf : FullDim3 X
  hl : LatticeConvex3 X
  inf : (vObservers X q).Infinite
  wide : ¬ Narrow (insert q X)

theorem Tower.move {X : Finset Z3} {q : Z3} (H : Tower X q) (U : UnimodMap3)
    (h1 : U.c3.1 = 0) (h2 : U.c3.2.1 = 0) :
    Tower (X.image U.apply) (U.apply q) where
  hf := dimension_map X H.hf U
  hl := convex_map X H.hl U
  inf := by
    apply (H.inf.image (f := U.apply) (fun _ _ _ _ e => U.apply_inj e)).mono
    rintro _ ⟨x,⟨ho,hx,hy⟩,rfl⟩
    exact ⟨observer_transport _ _ _ ho,by simp [AffMap3.apply,h1,hx,hy],
      by simp [AffMap3.apply,h2,hx,hy]⟩
  wide h := H.wide (narrow_back U (by rwa [Finset.image_insert]))

theorem Tower.planar {X : Finset Z3} {q : Z3} (H : Tower X q) : Planar (insert q X) := by
  let : Infinite (vObservers X q) := infinite_coe_iff.mpr H.inf
  apply planar_sides X H.hf H.hl (fun a : vObservers X q => a.val) (fun a => a.property.1)
    q (fun a => a.property.2.1) (fun a => a.property.2.2)
  by_contra e
  obtain ⟨m,c,hm,hc⟩ := const_fibre e
  have hn : m 0 ≠ 0 := fun hh => hm (by funext i; fin_cases i; exact hh)
  obtain ⟨x,hx⟩ := hc.nonempty
  apply hc
  apply (finite_singleton x).subset
  intro y hy
  change y = x
  simp at hx hy
  apply Subtype.ext
  exact Prod.ext (y.property.2.1.trans x.property.2.1.symm)
    (Prod.ext (y.property.2.2.trans x.property.2.2.symm)
      (mul_left_cancel₀ hn (hy.trans hx.symm)))

structure EscapingSet (X : Finset Z3) (S : Set Z3) : Prop where
  hf : FullDim3 X
  hl : LatticeConvex3 X
  inf : S.Infinite
  obs : ∀ y ∈ S, IsObserver3 X y
  wide : ∀ y ∈ S, ¬ Narrow (insert y X)

theorem EscapingSet.move {X : Finset Z3} {S : Set Z3} (H : EscapingSet X S)
    (U : UnimodMap3) (T : Set S) (hT : T.Infinite) :
    EscapingSet (X.image U.apply) ((fun x : S => U.apply x.val) '' T) where
  hf := dimension_map X H.hf U
  hl := convex_map X H.hl U
  inf := hT.image (fun _ _ _ _ e => Subtype.ext (U.apply_inj e))
  obs := by
    rintro _ ⟨x,_,rfl⟩
    exact observer_transport _ _ _ (H.obs _ x.property)
  wide := by
    rintro _ ⟨x,_,rfl⟩ h
    exact H.wide _ x.property (narrow_back U (by rwa [Finset.image_insert]))

theorem EscapingSet.to_plane {X : Finset Z3} {S : Set Z3} (H : EscapingSet X S) :
    ∃ Y : Finset Z3, ∃ T : Set Z3, EscapingSet Y T ∧ ∃ l : ℤ, ∀ z ∈ T, z.1 = l := by
  let : Infinite S := infinite_coe_iff.mpr H.inf
  obtain ⟨m,c,hm,hc⟩ := const_fibre
    (cannot_escape_three X H.hf H.hl (fun a : S => a.val) (fun a => H.obs _ a.property))
  have hn : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
    by_contra! h
    exact hm (by funext i; fin_cases i; exact h.1; exact h.2.1; exact h.2.2)
  obtain ⟨U,d,hd,hu⟩ := level_one _ _ _ hn
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨_,_,H.move U _ hc,(U.apply x.val).1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply mul_left_cancel₀ hd.ne'
  rw [hu,hu]
  simp [Fin.sum_univ_succ,← add_assoc] at hx hz
  exact hz.trans hx.symm

theorem EscapingSet.to_tower {X : Finset Z3} {S : Set Z3} (H : EscapingSet X S)
    (l : ℤ) (h : ∀ z ∈ S, z.1 = l) :
    ∃ Y : Finset Z3, ∃ q : Z3, Tower Y q := by
  let : Infinite S := infinite_coe_iff.mpr H.inf
  obtain ⟨q,hq⟩ := H.inf.nonempty
  have he : ¬ LongDirection (fun a : S => ![a.val.2.1,a.val.2.2]) := by
    intro he
    exact H.wide _ hq (below_strip _ (Finset.insert_nonempty _ _)
      (first_sides X H.hf H.hl (fun a : S => a.val) (fun a => H.obs _ a.property) q
        (fun a => (h _ a.property).trans (h _ hq).symm) he))
  obtain ⟨m,c,hm,hc⟩ := const_fibre he
  have hn : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra! hn
    exact hm (by funext i; fin_cases i; exact hn.1; exact hn.2)
  obtain ⟨U,d,hd,hu,heq⟩ := level_two _ _ hn
  obtain ⟨x,hx⟩ := hc.nonempty
  have hT := H.move U _ hc
  refine ⟨_,U.apply x.val,hT.hf,hT.hl,hT.inf.mono ?_,hT.wide _ ⟨x,hx,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨observer_transport _ _ _ (H.obs _ z.property),?_,?_⟩
  · rw [hu,hu,h _ z.property,h _ x.property]
  apply mul_left_cancel₀ hd.ne'
  rw [heq,heq]
  simp [Fin.sum_univ_succ] at hx hz
  exact hz.trans hx.symm
/- Local copy of the private three-weight lemma in Escape. -/
theorem mixed_triangle (X : Finset Z3) (p q y z : Z3) (hp : p ∈ X) (hq : q ∈ X)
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


theorem Tower.not_midpoint {X : Finset Z3} {q : Z3} (H : Tower X q)
    (u v : Z3) (hu : u ∈ X) (hv : v ∈ X)
    (hx : 2*q.1 = u.1+v.1) (hy : 2*q.2.1 = u.2.1+v.2.1) : False := by
  obtain ⟨M,hM⟩ := ((insert q X).finite_toSet.image (fun z => |z.2.2|)).bddAbove
  have lim (z : Z3) (hz : z ∈ X) : -M ≤ z.2.2 ∧ z.2.2 ≤ M :=
    abs_le.mp (hM ⟨z,Finset.mem_insert_of_mem hz,rfl⟩)
  have hu' := lim _ hu
  have hv' := lim _ hv
  apply H.inf
  apply ((finite_Icc (-M-1) (M+1)).image (fun z : ℤ => (q.1,q.2.1,z))).subset
  rintro ⟨x,y,a⟩ ⟨ho,(h1 : x = q.1),(h2 : y = q.2.1)⟩
  subst x y
  have cut (b : ℤ) (hb : b ≠ a)
      (h : InConv3 (insert (q.1,q.2.1,a) X) (ofZ3 (q.1,q.2.1,b))) :
      -M ≤ b ∧ b ≤ M := by
    rcases ho.2 _ h with h1|h1
    · exact lim _ h1
    · exact False.elim (hb (congrArg (fun z : Z3 => z.2.2) h1))
  refine ⟨a,⟨?_,?_⟩,rfl⟩
  · by_contra! ha
    let B := u.2.2 + v.2.2 - 2*a
    have hb : 2 ≤ B := by dsimp [B]; omega
    have m := mixed_triangle X u v (q.1,q.2.1,a) (q.1,q.2.1,a+1) hu hv B 1 (B-2)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp; linear_combination hx) (by dsimp; linear_combination hy)
      (by dsimp [B]; ring)
    have := cut (a+1) (by omega) m
    omega
  · by_contra! ha
    let B := 2*a-u.2.2-v.2.2
    have hb : 2 ≤ B := by dsimp [B]; omega
    have m := mixed_triangle X u v (q.1,q.2.1,a) (q.1,q.2.1,a-1) hu hv B 1 (B-2)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp; linear_combination hx) (by dsimp; linear_combination hy)
      (by dsimp [B]; ring)
    have := cut (a-1) (by omega) m
    omega

/-- A support at an integer point of the triangle's first row rules out
    a point strictly between its two sides. -/
theorem planar_row {D : Finset Z3} (H : Planar D) (m a h x y z : ℤ)
    (h0 : (0,0,x) ∈ D) (h1 : (m,0,y) ∈ D) (h2 : (a,h,z) ∈ D)
    (hh : 2 ≤ h) (hm : 1 ≤ m) :
    m = 1 ∧ (a%h = 0 ∨ a%h = 1) ∨ m = 2 ∧ h = 2 ∧ a%h = 0 := by
  apply first_row_test a h m hh hm
  intro u hu hv
  obtain ⟨c,d,hn,le⟩ := H u 1
  have e0 := le _ h0
  have e1 := le _ h1
  have e2 := le _ h2
  norm_num at e0 e1 e2
  have Hh : (2:ℝ) ≤ h := by exact_mod_cast hh
  have Hu : (a:ℝ) < h*(u:ℝ) := by exact_mod_cast hu
  have Hv : (h:ℝ)*u < a + m*((h:ℝ)-1) := by exact_mod_cast hv
  have e : ((h:ℝ)-1)*(u*c+d) ≤ ((h:ℝ)*u-a)*c := by linarith
  have nz : 0 ≤ u*c+d := by linarith
  have pos : 0 < c := by
    have n : 0 ≤ ((h:ℝ)*u-a)*c :=
      (mul_nonneg (by linarith : (0:ℝ) ≤ h-1) nz).trans e
    have nn := nonneg_of_mul_nonneg_right n (sub_pos.mpr Hu)
    by_contra! hle
    have hc := le_antisymm hle nn
    rw [hc] at e0 e2
    simp at e0 e2
    have hd : d = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right e2 (by linarith)) (by linarith)
    tauto
  have e' := mul_le_mul_of_nonneg_left (show (m:ℝ)*c ≤ u*c+d by linarith)
    (show (0:ℝ) ≤ h-1 by linarith)
  linarith [mul_lt_mul_of_pos_right Hv pos]

theorem force_triangle {D : Finset Z3} (H : Planar D) (x y z : ℤ)
    (h0 : (0,0,x) ∈ D) (h1 : (2,0,y) ∈ D) (h2 : (0,2,z) ∈ D) :
    ∀ w ∈ D, 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ w.1+w.2.1 ≤ 2 := by
  rintro ⟨u,v,r⟩ hw
  dsimp
  have key (i j : ℤ) := H i j
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,b,hn,h⟩ := key 0 1
    have hA := h _ h0
    have hB := h _ h2
    have hC := h _ h1
    have hu := h _ hw
    norm_num at hA hB hC hu
    have hb : b = 0 := by linarith
    rw [hb] at hu
    have ha : a < 0 := lt_of_le_of_ne (by linarith) (by tauto)
    by_contra! e
    have e' : (u:ℝ) < 0 := by exact_mod_cast e
    linarith [mul_pos_of_neg_of_neg e' ha]
  · obtain ⟨a,b,hn,h⟩ := key 1 0
    have hA := h _ h0
    have hB := h _ h2
    have hC := h _ h1
    have hv := h _ hw
    norm_num at hA hB hC hv
    have ha : a = 0 := by linarith
    rw [ha] at hv
    have hb : b < 0 := lt_of_le_of_ne (by linarith) (by tauto)
    by_contra! e
    have e' : (v:ℝ) < 0 := by exact_mod_cast e
    linarith [mul_pos_of_neg_of_neg e' hb]
  · obtain ⟨a,b,hn,h⟩ := key 1 1
    have hA := h _ h0
    have hB := h _ h2
    have hC := h _ h1
    have hv := h _ hw
    norm_num at hA hB hC hv
    have ha : b = a := by linarith
    subst b
    have hb : 0 < a := lt_of_le_of_ne (by linarith) (by tauto)
    by_contra! e
    have e' : (2:ℝ) < u+(v:ℝ) := by exact_mod_cast e
    linarith [mul_lt_mul_of_pos_right e' hb]

theorem Tower.origin_bad {X : Finset Z3} {q : Z3} (H : Tower X q)
    (hx : q.1 = 0) (hy : q.2.1 = 0)
    (y z : ℤ) (h1 : (2,0,y) ∈ insert q X) (h2 : (0,2,z) ∈ insert q X) : False := by
  have h0 : (0,0,q.2.2) ∈ insert q X := by
    exact Finset.mem_insert.mpr (Or.inl (Prod.ext hx.symm (Prod.ext hy.symm rfl)))
  have tri := force_triangle H.planar _ _ _ h0 h1 h2
  have a : (2,0,y) ∈ X :=
    (Finset.mem_insert.mp h1).resolve_left (by intro he; have := congrArg Prod.fst he; dsimp at this; omega)
  have b : (0,2,z) ∈ X :=
    (Finset.mem_insert.mp h2).resolve_left (by intro he; have := congrArg (fun x : Z3 => x.2.1) he; dsimp at this; omega)
  apply H.inf
  apply (double_triangle_finite X H.hf (fun w hw => tri w (Finset.mem_insert_of_mem hw))
    ⟨_,a⟩ ⟨_,b⟩).subset
  exact fun _ h => ⟨h.1,h.2.1.trans hx,h.2.2.trans hy⟩

theorem Tower.no_triangle {X : Finset Z3} {q : Z3} (H : Tower X q)
    (x y z : ℤ) (h0 : (0,0,x) ∈ insert q X)
    (h1 : (2,0,y) ∈ insert q X) (h2 : (0,2,z) ∈ insert q X) : False := by
  have tri := force_triangle H.planar _ _ _ h0 h1 h2 _ (Finset.mem_insert_self q X)
  by_cases a : q.1 = 0 ∧ q.2.1 = 0
  · exact H.origin_bad a.1 a.2 y z h1 h2
  by_cases b : q.1 = 2 ∧ q.2.1 = 0
  · let U : UnimodMap3 := ⟨⟨(2,0,0),(-1,0,0),(-1,1,0),(0,0,1)⟩, by decide⟩
    apply (H.move U rfl rfl).origin_bad (by norm_num [U,AffMap3.apply,b])
      (by norm_num [U,AffMap3.apply,b]) x z
    · rw [← Finset.image_insert]
      simpa [U,AffMap3.apply] using Finset.mem_image_of_mem U.apply h0
    · rw [← Finset.image_insert]
      simpa [U,AffMap3.apply] using Finset.mem_image_of_mem U.apply h2
  by_cases c : q.1 = 0 ∧ q.2.1 = 2
  · let U : UnimodMap3 := ⟨⟨(0,2,0),(1,-1,0),(0,-1,0),(0,0,1)⟩, by decide⟩
    apply (H.move U rfl rfl).origin_bad (by norm_num [U,AffMap3.apply,c])
      (by norm_num [U,AffMap3.apply,c]) y x
    · rw [← Finset.image_insert]
      simpa [U,AffMap3.apply] using Finset.mem_image_of_mem U.apply h1
    · rw [← Finset.image_insert]
      simpa [U,AffMap3.apply] using Finset.mem_image_of_mem U.apply h0
  have ha := (Finset.mem_insert.mp h0).resolve_left (fun e => a (by rw [← e]; exact ⟨rfl,rfl⟩))
  have hb := (Finset.mem_insert.mp h1).resolve_left (fun e => b (by rw [← e]; exact ⟨rfl,rfl⟩))
  have hc := (Finset.mem_insert.mp h2).resolve_left (fun e => c (by rw [← e]; exact ⟨rfl,rfl⟩))
  by_cases d : q.1 = 0
  · exact H.not_midpoint _ _ ha hc (by dsimp; omega) (by dsimp; omega)
  by_cases e : q.2.1 = 0
  · exact H.not_midpoint _ _ ha hb (by dsimp; omega) (by dsimp; omega)
  exact H.not_midpoint _ _ hb hc (by dsimp; omega) (by dsimp; omega)

theorem Tower.no_high {X : Finset Z3} {q : Z3} (H : Tower X q) (m a h x y z : ℤ)
    (h0 : (0,0,x) ∈ insert q X) (h1 : (m,0,y) ∈ insert q X) (h2 : (a,h,z) ∈ insert q X)
    (hh : 2 ≤ h) (hm : 2 ≤ m) : False := by
  obtain ⟨rfl,rfl,he⟩ := (planar_row H.planar _ _ _ _ _ _ h0 h1 h2 hh (by omega)).resolve_left
    (by intro e; omega)
  let U : UnimodMap3 := ⟨⟨(0,0,0),(1,0,0),(-(a/2),1,0),(0,0,1)⟩, by norm_num [det3Z]⟩
  apply (H.move U rfl rfl).no_triangle x y z <;> rw [← Finset.image_insert]
  · simpa [U,AffMap3.apply] using Finset.mem_image_of_mem U.apply h0
  · simpa [U,AffMap3.apply] using Finset.mem_image_of_mem U.apply h1
  · have eq : U.apply (a,2,z) = (0,2,z) := by simp [U,AffMap3.apply]; omega
    rw [← eq]
    exact Finset.mem_image_of_mem _ h2

def reflectRow : UnimodMap3 := ⟨⟨(0,0,0),(1,0,0),(0,-1,0),(0,0,1)⟩,by decide⟩

@[simp] theorem reflectRow_eval (a b c : ℤ) : reflectRow.apply (a,b,c) = (a,-b,c) := by
  simp [reflectRow,AffMap3.apply]

theorem Tower.opposite {X : Finset Z3} {q : Z3} (H : Tower X q)
    (bounds : ∀ z ∈ insert q X, -1 ≤ z.2.1 ∧ z.2.1 ≤ 1) :
    (∃ a z : ℤ, (a,1,z) ∈ insert q X) ∧ (∃ b w : ℤ, (b,-1,w) ∈ insert q X) := by
  constructor
  · by_contra! hn
    apply H.wide
    refine ⟨⟨⟨(0,0,0),(1,0,0),(0,0,-1),(0,1,0)⟩,by decide⟩,?_⟩
    rintro ⟨a,b,c⟩ h
    have h1 : b ≠ 1 := fun e => hn a c (e ▸ h)
    have h2 := bounds _ h
    dsimp at h2
    simp [Bit,AffMap3.apply]
    omega
  · by_contra! hn
    apply H.wide
    refine ⟨⟨⟨(0,0,0),(1,0,0),(0,0,1),(0,1,0)⟩,by decide⟩,?_⟩
    rintro ⟨a,b,c⟩ h
    have h1 : b ≠ -1 := fun e => hn a c (e ▸ h)
    have h2 := bounds _ h
    dsimp at h2
    simp [Bit,AffMap3.apply]
    omega

theorem Tower.no_long {X : Finset Z3} {q : Z3} (H : Tower X q)
    (m x y : ℤ) (h0 : (0,0,x) ∈ insert q X) (h1 : (m,0,y) ∈ insert q X)
    (hm : 2 ≤ m) : False := by
  have bound : ∀ z ∈ insert q X, -1 ≤ z.2.1 ∧ z.2.1 ≤ 1 := by
    rintro ⟨a,h,z⟩ hz
    constructor
    · by_contra! e
      change h < -1 at e
      apply (H.move reflectRow rfl rfl).no_high m a (-h) x y z _ _ _ (by omega) hm <;>
        rw [← Finset.image_insert]
      · simpa only [reflectRow_eval,neg_zero] using Finset.mem_image_of_mem reflectRow.apply h0
      · simpa only [reflectRow_eval,neg_zero] using Finset.mem_image_of_mem reflectRow.apply h1
      · simpa only [reflectRow_eval] using Finset.mem_image_of_mem reflectRow.apply hz
    · by_contra! e
      exact H.no_high m a h x y z h0 h1 hz (by dsimp at e;omega) hm
  obtain ⟨⟨a,z,ha⟩,⟨b,w,hb⟩⟩ := H.opposite bound
  obtain ⟨c,d,hn,f⟩ := H.planar 1 0
  have hA := f _ h0
  have hB := f _ h1
  have hC := f _ ha
  have hD := f _ hb
  norm_num at hA hB hC hD
  have hM : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hc : c = 0 := le_antisymm (nonpos_of_mul_nonpos_right hB (by linarith)) (by linarith)
  rw [hc] at hC hD
  have hd : d = 0 := by linarith
  tauto

theorem Tower.step_vertical {X : Finset Z3} {q : Z3} (H : Tower X q)
    (r s a b z w k : ℤ) (hu : (r,s,z) ∈ insert q X) (hv : (a,b,w) ∈ insert q X)
    (hh : s + 2 ≤ b) (he : a-r = k*(b-s)) : False := by
  let U : UnimodMap3 := ⟨⟨(-s,k*s-r,0),(0,1,0),(1,-k,0),(0,0,1)⟩,by norm_num [det3Z]⟩
  have ep : U.apply (r,s,z) = (0,0,z) := by ext <;> simp [U,AffMap3.apply]; ring
  have eq : U.apply (a,b,w) = (b-s,0,w) := by
    ext <;> simp [U,AffMap3.apply]
    · ring
    · linear_combination he
  apply (H.move U rfl rfl).no_long (b-s) z w _ _ (by omega)
  · rw [← Finset.image_insert,← ep]; exact Finset.mem_image_of_mem _ hu
  · rw [← Finset.image_insert,← eq]; exact Finset.mem_image_of_mem _ hv

theorem Tower.step_horiz {X : Finset Z3} {q : Z3} (H : Tower X q)
    (r a z w : ℤ) (hu : (r,0,z) ∈ insert q X) (hv : (a,0,w) ∈ insert q X)
    (hh : r+2 ≤ a) : False := by
  let U : UnimodMap3 := ⟨⟨(-r,0,0),(1,0,0),(0,1,0),(0,0,1)⟩,by norm_num [det3Z]⟩
  have ep : U.apply (r,0,z) = (0,0,z) := by simp [U,AffMap3.apply]
  have eq : U.apply (a,0,w) = (a-r,0,w) := by simp [U,AffMap3.apply]; ring
  apply (H.move U rfl rfl).no_long (a-r) z w _ _ (by omega)
  · rw [← Finset.image_insert,← ep]; exact Finset.mem_image_of_mem _ hu
  · rw [← Finset.image_insert,← eq]; exact Finset.mem_image_of_mem _ hv

theorem Tower.low {X : Finset Z3} {q : Z3} (H : Tower X q) (x y : ℤ)
    (h0 : (0,0,x) ∈ insert q X) (h1 : (1,0,y) ∈ insert q X)
    (a h z : ℤ) (h2 : (a,h,z) ∈ insert q X) : h ≤ 1 := by
  by_contra! high
  have he := Int.emod_add_mul_ediv a h
  have alt := planar_row H.planar 1 a h x y z h0 h1 h2 (by omega) le_rfl
  rcases alt with ⟨_,eh|eh⟩|eh
  · exact H.step_vertical 0 0 a h x z (a/h) h0 h2 (by omega) (by rw [sub_zero,sub_zero,mul_comm];omega)
  · exact H.step_vertical 1 0 a h y z (a/h) h1 h2 (by omega) (by rw [sub_zero,mul_comm];omega)
  · omega

theorem Tower.row_sum {X : Finset Z3} {q : Z3} (H : Tower X q) (x y : ℤ)
    (h0 : (0,0,x) ∈ insert q X) (h1 : (1,0,y) ∈ insert q X)
    (a b z w : ℤ) (ha : (a,1,z) ∈ insert q X) (hb : (b,-1,w) ∈ insert q X) :
    a+b = 1 := by
  have lo : 0 ≤ a+b := by
    obtain ⟨c,d,hn,f⟩ := H.planar 0 0
    have hA := f _ h1
    have hB := f _ ha
    have hC := f _ hb
    norm_num at hA hB hC
    have hc : c < 0 := by
      apply lt_of_le_of_ne hA
      intro h
      subst c
      simp at hB hC
      exact hn.elim (fun he => he rfl) (fun he => he (by linarith))
    by_contra! h
    have h' : (a : ℝ)+b < 0 := by exact_mod_cast h
    linarith [mul_pos_of_neg_of_neg h' hc]
  have hi : a+b ≤ 2 := by
    obtain ⟨c,d,hn,f⟩ := H.planar 1 0
    have hA := f _ h0
    have hB := f _ ha
    have hC := f _ hb
    norm_num at hA hB hC
    have hc : 0 < c := by
      have : c ≠ 0 := by
        intro h
        subst c
        simp at hB hC
        exact hn.elim (fun he => he rfl) (fun he => he (by linarith))
      exact lt_of_le_of_ne (by linarith) this.symm
    by_contra! h
    have h' : (2:ℝ) < (a : ℝ)+b := by exact_mod_cast h
    linarith [mul_lt_mul_of_pos_right h' hc]
  by_contra h
  exact H.step_vertical b (-1) a 1 w z ((a-b)/2) hb ha (by omega) (by omega)

theorem Tower.unit_impossible {X : Finset Z3} {q : Z3} (H : Tower X q) (x y : ℤ)
    (h0 : (0,0,x) ∈ insert q X) (h1 : (1,0,y) ∈ insert q X) : False := by
  have bound : ∀ z ∈ insert q X, -1 ≤ z.2.1 ∧ z.2.1 ≤ 1 := by
    rintro ⟨a,h,z⟩ hz
    have h' := (H.move reflectRow rfl rfl).low x y
    rw [← Finset.image_insert] at h'
    have hh := h' (by simpa only [reflectRow_eval,neg_zero] using Finset.mem_image_of_mem reflectRow.apply h0)
      (by simpa only [reflectRow_eval,neg_zero] using Finset.mem_image_of_mem reflectRow.apply h1)
      a (-h) z (by simpa only [reflectRow_eval] using Finset.mem_image_of_mem reflectRow.apply hz)
    exact ⟨by dsimp;omega,H.low _ _ h0 h1 _ _ _ hz⟩
  obtain ⟨⟨a,z,ha⟩,⟨b,w,hb⟩⟩ := H.opposite bound
  have e := H.row_sum _ _ h0 h1 _ _ _ _ ha hb
  apply H.wide
  refine ⟨⟨⟨(0,0,0),(0,0,1),(1,0,-a),(0,1,0)⟩,by norm_num [det3Z]⟩,?_⟩
  rintro ⟨r,s,t⟩ h
  have bh := bound _ h
  dsimp at bh
  rcases (show s = 1 ∨ s = -1 ∨ s = 0 by omega) with rfl|rfl|rfl
  · have := H.row_sum _ _ h0 h1 _ _ _ _ h hb
    simp [AffMap3.apply,Bit]
    omega
  · have := H.row_sum _ _ h0 h1 _ _ _ _ ha h
    simp [AffMap3.apply,Bit]
    omega
  · have l := not_le.mp (H.step_horiz r 1 t y h h1)
    have u := not_le.mp (H.step_horiz 0 r x t h0 h)
    simp [AffMap3.apply,Bit]
    omega

theorem align_xy (p q : Z3) (hn : q.1 ≠ p.1 ∨ q.2.1 ≠ p.2.1) :
    ∃ (U : UnimodMap3) (g : ℤ), 0 < g ∧ U.c3.1 = 0 ∧ U.c3.2.1 = 0 ∧
      (∀ z, (U.apply z).2.2 = z.2.2) ∧ U.apply p = (0,0,p.2.2) ∧
      U.apply q = (g,0,q.2.2) := by
  obtain ⟨g,s,t,u,v,_,hu,hv,he,hd⟩ := bezout_step (q.1-p.1) (q.2.1-p.2.1)
  let U : UnimodMap3 :=
    ⟨⟨(-(p.1*s+p.2.1*t),p.1*v-p.2.1*u,0),(s,-v,0),(t,u,0),(0,0,1)⟩,
      Or.inl (by dsimp [det3Z]; linear_combination he)⟩
  refine ⟨U,g,hd (by simpa only [sub_ne_zero] using hn),rfl,rfl,
    by simp [U,AffMap3.apply],?_,?_⟩
  · ext <;> dsimp [U,AffMap3.apply] <;> ring
  · ext <;> dsimp [U,AffMap3.apply]
    · linear_combination g*he - s*hu - t*hv
    · linear_combination v*hu - u*hv
    · ring

theorem Tower.false {X : Finset Z3} {q : Z3} (H : Tower X q) : False := by
  obtain ⟨u,hu,v,hv,hvp⟩ : ∃ u ∈ X, ∃ v ∈ X, v.1 ≠ u.1 ∨ v.2.1 ≠ u.2.1 := by
    by_contra! e
    obtain ⟨a,ha,b,hb,c,hc,d,hd,he⟩ := H.hf
    apply he
    dsimp only [det3Z]
    rw [(e a ha b hb).1,(e a ha c hc).1,(e a ha d hd).1]
    ring
  obtain ⟨U,g,hg,h1,h2,_,eu,ev⟩ := align_xy u v hvp
  have T := H.move U h1 h2
  have p : (0,0,u.2.2) ∈ insert (U.apply q) (X.image U.apply) := by
    rw [← eu]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
  have r : (g,0,v.2.2) ∈ insert (U.apply q) (X.image U.apply) := by
    rw [← ev]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)
  by_cases hh : g = 1
  · subst g
    exact T.unit_impossible _ _ p r
  exact T.no_long _ _ _ p r (by omega)

theorem finitely_many_wide_observers (X : Finset Z3) (hf : FullDim3 X)
    (hl : LatticeConvex3 X) :
    {y : Z3 | IsObserver3 X y ∧ ¬ Narrow (insert y X)}.Finite := by
  by_contra e
  have h : EscapingSet X {y : Z3 | IsObserver3 X y ∧ ¬ Narrow (insert y X)} :=
    ⟨hf,hl,e,fun _ h => h.1,fun _ h => h.2⟩
  obtain ⟨Y,T,G,l,w⟩ := h.to_plane
  obtain ⟨_,_,H⟩ := G.to_tower l w
  exact H.false

end AuditC10
end

#print axioms AuditC10.chain_eval
#print axioms AuditC10.narrow_back
#print axioms AuditC10.bezout_step
#print axioms AuditC10.level_one
#print axioms AuditC10.level_two
#print axioms AuditC10.below_strip
#print axioms AuditC10.const_fibre
#print axioms AuditC10.Tower.move
#print axioms AuditC10.Tower.planar
#print axioms AuditC10.EscapingSet.move
#print axioms AuditC10.EscapingSet.to_plane
#print axioms AuditC10.EscapingSet.to_tower
#print axioms AuditC10.mixed_triangle
#print axioms AuditC10.Tower.not_midpoint
#print axioms AuditC10.planar_row
#print axioms AuditC10.force_triangle
#print axioms AuditC10.Tower.origin_bad
#print axioms AuditC10.Tower.no_triangle
#print axioms AuditC10.Tower.no_high
#print axioms AuditC10.Tower.opposite
#print axioms AuditC10.Tower.no_long
#print axioms AuditC10.Tower.step_vertical
#print axioms AuditC10.Tower.step_horiz
#print axioms AuditC10.Tower.low
#print axioms AuditC10.Tower.row_sum
#print axioms AuditC10.Tower.unit_impossible
#print axioms AuditC10.align_xy
#print axioms AuditC10.Tower.false
#print axioms AuditC10.finitely_many_wide_observers


/- Classification for the putative failures of the finite witness property.
   The argument only calls the earlier conditional classification theorem
   on explicit normalized prism and four-fibre sets constructed below. -/
noncomputable section
namespace AuditC10
open AHSC10 Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {α : Type}

structure Failed (X : Finset Z3) : Prop where
  hf : FullDim3 X
  hl : LatticeConvex3 X
  bad : ¬ FiniteWitness X

theorem Failed.move {X : Finset Z3} (H : Failed X) (U : UnimodMap3) :
    Failed (X.image U.apply) :=
  ⟨dimension_map _ H.hf U,convex_map _ H.hl U,fun h => H.bad ((witness_map _ U).mp h)⟩

theorem Failed.obs {X : Finset Z3} (H : Failed X) : Obstruction X :=
  obstruction X H.hf H.hl H.bad

def reflectZ : UnimodMap3 := ⟨⟨(0,0,1),(1,0,0),(0,1,0),(0,0,-1)⟩,by decide⟩

@[simp] theorem reflectZ_eval (z : Z3) : reflectZ.apply z = (z.1,z.2.1,1-z.2.2) := by
  simp [reflectZ,AffMap3.apply]; ring

def Flat (X : Finset Z3) := ∀ z ∈ X, Bit z.2.2
def Strip (X : Finset Z3) (U : UnimodMap3) := ∀ z ∈ X, Bit (U.apply z).2.2

theorem strip_is_flat {X : Finset Z3} {U : UnimodMap3} (h : Strip X U) :
    Flat (X.image U.apply) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact h x hx

theorem Failed.first {X : Finset Z3} (H : Failed X) {S : Set Z3}
    (hi : S.Infinite) (hs : S ⊆ rest X) :
    ∃ y ∈ S, ∃ U : UnimodMap3, Strip X U ∧ (U.apply y).2.2 = 0 := by
  obtain ⟨y,hy,⟨U,h⟩⟩ : ∃ y ∈ S, Narrow (insert y X) := by
    by_contra! he
    exact hi ((finitely_many_wide_observers X H.hf H.hl).subset
      (fun z hz => ⟨(hs hz).1,he _ hz⟩))
  have hU : Strip X U := fun z hz => h _ (Finset.mem_insert_of_mem hz)
  rcases h _ (Finset.mem_insert_self _ _) with hz|hz
  · exact ⟨y,hy,U,hU,hz⟩
  refine ⟨y,hy,chainU reflectZ U,?_,?_⟩
  · intro z hZ
    have hb := hU z hZ
    rw [chain_eval,reflectZ_eval]
    dsimp [Bit] at *
    omega
  · rw [chain_eval,reflectZ_eval]; dsimp;omega

theorem no_span {X : Finset Z3} {U : UnimodMap3} {y : Z3} (hy : y ∈ rest X)
    (h : Strip X U) (he : (U.apply y).2.2 = 0) :
    ¬ BaseSpans (X.image U.apply) :=
  fun hb => hy.2 ⟨hy.1,U,⟨hb,h⟩,he⟩

theorem full_changes_height {X : Finset Z3} (hf : FullDim3 X) (d : ℤ) :
    ∃ x ∈ X, x.2.2 ≠ d := by
  by_contra! c
  obtain ⟨a,ha,b,hb,e,he,g,hg,hd⟩ := hf
  apply hd
  dsimp only [det3Z]
  rw [c _ ha,c _ hb,c _ he,c _ hg]
  ring

theorem Failed.two_zero {X : Finset Z3} (H : Failed X) (h : Flat X) :
    ∃ u ∈ X, ∃ v ∈ X, u.2.2 = 0 ∧ v.2.2 = 0 ∧ (v.1 ≠ u.1 ∨ v.2.1 ≠ u.2.1) := by
  obtain ⟨u,hu,he⟩ := full_changes_height H.hf 1
  have hz : u.2.2 = 0 := (h _ hu).resolve_right he
  by_contra! bad
  apply (H.move reflectZ).obs.notPyramid (reflectZ.apply u)
  refine ⟨by simp [hz],Finset.mem_image_of_mem _ hu,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  rcases h _ hv with hv0|hv1
  · obtain ⟨e,f⟩ := bad _ hu _ hv hz hv0
    exact Or.inr (congrArg reflectZ.apply (Prod.ext e (Prod.ext f (hv0.trans hz.symm))))
  exact Or.inl (by simp [hv1])

theorem Failed.axis_frame {X : Finset Z3} (H : Failed X) :
    ∃ Y : Finset Z3, Failed Y ∧ Flat Y ∧
      (0,0,0) ∈ Y ∧ (∃ m : ℤ, 0 < m ∧ (m,0,0) ∈ Y) ∧
      (∀ z ∈ Y, z.2.2 = 0 → z.2.1 = 0) := by
  obtain ⟨y,hy,U,hu,he⟩ := H.first H.obs.infiniteRest (Subset.refl _)
  obtain ⟨p,hp,q,hq,p0,q0,hn⟩ := (H.move U).two_zero (strip_is_flat hu)
  obtain ⟨V,g,hg,_,_,hv,hp',hq'⟩ := align_xy _ _ hn
  let W := chainU V U
  have ew (z : Z3) : (W.apply z).2.2 = (U.apply z).2.2 := by
    unfold W
    rw [chain_eval,hv]
  have hw : Strip X W := fun z hz => by rw [ew]; exact hu z hz
  have ns := no_span hy hw ((ew _).trans he)
  have im : (X.image U.apply).image V.apply = X.image W.apply := by
    rw [Finset.image_image]
    exact congrArg (fun f => X.image f) (funext fun z => (chain_eval V U z).symm)
  have pY : (0,0,0) ∈ X.image W.apply := by
    rw [← im]
    have hp0 := Finset.mem_image_of_mem V.apply hp
    rwa [hp',p0] at hp0
  have qY : (g,0,0) ∈ X.image W.apply := by
    rw [← im]
    have hq0 := Finset.mem_image_of_mem V.apply hq
    rwa [hq',q0] at hq0
  refine ⟨_,H.move W,strip_is_flat hw,pY,⟨g,hg,qY⟩,?_⟩
  intro z hz hc
  by_contra e
  apply ns
  exact ⟨_,Finset.mem_filter.mpr ⟨pY,rfl⟩,_,Finset.mem_filter.mpr ⟨qY,rfl⟩,
    _,Finset.mem_filter.mpr ⟨hz,hc⟩,by simpa using mul_ne_zero hg.ne' e⟩

theorem interval_in_segment (a b c s t : ℤ) (ha : a ≤ c) (hb : c ≤ b) :
    ofZ3 (c,s,t) ∈ segment ℝ (ofZ3 (a,s,t)) (ofZ3 (b,s,t)) := by
  by_cases h : a = b
  · rw [show c=a by omega]; exact left_mem_segment _ _ _
  have l : (a:ℝ) ≤ c := by exact_mod_cast ha
  have r : (c:ℝ) ≤ b := by exact_mod_cast hb
  have d : 0 < (b:ℝ) - a := sub_pos.mpr (lt_of_le_of_ne (l.trans r)
    (by exact_mod_cast h))
  refine ⟨((b:ℝ)-c)/(b-a),((c:ℝ)-a)/(b-a),div_nonneg (sub_nonneg.mpr r) d.le,
    div_nonneg (sub_nonneg.mpr l) d.le,?_,?_⟩
  · field_simp; ring
  · ext <;> simp [ofZ3] <;> field_simp <;> ring

theorem fibre_interval (X : Finset Z3) (hl : LatticeConvex3 X) (s t : ℤ)
    (ex : ∃ c : ℤ, (c,s,t) ∈ X) :
    ∃ a b : ℤ, a ≤ b ∧ (a,s,t) ∈ X ∧ (b,s,t) ∈ X ∧
      ∀ c : ℤ, (c,s,t) ∈ X ↔ a ≤ c ∧ c ≤ b := by
  let L := X.filter (fun x => x.2.1 = s ∧ x.2.2 = t)
  obtain ⟨c,hc⟩ := ex
  have ne : L.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨hc,rfl,rfl⟩⟩
  obtain ⟨⟨a,u,v⟩,ha,lo⟩ := L.exists_min_image (fun x => x.1) ne
  obtain ⟨⟨b,w,z⟩,hb,hi⟩ := L.exists_max_image (fun x => x.1) ne
  have le : a ≤ b := lo _ hb
  obtain ⟨p,(e : u = s),(f : v = t)⟩ := Finset.mem_filter.mp ha
  obtain ⟨q,(g : w = s),(h : z = t)⟩ := Finset.mem_filter.mp hb
  subst u v w z
  refine ⟨a,b,le,p,q,fun r => ⟨?_,?_⟩⟩
  · intro he
    have hr : (r,s,t) ∈ L := Finset.mem_filter.mpr ⟨he,rfl,rfl⟩
    exact ⟨lo _ hr,hi _ hr⟩
  rintro ⟨u,v⟩
  exact (hl _).mp ((hull_iff _ _).mpr
    ((convex_convexHull ℝ _).segment_subset (body_pt p) (body_pt q)
      (interval_in_segment _ _ _ _ _ u v)))

structure AxisData (X : Finset Z3) : Prop where
  flat : Flat X
  origin : (0,0,0) ∈ X
  unit : (1,0,0) ∈ X
  axis : ∀ z ∈ X, z.2.2 = 0 → z.2.1 = 0

theorem Failed.to_axis {X : Finset Z3} (H : Failed X) :
    ∃ Y : Finset Z3, Failed Y ∧ AxisData Y := by
  obtain ⟨Y,G,h,h0,⟨m,hm,h1⟩,ha⟩ := H.axis_frame
  obtain ⟨a,b,_,_,_,e⟩ := fibre_interval Y G.hl 0 0 ⟨0,h0⟩
  have hp := (e 0).mp h0
  have hq := (e m).mp h1
  exact ⟨Y,G,h,h0,(e 1).mpr (by omega),ha⟩

theorem AxisData.bounds {X : Finset Z3} (A : AxisData X) (H : Failed X) :
    ∃ lo hi : ℤ, (∀ z ∈ X, z.2.2 = 1 → lo ≤ z.2.1 ∧ z.2.1 ≤ hi) ∧
    (∃ a : ℤ, (a,lo,1) ∈ X) ∧ (∃ a : ℤ, (a,hi,1) ∈ X) ∧ lo ≤ hi := by
  let top := X.filter fun z => z.2.2 = 1
  obtain ⟨p,hp,ph⟩ := full_changes_height H.hf 0
  have ne : top.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨hp,(A.flat _ hp).resolve_left ph⟩⟩
  obtain ⟨⟨a,lo,t⟩,ha,l⟩ := top.exists_min_image (fun z => z.2.1) ne
  obtain ⟨⟨b,hi,u⟩,hb,r⟩ := top.exists_max_image (fun z => z.2.1) ne
  have le : lo ≤ hi := l _ hb
  obtain ⟨p,(f : t = 1)⟩ := Finset.mem_filter.mp ha
  obtain ⟨q,(g : u = 1)⟩ := Finset.mem_filter.mp hb
  subst t u
  exact ⟨lo,hi,fun z hz he => ⟨l z (Finset.mem_filter.mpr ⟨hz,he⟩),
    r z (Finset.mem_filter.mpr ⟨hz,he⟩)⟩,⟨a,p⟩,⟨b,q⟩,le⟩

theorem AxisData.nonzero_spread {X : Finset Z3} (A : AxisData X)
    (hf : FullDim3 X) {lo hi : ℤ}
    (bd : ∀ z ∈ X, z.2.2 = 1 → lo ≤ z.2.1 ∧ z.2.1 ≤ hi)
    (hh : lo ≤ hi) : lo < hi := by
  by_contra! e
  have eq (x : Z3) (h : x ∈ X) : x.2.1 = lo*x.2.2 := by
    rcases A.flat _ h with h0|h1
    · rw [A.axis _ h h0,h0,mul_zero]
    have := bd _ h h1
    rw [h1,mul_one]
    omega
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hn⟩ := hf
  apply hn
  dsimp only [det3Z]
  rw [eq _ ha,eq _ hb,eq _ hc,eq _ hd]
  ring

theorem row_segment (a b c l h d : ℤ) (hl : l ≤ d) (hr : d ≤ h) (lt : l < h)
    (he : (b-a)*(d-l) = (c-a)*(h-l)) :
    ofZ3 (c,d,1) ∈ segment ℝ (ofZ3 (a,l,1)) (ofZ3 (b,h,1)) := by
  have x : (l:ℝ) ≤ d := by exact_mod_cast hl
  have y : (d:ℝ) ≤ h := by exact_mod_cast hr
  have z : (l:ℝ) < h := by exact_mod_cast lt
  have p := sub_pos.mpr z
  have q : ((b:ℝ)-a)*(d-l) = (c-a)*(h-l) := by exact_mod_cast he
  refine ⟨((h:ℝ)-d)/(h-l),((d:ℝ)-l)/(h-l),div_nonneg (sub_nonneg.mpr y) p.le,
    div_nonneg (sub_nonneg.mpr x) p.le,?_,?_⟩
  · field_simp; ring
  · ext <;> simp [ofZ3] <;> field_simp <;> linarith

theorem AxisData.top_triangle {X : Finset Z3} (A : AxisData X) (H : Failed X)
    {lo hi a b : ℤ} (p : (a,lo,1) ∈ X) (q : (b,hi,1) ∈ X)
    (bd : ∀ z ∈ X, z.2.2 = 1 → lo ≤ z.2.1 ∧ z.2.1 ≤ hi) (lt : lo < hi) :
    ∃ u ∈ X, ∃ v ∈ X, ∃ w ∈ X, u.2.2 = 1 ∧ v.2.2 = 1 ∧ w.2.2 = 1 ∧
      (v.1-u.1)*(w.2.1-u.2.1) ≠ (w.1-u.1)*(v.2.1-u.2.1) := by
  by_contra! he
  obtain ⟨r,s,_,hr,hs,interval⟩ := fibre_interval X H.hl 0 0 ⟨_,A.origin⟩
  apply H.obs.notSegments _ hr _ hs _ p _ q
  rintro ⟨c,d,t⟩ h
  rcases A.flat _ h with h0|h1
  · have hd : d = 0 := A.axis _ h h0
    change t = 0 at h0
    subst d t
    have hh := (interval c).mp h
    exact Or.inl (interval_in_segment _ _ _ _ _ hh.1 hh.2)
  have bound := bd _ h h1
  change t = 1 at h1
  subst t
  exact Or.inr (row_segment _ _ _ _ _ _ bound.1 bound.2 lt
    (he _ p _ q _ h rfl rfl rfl))

theorem backward_member (X : Finset Z3) (U : UnimodMap3) (z : Z3) :
    z ∈ X.image U.inv.apply ↔ U.apply z ∈ X := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rwa [U.apply_inv]
  intro h
  exact Finset.mem_image.mpr ⟨_,h,U.inv_apply _⟩

theorem image_reverse (X : Finset Z3) (U : UnimodMap3) :
    X = (X.image U.inv.apply).image U.apply := by
  rw [Finset.image_image]
  simp [Function.comp_def,U.apply_inv]

def shearUp (a b c l : ℤ) : UnimodMap3 :=
  ⟨⟨(a,0,0),(1,0,0),(c-b,1,0),(b-a,l,1)⟩,by norm_num [det3Z]⟩

@[simp] theorem shearUp_eval (a b c l x y z : ℤ) :
    (shearUp a b c l).apply (x,y,z) =
      (a+x+y*(c-b)+z*(b-a),y+z*l,z) := by simp [shearUp,AffMap3.apply]

theorem AxisData.no_prism {X : Finset Z3} (A : AxisData X) (H : Failed X)
    {l : ℤ} (hL : ∃ b : ℤ, (b,l,1) ∈ X) (hU : ∃ c : ℤ, (c,l+1,1) ∈ X)
    (bd : ∀ z ∈ X, z.2.2 = 1 → l ≤ z.2.1 ∧ z.2.1 ≤ l+1) : False := by
  obtain ⟨a,r,ha,_,_,fa⟩ := fibre_interval _ H.hl 0 0 ⟨_,A.origin⟩
  obtain ⟨b,s,hb,_,_,fb⟩ := fibre_interval _ H.hl _ _ hL
  obtain ⟨c,t,hc,_,_,fc⟩ := fibre_interval _ H.hl _ _ hU
  let V := shearUp a b c l
  apply H.bad
  apply finite_certificate X H.hf H.hl
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨V,(r-a).toNat,(s-b).toNat,(t-c).toNat,
    _,image_reverse X V,?_⟩))))
  rintro ⟨x,y,z⟩
  rw [backward_member]
  simp only [V,shearUp_eval]
  constructor
  · intro hx
    rcases A.flat _ hx with h0|h1
    · change z = 0 at h0
      have hh := A.axis _ hx h0
      dsimp at hh
      have hy : y = 0 := by rw [h0,zero_mul,add_zero] at hh; exact hh
      subst y z
      simp only [zero_mul,add_zero] at hx
      have := (fa _).mp hx
      exact Or.inl ⟨rfl,rfl,by omega⟩
    change z = 1 at h1
    have hh := bd _ hx h1
    subst z
    simp only [one_mul] at hh hx
    rcases (show y = 0 ∨ y = 1 by omega) with rfl|rfl
    · rw [zero_add] at hx
      have := (fb _).mp hx
      simp only [zero_mul,add_zero] at this
      exact Or.inr (Or.inl ⟨rfl,rfl,by omega⟩)
    rw [add_comm 1 l] at hx
    have := (fc _).mp hx
    simp only [one_mul] at this
    exact Or.inr (Or.inr ⟨rfl,rfl,by omega⟩)
  · rintro (⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩)
    · simp only [zero_mul,add_zero,fa]; omega
    · simp only [one_mul,zero_add,fb,zero_mul,add_zero]; omega
    · rw [one_mul,one_mul,one_mul,add_comm 1 l]
      exact (fc _).mpr (by omega)

theorem AxisData.long {X : Finset Z3} (A : AxisData X) (H : Failed X) :
    ∃ lo hi, LongSlab X 0 lo hi := by
  obtain ⟨l,h,bd,lo,hi,le⟩ := A.bounds H
  have lt := A.nonzero_spread H.hf bd le
  have hh : l+2 ≤ h := by
    by_contra! he
    have eq : h = l+1 := by omega
    subst h
    exact A.no_prism H lo hi bd
  obtain ⟨a,ha⟩ := lo
  obtain ⟨b,hb⟩ := hi
  exact ⟨l,h,A.origin,A.unit,A.axis,hh,bd,⟨a,ha⟩,⟨b,hb⟩,A.top_triangle H ha hb bd lt⟩

theorem reflected_top {X : Finset Z3} {lo hi : ℤ} (h : LongSlab X 0 lo hi) :
    BaseSpans (X.image reflectZ.apply) := by
  obtain ⟨p,hp,q,hq,r,hr,a,b,c,he⟩ := h.triangle
  have m (u : Z3) (hu : u ∈ X) (hz : u.2.2 = 1) :
      reflectZ.apply u ∈ base0 (X.image reflectZ.apply) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu,by simp [hz]⟩
  exact ⟨_,m _ hp a,_,m _ hq b,_,m _ hr c,by
    simp only [reflectZ_eval,sub_ne_zero]
    rwa [mul_comm (q.2.1-p.2.1)]⟩

theorem AxisData.transverse {X : Finset Z3} (A : AxisData X) (H : Failed X) :
    ∃ y ∈ rest X, ∃ U : UnimodMap3, Strip X U ∧ (U.apply y).2.2 = 0 ∧
      (U.c1.2.2 = 1 ∨ U.c1.2.2 = -1) := by
  obtain ⟨l,r,sl⟩ := A.long H
  obtain ⟨y,⟨hy,hy0⟩,U,hw,he⟩ :=
    H.first (H.obs.offAxis _ _ _ sl) (fun _ h => h.1)
  refine ⟨y,hy,U,hw,he,?_⟩
  have h0 := hw _ A.origin
  have h1 := hw _ A.unit
  simp only [Bit,AffMap3.apply,zero_mul,one_mul,add_zero] at h0 h1
  by_contra! hh
  have hx : U.c1.2.2 = 0 := by omega
  have eq (p : Z3) : (U.apply p).2.2 = U.c2.2.2 * p.2.1 + U.c3.2.2 * p.2.2 + U.t.2.2 := by
    simp [AffMap3.apply,hx]; ring
  obtain ⟨h2,h3⟩ := long_normal sl U.c2.2.2 U.c3.2.2 U.t.2.2
    (fun p hp => by rw [← eq];exact hw p hp)
  have hgz : U.c3.2.2 ≠ 0 := by
    intro hz
    have hd := U.hdet
    simp [det3Z,hx,h2,hz] at hd
  have top := hw _ (Classical.choose_spec sl.upper)
  rw [eq,h2] at he top
  simp only [Bit,zero_mul,zero_add,mul_one] at top
  have hy1 : y.2.2 = 1 := by
    rcases h3 with e|e|e <;> rw [e] at he <;> simp only [zero_mul,zero_add,one_mul,
      neg_one_mul] at he <;> omega
  have hu : Strip X reflectZ := by
    intro x hx
    rw [reflectZ_eval]
    have hb := A.flat x hx
    dsimp [Bit] at hb ⊢
    omega
  exact no_span hy hu (by simp [hy1]) (reflected_top sl)

structure Corners (X : Finset Z3) : Prop where
  flat : Flat X
  side : ∀ z ∈ X, Bit z.2.1
  zero : ∀ z ∈ X, z.2.1 = 0 → z.1 = 0
  left : (0,0,0) ∈ X
  right : (0,0,1) ∈ X
  thin : ¬ BaseSpans X

theorem AxisData.cross {X : Finset Z3} (A : AxisData X) (H : Failed X) :
    ∃ Y : Finset Z3, Failed Y ∧ Corners Y := by
  obtain ⟨y,hy,U,hw,he,hc⟩ := A.transverse H
  let V : UnimodMap3 :=
    ⟨⟨(0,0,U.t.2.2),(0,0,U.c1.2.2),(1,0,U.c2.2.2),(0,1,U.c3.2.2)⟩,
      by simpa [det3Z] using hc⟩
  have ev (z : Z3) : V.apply z = (z.2.1,z.2.2,(U.apply z).2.2) := by
    simp [V,AffMap3.apply]
  have hV : Strip X V := by intro p hp;rw [ev]; exact hw _ hp
  have ha := hw _ A.origin
  have hb := hw _ A.unit
  have hn : (U.apply (0,0,0)).2.2 ≠ (U.apply (1,0,0)).2.2 := by
    simp [AffMap3.apply]
    omega
  have h0 : (0,0,(U.apply (0,0,0)).2.2) ∈ X.image V.apply := by
    simpa only [ev] using Finset.mem_image_of_mem V.apply A.origin
  have h1 : (0,0,(U.apply (1,0,0)).2.2) ∈ X.image V.apply := by
    simpa only [ev] using Finset.mem_image_of_mem V.apply A.unit
  refine ⟨_,H.move V,strip_is_flat hV,?_,?_,?_,?_,no_span hy hV (by rw [ev];exact he)⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [ev]
    exact A.flat _ hp
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [ev]
    exact A.axis _ hp
  · rcases ha with h|h
    · rwa [h] at h0
    have e := hb.resolve_right (by omega)
    rwa [e] at h1
  · rcases ha with h|h
    · have e := hb.resolve_left (by omega)
      rwa [e] at h1
    rwa [h] at h0

theorem Corners.level {X : Finset Z3} (C : Corners X) (H : Failed X) :
    ∃ a : ℤ, (a,1,0) ∈ X ∧ ∀ x : ℤ, (x,1,0) ∈ X → x = a := by
  have ex : ∃ a : ℤ, (a,1,0) ∈ X := by
    obtain ⟨u,hu,v,hv,u0,v0,hne⟩ := H.two_zero C.flat
    have aux (w : Z3) (hw : w ∈ X) (w0 : w.2.2 = 0) (w1 : w.2.1 = 1) :
        ∃ a : ℤ, (a,1,0) ∈ X := by
      refine ⟨w.1,?_⟩
      rw [← w1, ← w0]
      exact hw
    rcases C.side _ hu with p|p
    · rcases C.side _ hv with q|q
      · have := C.zero _ hu p
        have := C.zero _ hv q
        omega
      exact aux _ hv v0 q
    exact aux _ hu u0 p
  obtain ⟨a,ha⟩ := ex
  refine ⟨a,ha,fun x hx => ?_⟩
  by_contra he
  apply C.thin
  refine ⟨_,Finset.mem_filter.mpr ⟨C.left,rfl⟩,_,Finset.mem_filter.mpr ⟨ha,rfl⟩,
    _,Finset.mem_filter.mpr ⟨hx,rfl⟩,?_⟩
  simp
  omega

theorem Corners.outer {X : Finset Z3} (C : Corners X) (H : Failed X)
    (a : ℤ) (he : ∀ x : ℤ, (x,1,0) ∈ X → x = a) :
    ∃ b : ℤ, (b,1,1) ∈ X ∧ b ≠ a := by
  by_contra! bad
  have same (w : Z3) (hw : w ∈ X) : w.1 = a*w.2.1 := by
    rcases C.side w hw with h|h
    · rw [C.zero _ hw h,h,mul_zero]
    rw [h,mul_one]
    rcases C.flat w hw with f|f
    · exact he _ (by rw [← h,← f]; exact hw)
    exact bad _ (by simpa only [h,f] using (show (w.1,w.2.1,w.2.2) ∈ X from hw))
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hn⟩ := H.hf
  apply hn
  dsimp only [det3Z]
  rw [same _ hp,same _ hq,same _ hr,same _ hs]
  ring

def unfoldSquare (a : ℤ) : UnimodMap3 :=
  ⟨⟨(a,1,1),(-a,-1,0),(0,0,-1),(1,0,0)⟩,by norm_num [det3Z]⟩

@[simp] theorem unfoldSquare_eval (a i j k : ℤ) :
    (unfoldSquare a).apply (i,j,k) = (a-i*a+k,1-i,1-j) := by
  ext <;> simp [unfoldSquare,AffMap3.apply] <;> ring

theorem Corners.form {X : Finset Z3} (C : Corners X) (H : Failed X) :
    ∃ (U : UnimodMap3) (l r : ℤ), l ≤ r ∧ ¬(l = 0 ∧ r = 0) ∧
      X = (XabSet l r).image U.apply := by
  obtain ⟨a,ha,he⟩ := C.level H
  obtain ⟨b,hb,hne⟩ := C.outer H a he
  obtain ⟨l,r,le,_,_,hf⟩ := fibre_interval X H.hl 1 1 ⟨b,hb⟩
  have hbb := (hf b).mp hb
  refine ⟨unfoldSquare a,l-a,r-a,by omega,by omega,?_⟩
  ext ⟨x,y,z⟩
  constructor
  · intro hw
    rcases C.side _ hw with h|h
    · have hx : x=0 := C.zero _ hw h
      change y=0 at h
      subst x y
      rcases C.flat _ hw with f|f
      · change z = 0 at f
        subst z
        exact Finset.mem_image.mpr ⟨(1,1,0),by simp [XabSet],by simp⟩
      change z = 1 at f
      subst z
      exact Finset.mem_image.mpr ⟨(1,0,0),by simp [XabSet],by simp⟩
    change y = 1 at h
    subst y
    rcases C.flat _ hw with f|f
    · change z = 0 at f
      subst z
      have hi := he x hw
      subst x
      exact Finset.mem_image.mpr ⟨(0,1,0),by simp [XabSet],by simp⟩
    change z = 1 at f
    subst z
    have hr := (hf _).mp hw
    exact Finset.mem_image.mpr ⟨(0,0,x-a),Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨x-a,Finset.mem_Icc.mpr (by omega),rfl⟩)),by simp⟩
  · intro hx
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp hx
    rw [← eq]
    simp only [XabSet,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_Icc] at hw
    rcases hw with (rfl|rfl|rfl)|⟨k,hk,rfl⟩
    · simpa using C.right
    · simpa using ha
    · simpa using C.left
    · simp [hf]
      omega

theorem no_failure {X : Finset Z3} (H : Failed X) : False := by
  obtain ⟨_,G,A⟩ := H.to_axis
  obtain ⟨Y,K,C⟩ := A.cross G
  exact K.bad (finite_certificate Y K.hf K.hl (Or.inr (Or.inr (Or.inr (Or.inl (C.form K))))))

/-- Averkov–Hojny–Schymura, Conjecture 10 in dimension 3.
    The only hypotheses are the two domain conditions on the finite input. -/
theorem conjecture10 (X : Finset Z3) (hf : FullDim3 X) (hl : LatticeConvex3 X) :
    ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y := by
  by_contra bad
  exact no_failure ⟨hf,hl,bad⟩

/-- The box supremum and all finite-comparison supremum.
    The order argument follows AHSC10.Main with the witness supplied here. -/
theorem conjecture10_local
    (X : Finset Z3) (hFD : FullDim3 X) (hLC : LatticeConvex3 X) :
    rcLoc3 X = rc3 X ∧
    sSup {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = m} = rc3 X := by
  rcases poly_of_latticeConvex X hLC with ⟨kP, PP, hPP⟩
  have hle_rc : ∀ Y : Finset Z3, rcOn3 X Y ≤ rc3 X := by
    intro Y
    unfold rcOn3 rc3
    have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, IsRelaxation3 X P}).Nonempty := ⟨kP, PP, hPP⟩
    apply le_csInf hne
    rintro k ⟨P, hP⟩
    exact Nat.sInf_le ⟨P, isRelaxation_imp_separates hP⟩
  obtain ⟨Yw,hYw_disj,h_w⟩ := conjecture10 X hFD hLC
  have hYw_eq := h_w.symm
  constructor
  · let t0 : ℕ := Yw.sup (fun p => Int.natAbs p.1 + Int.natAbs p.2.1 + Int.natAbs p.2.2)
    have hsub : Yw ⊆ Box3 t0 := by
      intro z hz
      rw [mem_Box3]
      have hle : Int.natAbs z.1 + Int.natAbs z.2.1 + Int.natAbs z.2.2 ≤ t0 :=
        Finset.le_sup (f := fun p : Z3 => Int.natAbs p.1 + Int.natAbs p.2.1 + Int.natAbs p.2.2) hz
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hge : rcOn3 X Yw ≤ rcOn3 X (Box3 t0) := by
      unfold rcOn3
      have hne : ({k : ℕ | ∃ P : Fin k → Halfspace3, Separates3 X (Box3 t0) P}).Nonempty :=
        ⟨kP, PP, isRelaxation_imp_separates hPP⟩
      apply le_csInf hne
      rintro k ⟨P, hP⟩
      exact Nat.sInf_le ⟨P, hP.1, fun y hy hyX => hP.2 y (hsub hy) hyX⟩
    have heq_t0 : rcOn3 X (Box3 t0) = rc3 X := by
      have := hle_rc (Box3 t0)
      omega
    unfold rcLoc3
    have hmem : rc3 X ∈ {m : ℕ | ∃ t : ℕ, m = rcOn3 X (Box3 t)} := ⟨t0, heq_t0.symm⟩
    have hub : ∀ m ∈ {m : ℕ | ∃ t : ℕ, m = rcOn3 X (Box3 t)}, m ≤ rc3 X := by
      rintro m ⟨t, rfl⟩
      exact hle_rc (Box3 t)
    exact le_antisymm (csSup_le ⟨rc3 X, hmem⟩ hub) (le_csSup ⟨rc3 X, hub⟩ hmem)
  · have hmem : rc3 X ∈ {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = m} :=
      ⟨Yw, hYw_disj, hYw_eq⟩
    have hub : ∀ m ∈ {m : ℕ | ∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rcOn3 X Y = m}, m ≤ rc3 X := by
      rintro m ⟨Y, _, rfl⟩
      exact hle_rc Y
    exact le_antisymm (csSup_le ⟨rc3 X, hmem⟩ hub) (le_csSup ⟨rc3 X, hub⟩ hmem)


end AuditC10
end

#print axioms AuditC10.Failed.move
#print axioms AuditC10.Failed.obs
#print axioms AuditC10.strip_is_flat
#print axioms AuditC10.Failed.first
#print axioms AuditC10.no_span
#print axioms AuditC10.full_changes_height
#print axioms AuditC10.Failed.two_zero
#print axioms AuditC10.Failed.axis_frame
#print axioms AuditC10.interval_in_segment
#print axioms AuditC10.fibre_interval
#print axioms AuditC10.Failed.to_axis
#print axioms AuditC10.AxisData.bounds
#print axioms AuditC10.AxisData.nonzero_spread
#print axioms AuditC10.row_segment
#print axioms AuditC10.AxisData.top_triangle
#print axioms AuditC10.backward_member
#print axioms AuditC10.image_reverse
#print axioms AuditC10.AxisData.no_prism
#print axioms AuditC10.AxisData.long
#print axioms AuditC10.reflected_top
#print axioms AuditC10.AxisData.transverse
#print axioms AuditC10.AxisData.cross
#print axioms AuditC10.Corners.level
#print axioms AuditC10.Corners.outer
#print axioms AuditC10.Corners.form
#print axioms AuditC10.no_failure
#print axioms AuditC10.conjecture10
#print axioms AuditC10.conjecture10_local
#check AuditC10.conjecture10
#check AuditC10.conjecture10_local
