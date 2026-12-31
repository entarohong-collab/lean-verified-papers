module

public import ProofExtensions

@[expose] public section


/- Paper 6. Two discrete steps in the projection argument.
   The first auxiliary convex combination repeats the private triangle
   calculation from ProofExtensions so that imports use only public names. -/
namespace AuditC10
open AHSC10
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- If no integer is strictly between the two endpoints of the
    first row, a triangle of height at least two is highly restricted. -/
theorem first_row_test (a h m : ℤ) (hh : 2 ≤ h) (hm : 1 ≤ m)
    (hollow : ∀ u : ℤ, a < h*u → h*u < a + m*(h-1) → False) :
    (m = 1 ∧ (a%h = 0 ∨ a%h = 1)) ∨ (m = 2 ∧ h = 2 ∧ a%h = 0) := by
  have e := Int.emod_add_mul_ediv a h
  have lo := Int.emod_nonneg a (show h ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos a (show 0 < h by omega)
  have left : a < h*(a/h+1) := by rw [mul_add,mul_one]; omega
  have right := le_of_not_gt (hollow _ left)
  rw [mul_add,mul_one] at right
  by_cases h1 : m = 1
  · subst m
    rw [one_mul] at right
    omega
  have big : 2*(h-1) ≤ m*(h-1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h2 : h = 2 := by omega
  subst h
  norm_num at right
  omega

private theorem in_fibre_tri (X : Finset Z3) (p q y z : Z3) (hp : p ∈ X) (hq : q ∈ X)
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

/-- At a vertex of a projected doubled triangle, a point over an edge
    midpoint and a point over the far endpoint prevent escape in height.
    This also works when both fixed points are in the vertex fibre. -/
theorem fibre_bound (X : Finset Z3) (M : ℤ)
    (bound : ∀ w ∈ X, |w.2.2| ≤ M) (x y t s a : ℤ)
    (hp : (x,y,t) ∈ X) (hq : (2*x,2*y,s) ∈ X)
    (hy : IsObserver3 X (0,0,a)) : |a| ≤ 3*M+2 := by
  have ht : -M ≤ t ∧ t ≤ M := abs_le.mp (bound _ hp)
  have hs : -M ≤ s ∧ s ≤ M := abs_le.mp (bound _ hq)
  have cut (z : ℤ) (hz : InConv3 (insert (0,0,a) X) (ofZ3 (x,y,z))) :
      (-M ≤ z ∧ z ≤ M) ∨ z = a := by
    rcases hy.2 _ hz with h | h
    · exact Or.inl (abs_le.mp (bound _ h))
    · exact Or.inr (congrArg (fun u : Z3 => u.2.2) h)
  rw [abs_le]
  by_cases h : 2 ≤ a+s-2*t
  · let D := a+s-2*t
    let r := D/2
    have hD : 2 ≤ D := h
    have hw := in_fibre_tri X _ _ (0,0,a) (x,y,t+r) hp hq D r r
      (by dsimp [r];omega) (by dsimp [r];omega) (by dsimp [r];omega)
      (by dsimp [r];omega) (by dsimp only;ring) (by dsimp only;ring)
      (by dsimp only [D];ring)
    have hcut := cut _ hw
    dsimp [r,D] at hcut
    omega
  by_cases l : 2 ≤ 2*t-a-s
  · let D := 2*t-a-s
    let r := D/2
    have hD : 2 ≤ D := l
    have hw := in_fibre_tri X _ _ (0,0,a) (x,y,t-r) hp hq D r r
      (by dsimp [r];omega) (by dsimp [r];omega) (by dsimp [r];omega)
      (by dsimp [r];omega) (by dsimp only;ring) (by dsimp only;ring)
      (by dsimp only [D];ring)
    have hcut := cut _ hw
    dsimp [r,D] at hcut
    omega
  omega

/-- All observers above the vertex (0,0) are bounded in the exceptional
    projection with corners (0,0), (2,0), (0,2). -/
theorem double_triangle_finite (X : Finset Z3) (hf : FullDim3 X)
    (ht : ∀ z ∈ X, 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ z.1+z.2.1 ≤ 2)
    (ha : ∃ a : ℤ, (2,0,a) ∈ X) (hb : ∃ b : ℤ, (0,2,b) ∈ X) :
    {z : Z3 | IsObserver3 X z ∧ z.1 = 0 ∧ z.2.1 = 0}.Finite := by
  obtain ⟨M,hM⟩ := (X.finite_toSet.image (fun z => |z.2.2|)).bddAbove
  have bd (w : Z3) (hw : w ∈ X) : |w.2.2| ≤ M := hM ⟨w,hw,rfl⟩
  have ex : ∃ z ∈ X, z.1 + z.2.1 ≠ 2 := by
    by_contra! he
    obtain ⟨a,aa,b,bb,c,cc,d,dd,hd⟩ := hf
    have line (p : Z3) (h : p ∈ X) : p.2.1 = 2 - p.1 := by
      have := he p h
      omega
    apply hd
    dsimp only [sub3Z,det3Z]
    rw [line a aa,line b bb,line c cc,line d dd]
    ring
  obtain ⟨⟨x,y,t⟩,hp,hn⟩ := ex
  have hh := ht _ hp
  dsimp only at hh hn
  obtain ⟨s,hq⟩ : ∃ s : ℤ, (2*x,2*y,s) ∈ X := by
    rcases (show (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨t,by simpa using hp⟩
    · simpa using ha
    · simpa using hb
  let f (w : ℤ) : Z3 := (0,0,w)
  apply ((Set.finite_Icc (-(3*M+2)) (3*M+2)).image f).subset
  rintro ⟨a,b,c⟩ ⟨hy,h₁,h₂⟩
  change a = 0 at h₁
  change b = 0 at h₂
  subst a
  subst b
  exact ⟨c,abs_le.mp (fibre_bound X M bd x y t s c hp hq hy),rfl⟩
end AuditC10
#print axioms AuditC10.first_row_test
#print axioms AuditC10.fibre_bound
#print axioms AuditC10.double_triangle_finite
