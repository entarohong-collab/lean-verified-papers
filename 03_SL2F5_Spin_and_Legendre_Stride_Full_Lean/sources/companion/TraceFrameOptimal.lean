-- Closed identities over the integers and constructive minimal-scale divisibility.
-- No external library is required (5 matrix/det theorems axiom-free [];
-- the 2 divisibility theorems depend only on [propext, Quot.sound]).
module


@[expose] public section

namespace TraceFrameOptimal

abbrev Vec := Int × Int × Int
abbrev Mat := Vec × Vec × Vec

def dot (a b : Vec) : Int :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def transpose (A : Mat) : Mat :=
  ((A.1.1, A.2.1.1, A.2.2.1),
   (A.1.2.1, A.2.1.2.1, A.2.2.2.1),
   (A.1.2.2, A.2.1.2.2, A.2.2.2.2))

def rowMul (r : Vec) (T : Mat) : Vec := (dot r T.1, dot r T.2.1, dot r T.2.2)

def mul (A B : Mat) : Mat :=
  (rowMul A.1 (transpose B), rowMul A.2.1 (transpose B), rowMul A.2.2 (transpose B))

def diag (n : Int) : Mat := ((n, 0, 0), (0, n, 0), (0, 0, n))

def G : Mat := ((3, 0, 6), (0, 6, -3), (6, -3, 18))
def B : Mat := ((-3, -1, -1), (0, 1, 1), (1, 0, 1))
def C : Mat := mul (diag 66) B

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem gramNine : mul G (mul B (transpose B)) = diag 9 := by decide +kernel
theorem orthogonalNine : mul (transpose B) (mul G B) = diag 9 := by decide +kernel
theorem originalScale : mul G (mul C (transpose C)) = diag 39204 := by decide +kernel

/-- Determinant identity for `G`: `det G = 81`. -/
def det3 (A : Mat) : Int :=
  A.1.1 * (A.2.1.2.1 * A.2.2.2.2 - A.2.1.2.2 * A.2.2.2.1) -
  A.1.2.1 * (A.2.1.1 * A.2.2.2.2 - A.2.1.2.2 * A.2.2.1) +
  A.1.2.2 * (A.2.1.1 * A.2.2.2.1 - A.2.1.2.1 * A.2.2.1)

theorem detG_eq_81 : det3 G = 81 := by decide +kernel
theorem detB_eq_neg_three : det3 B = -3 := by decide +kernel

private theorem three_dvd_of_cube_mod3 (x : Int) (h : (x * x * x) % 3 = 0) : 3 ∣ x := by
  have hr : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have hlt : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  have h1 : (x * x) % 3 = ((x % 3) * (x % 3)) % 3 := Int.mul_emod x x 3
  have h2 : (x * x * x) % 3 = (((x * x) % 3) * (x % 3)) % 3 := Int.mul_emod (x * x) x 3
  rw [h1, h] at h2
  have hrem : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrem with h0 | h1' | h2'
  · exact ⟨x / 3, by omega⟩
  · rw [h1'] at h2; omega
  · rw [h2'] at h2; omega

/-- If an integer 3-column frame satisfies `B^T G B = m I` (so `m^3 = 81 * det(B)^2`),
    then `9 ∣ m`, proving `m = 9` is the minimal positive integer scale. -/
theorem min_scale_divisible_by_nine (m detB : Int) (hm : m * m * m = 81 * (detB * detB)) :
    9 ∣ m := by
  have hd3 : 3 ∣ m := three_dvd_of_cube_mod3 m (by rw [hm]; omega)
  rcases hd3 with ⟨k, hk⟩
  have h27 : 27 * (k * k * k) = 27 * (3 * (detB * detB)) := by
    rw [hk] at hm
    calc 27 * (k * k * k) = 3 * k * (3 * k) * (3 * k) := by
          have : 3 * 3 * 3 = (27 : Int) := by decide
          rw [← this]
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 81 * (detB * detB) := hm
      _ = 27 * (3 * (detB * detB)) := by
          have : 27 * 3 = (81 : Int) := by decide
          rw [← this]
          simp only [Int.mul_assoc]
  have hk_cube : k * k * k = 3 * (detB * detB) :=
    Int.eq_of_mul_eq_mul_left (by decide : (27 : Int) ≠ 0) h27
  have hdk3 : 3 ∣ k := three_dvd_of_cube_mod3 k (by rw [hk_cube]; omega)
  rcases hdk3 with ⟨q, hq⟩
  exact ⟨q, by omega⟩

/-- Universality over ANY column count `k ≥ 1`:
    If `G * (B * B^T) = m * I` for an integer matrix `B ∈ ℤ^{3×k}`, then the first column
    `(a, b, c)` of `B * B^T ∈ ℤ^{3×3}` satisfies `G * [a,b,c]^T = [m,0,0]^T`, forcing `9 ∣ m`
    (reflecting `(G⁻¹)_{1,1} = 11/9` with `gcd(11, 9) = 1`). -/
theorem any_frame_scale_divisible_by_nine (a b c m : Int)
    (h1 : 3 * a + 6 * c = m)
    (h2 : 6 * b - 3 * c = 0)
    (h3 : 6 * a - 3 * b + 18 * c = 0) : 9 ∣ m := by
  omega

end TraceFrameOptimal

#print axioms TraceFrameOptimal.gramNine
#print axioms TraceFrameOptimal.orthogonalNine
#print axioms TraceFrameOptimal.originalScale
#print axioms TraceFrameOptimal.detG_eq_81
#print axioms TraceFrameOptimal.detB_eq_neg_three
#print axioms TraceFrameOptimal.min_scale_divisible_by_nine
#print axioms TraceFrameOptimal.any_frame_scale_divisible_by_nine
