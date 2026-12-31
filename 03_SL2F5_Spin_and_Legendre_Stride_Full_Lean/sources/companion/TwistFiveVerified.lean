module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section


namespace TwistFiveVerified

theorem primitive (n : ℕ) :
    (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 4 then (1 : ℤ) else if k % 5 = 2 ∨ k % 5 = 3 then -1 else 0) n =
      (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) n -
      2 * (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (n + 4) +
      (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (n + 3) := by
  dsimp only
  split_ifs <;> omega

theorem summation (w : ℕ → ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range N,
      (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) i *
        (fun (u : ℕ → ℤ) (j : ℕ) => u j - 2 * u (j + 1) + u (j + 2)) w i) =
      (∑ i ∈ Finset.range N,
        (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 4 then (1 : ℤ) else if k % 5 = 2 ∨ k % 5 = 3 then -1 else 0) i * w i) +
      ((fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (N + 3) -
        2 * (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (N + 4)) * w N +
      (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (N + 4) * w (N + 1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, primitive n]
    have hp : (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (n + 5) =
        (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) n := by simp
    change _ = _ +
      ((fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (n + 4) -
        2 * (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (n + 5)) * w (n + 1) +
      (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) (n + 5) * w (n + 2)
    rw [hp]
    ring

theorem osc (w : ℕ → ℤ) (N : ℕ) :
    |∑ i ∈ Finset.range N,
      (2 * (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 2 then (1 : ℤ) else 0) i - 1) *
        (fun (u : ℕ → ℤ) (j : ℕ) => u j - 2 * u (j + 1) + u (j + 2)) w i| ≤
      ∑ i ∈ Finset.range N, |(fun (u : ℕ → ℤ) (j : ℕ) => u j - 2 * u (j + 1) + u (j + 2)) w i| := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  rw [abs_mul]
  split <;> simp

theorem telescope (w : ℕ → ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (fun (u : ℕ → ℤ) (j : ℕ) => u j - 2 * u (j + 1) + u (j + 2)) w i =
      w 0 - w 1 - w N + w (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sharpBound (w : ℕ → ℤ) (N : ℕ) (h₀ : w N = 0) (h₁ : w (N + 1) = 0) :
    |2 * (∑ i ∈ Finset.range N,
        (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 4 then (1 : ℤ) else if k % 5 = 2 ∨ k % 5 = 3 then -1 else 0) i * w i) -
        (w 0 - w 1)| ≤
      ∑ i ∈ Finset.range N, |(fun (u : ℕ → ℤ) (j : ℕ) => u j - 2 * u (j + 1) + u (j + 2)) w i| := by
  have h := osc w N
  simp_rw [sub_mul, one_mul, mul_assoc] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, summation, telescope, h₀, h₁] at h
  simpa using h

theorem attained :
    (fun k : ℕ => if k = 2 ∨ k = 3 then (1 : ℤ) else 0) 0 =
      (fun k : ℕ => if k = 2 ∨ k = 3 then (1 : ℤ) else 0) 1 ∧
    (fun k : ℕ => if k = 2 ∨ k = 3 then (1 : ℤ) else 0) 4 = 0 ∧
    (fun k : ℕ => if k = 2 ∨ k = 3 then (1 : ℤ) else 0) 5 = 0 ∧
    (∑ i ∈ Finset.range 4,
      (fun k : ℕ => if k % 5 = 1 ∨ k % 5 = 4 then (1 : ℤ) else if k % 5 = 2 ∨ k % 5 = 3 then -1 else 0) i *
        (fun k : ℕ => if k = 2 ∨ k = 3 then (1 : ℤ) else 0) i) = -2 ∧
    (∑ i ∈ Finset.range 4,
      |(fun (u : ℕ → ℤ) (j : ℕ) => u j - 2 * u (j + 1) + u (j + 2))
        (fun k : ℕ => if k = 2 ∨ k = 3 then (1 : ℤ) else 0) i|) = 4 := by
  decide

end TwistFiveVerified

#print axioms TwistFiveVerified.primitive
#print axioms TwistFiveVerified.summation
#print axioms TwistFiveVerified.osc
#print axioms TwistFiveVerified.telescope
#print axioms TwistFiveVerified.sharpBound
#print axioms TwistFiveVerified.attained
