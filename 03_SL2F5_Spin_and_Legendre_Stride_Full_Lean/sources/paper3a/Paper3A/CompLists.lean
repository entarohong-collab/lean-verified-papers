module

public import Paper3A.SeqLemmas

@[expose] public section


/-!
# Efficient list tables for kernel evaluation, proven equal to the specification recurrences

`linRecRev c m` computes `[s m, s (m-1), …, s 0]` for `s = linRec (c.getD · 0) c.length`
in `O(m · |c|)` steps (structural recursion, every value computed once).
-/

namespace Paper3A

open Finset

variable {R : Type*} [CommRing R]

/-- Dot product of two lists (truncated to the shorter one). -/
def dotL (a b : List R) : R := (List.zipWith (· * ·) a b).sum

theorem dotL_cons (x y : R) (a b : List R) : dotL (x :: a) (y :: b) = x * y + dotL a b := by
  simp [dotL]

theorem dotL_nil_left (b : List R) : dotL [] b = 0 := by simp [dotL]

theorem dotL_nil_right (a : List R) : dotL a [] = 0 := by simp [dotL]

theorem dotL_eq_sum (a b : List R) :
    dotL a b = ∑ i ∈ range (min a.length b.length), a.getD i 0 * b.getD i 0 := by
  induction a generalizing b with
  | nil => simp [dotL_nil_left]
  | cons x a ih =>
    cases b with
    | nil => simp [dotL_nil_right]
    | cons y b =>
      rw [dotL_cons, ih b]
      simp only [List.length_cons]
      rw [show min (a.length + 1) (b.length + 1) = min a.length b.length + 1 by omega,
        Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

/-- Reverse table of the linear recurrence. -/
def linRecRev (c : List R) : ℕ → List R
  | 0 => [1]
  | m + 1 => dotL c (linRecRev c m) :: linRecRev c m

theorem linRecRev_eq (c : List R) (m : ℕ) :
    linRecRev c m = ((List.range (m + 1)).map (linRec (fun i => c.getD i 0) c.length)).reverse := by
  induction m with
  | zero => simp [linRecRev, List.range_one, linRec_zero]
  | succ m ih =>
    rw [linRecRev, ih, show List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] from
      List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    congr 1
    rw [linRec_succ, dotL_eq_sum]
    simp only [List.length_reverse, List.length_map, List.length_range]
    apply sum_congr rfl
    intro i hi
    have hi' : i < min c.length (m + 1) := mem_range.mp hi
    congr 1
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    congr 1

/-- Forward table `[s 0, …, s m]`. -/
def linRecTab (c : List R) (m : ℕ) : List R := (linRecRev c m).reverse

theorem linRecTab_getD (c : List R) (m j : ℕ) (hj : j ≤ m) :
    (linRecTab c m).getD j 0 = linRec (fun i => c.getD i 0) c.length j := by
  rw [linRecTab, linRecRev_eq, List.reverse_reverse,
    List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem linRec_congr (c c' : ℕ → R) (D : ℕ) (h : ∀ i, i < D → c i = c' i) :
    linRec c D = linRec c' D := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [linRec_zero, linRec_zero]
    | succ n =>
      rw [linRec_succ, linRec_succ]
      apply sum_congr rfl
      intro i hi
      have : i < min D (n + 1) := mem_range.mp hi
      rw [h i (by omega), ih (n - i) (by omega)]

end Paper3A
