/-
Q21Win.lean -- one extra finite check on the certificates of `Q21Data` (manuscript v2, Lemma 8).

The certificates of `Q21Data` were built for support points in the inner box
`I = {4, ..., 4k-5}^2` (manuscript v1.2).  Version 2 of the manuscript needs Lemma 8 on the
whole box `D = {0, ..., 4k-1}^2`.  `Cert.winOK` says: every lattice point `t` of a certificate
lies in every 4-aligned box `[4a, 4b-1]^2` that contains all its support points.  Since `D` is
such a box for every `k`, the certificates stay inside `D` whenever their support does.

Only the Lean core library is imported; the check is evaluated by the kernel (`decide +kernel`).
-/
module

public import Q21Data

@[expose] public section


namespace Q21

/-- every `t`-point lies in the 4-aligned window spanned by the support points:
`4 * floor((r + e)/4) <= r + e' <= 4 * floor((r + e)/4) + 3` for some support offsets `e`
(one inequality per side and coordinate) -/
def Cert.winOK (rx ry : Int) (c : Cert) : Bool :=
  c.t.all fun e' =>
    c.m.any (fun e => decide (4 * ((rx + e.2.1) / 4) ≤ rx + e'.2.1)) &&
    c.m.any (fun e => decide (rx + e'.2.1 ≤ 4 * ((rx + e.2.1) / 4) + 3)) &&
    c.m.any (fun e => decide (4 * ((ry + e.2.2) / 4) ≤ ry + e'.2.2)) &&
    c.m.any (fun e => decide (ry + e'.2.2 ≤ 4 * ((ry + e.2.2) / 4) + 3))

def winAll : Bool :=
  (List.range 4).all fun rx => (List.range 4).all fun ry =>
    (certsAt rx ry).all (Cert.winOK (rx : Int) (ry : Int))

theorem winAll_eq_true : winAll = true := by decide +kernel

/-- the five parts of Fact C exactly as listed in the manuscript (v2, section 2), in the order of
the table of section 5 (type 0 is the `K_4`) -/
def factC : List (List (Int × Int)) :=
  [[(1, 1), (0, 0), (2, 1), (1, 2)], [(-1, 0), (-1, 1), (0, 1)], [(-1, 2), (0, 2), (0, 3)],
   [(1, -1), (1, 0), (2, 0)], [(2, 2), (2, 3), (3, 3)]]

/-- `pieceRep` is the partition of Fact C: every listed point is the representative of its residue
class with the listed type, and every residue class is represented by a listed point of its type -/
def factCOK : Bool :=
  ((List.range 5).all fun τ => (factC.getD τ []).all fun p =>
      decide (pieceRep (p.1 % 4).toNat (p.2 % 4).toNat = (τ, p.1, p.2))) &&
  ((List.range 4).all fun rx => (List.range 4).all fun ry =>
      decide (((pieceRep rx ry).2.1, (pieceRep rx ry).2.2) ∈ factC.getD (pieceRep rx ry).1 []))

theorem factCOK_eq_true : factCOK = true := by decide +kernel

end Q21
