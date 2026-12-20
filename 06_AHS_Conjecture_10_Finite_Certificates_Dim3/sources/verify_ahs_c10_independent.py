"""Standalone pure-Python-stdlib exact-rational cross-checker for Averkov-Hojny-Schymura Conjecture 10.

Verifies using exact rational arithmetic (`fractions.Fraction`, zero third-party dependencies):
1. Case 6a (Theorem 4.1): explicit 4-facet relaxation P_eps on Z x Delta_2 across 72 (A, B, C) triples.
2. Case 6b (Lemma 5.1): 2D interior-row lattice-point formula across all H in [2..15], a in [-6..6], b in [-18..18].
3. Case 5 (Lemma 3.1): explicit 4-facet relaxation for X_{a,b} across all parameter regimes
   (0 = a < b, 0 < a = b, 0 < a < b including 4a > 3b, a < 0 < b, and b <= 0).
4. Proposition 9 / Lemma 8: |T_3 cap Z^3| = 20 and exact barycentric hiding-graph non-3-colorability
   for all four maximal-volume representatives Delta_3, S_2, S_3, and S_4.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import random


def verify_case6a() -> int:
    def test_one(a_top: int, b_top: int, c_top: int) -> None:
        eps = Fraction(1, 5 * (a_top + b_top + c_top + 1))

        def u_val(y: int, z: int) -> int:
            return a_top + (b_top - a_top) * z + (c_top - b_top) * y

        def in_poly(x: int, y: int, z: int) -> bool:
            u = u_val(y, z)
            return (
                y - eps * (x - u) >= 0
                and (z - y) - eps * (x - u) >= 0
                and z <= 1
                and x >= 0
            )

        x_set = (
            {(x, 0, 0) for x in range(a_top + 1)}
            | {(x, 0, 1) for x in range(b_top + 1)}
            | {(x, 1, 1) for x in range(c_top + 1)}
        )
        for pt in x_set:
            assert in_poly(*pt), f"Case 6a missing point {pt} for {(a_top, b_top, c_top)}"
        mx = max(a_top, b_top, c_top) + 4
        for x in range(-3, mx + 1):
            for y in range(-3, 5):
                for z in range(-3, 5):
                    if (x, y, z) not in x_set:
                        assert not in_poly(x, y, z), f"Case 6a leak {(x, y, z)} for {(a_top, b_top, c_top)}"

    triples = [
        (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (2, 0, 3),
        (0, 5, 2), (5, 1, 0), (3, 7, 2), (10, 0, 10), (0, 12, 1), (15, 2, 9),
    ]
    rng = random.Random(42)
    for _ in range(60):
        triples.append((rng.randint(0, 12), rng.randint(0, 12), rng.randint(0, 12)))
    for a_top, b_top, c_top in triples:
        test_one(a_top, b_top, c_top)
    return len(triples)


def verify_interior_row() -> int:
    checked = 0
    for h in range(2, 16):
        for a in range(-6, 7):
            for b in range(-18, 19):
                q, r = divmod(b - a, h)
                if r == 0:
                    w1, w2, w3 = Fraction(h - 1, h), Fraction(0), Fraction(1, h)
                    target = (a + q, 1)
                else:
                    w1, w2, w3 = Fraction(r - 1, h), Fraction(h - r, h), Fraction(1, h)
                    target = (a + q + 1, 1)
                assert w1 >= 0 and w2 >= 0 and w3 >= 0 and w1 + w2 + w3 == 1
                assert w1 * a + w2 * (a + 1) + w3 * b == target[0]
                assert w3 * h == target[1]
                checked += 1
    return checked


def xab_points(a: int, b: int) -> set[tuple[int, int, int]]:
    return {(1, 0, 0), (0, 1, 0), (1, 1, 0)} | {(0, 0, k) for k in range(a, b + 1)}


def xab_facets_pos(a: int, b: int) -> list[tuple[Fraction, Fraction, Fraction, Fraction]]:
    assert a <= b and b > 0
    if a == 0:
        return [
            (Fraction(1), Fraction(1), Fraction(2, b), Fraction(2)),
            (Fraction(-3), Fraction(1), Fraction(1, b), Fraction(1)),
            (Fraction(1), Fraction(-3), Fraction(1, b), Fraction(1)),
            (Fraction(0), Fraction(0), Fraction(-1), Fraction(0)),
        ]
    if a == b:
        return [
            (Fraction(0), Fraction(0), Fraction(-1), Fraction(0)),
            (Fraction(a), Fraction(0), Fraction(1), Fraction(a)),
            (Fraction(0), Fraction(a), Fraction(1), Fraction(a)),
            (Fraction(-a), Fraction(-a), Fraction(-1), Fraction(-a)),
        ]
    if a > 0:
        s = Fraction(b - a, 2 * (a + b))
        t = (s * a) / ((1 + s) * b - a)
        c = (2 * (s + t)) / ((1 + s) * b)
        return [
            (Fraction(1), Fraction(0), Fraction(1, b), Fraction(1)),
            (Fraction(0), Fraction(1), Fraction(1, b), Fraction(1)),
            (Fraction(-1), Fraction(-1), -c, -2 * t),
            (Fraction(0), Fraction(0), Fraction(-1), Fraction(0)),
        ]
    d_span = b - a
    eps = Fraction(1, 4 * d_span * d_span + 8)
    return [
        (Fraction(1), -eps, Fraction(1, b), Fraction(1)),
        (Fraction(-1), eps, Fraction(eps, b), eps),
        (-eps, Fraction(1), Fraction(1, a), Fraction(1)),
        (eps, Fraction(-1), Fraction(eps, a), eps),
    ]


def verify_xab() -> int:
    pairs = []
    for a in range(-6, 7):
        for b in range(a, 8):
            if (a, b) != (0, 0):
                pairs.append((a, b))
    for a, b in pairs:
        pts = xab_points(a, b)
        if b > 0:
            facets = xab_facets_pos(a, b)
        else:
            facets = [(c1, c2, -c3, rhs) for (c1, c2, c3, rhs) in xab_facets_pos(-b, -a)]
        for p in pts:
            for c1, c2, c3, rhs in facets:
                assert c1 * p[0] + c2 * p[1] + c3 * p[2] <= rhs, f"Xab violation at {(a, b)}, {p}"
        z_lo = min(0, a) - 3
        z_hi = max(0, b) + 3
        for x in range(-3, 4):
            for y in range(-3, 4):
                for z in range(z_lo, z_hi + 1):
                    if (x, y, z) not in pts:
                        inside = all(c1 * x + c2 * y + c3 * z <= rhs for c1, c2, c3, rhs in facets)
                        assert not inside, f"Xab leak at {(a, b)}, {(x, y, z)}"
    return len(pairs)


def det3(u: tuple[int, int, int], v: tuple[int, int, int], w: tuple[int, int, int]) -> int:
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def segment_meets_tetra(
    y1: tuple[int, int, int],
    y2: tuple[int, int, int],
    tet: tuple[tuple[int, int, int], ...],
) -> bool:
    v0, v1, v2, v3 = tet
    e1 = (v1[0] - v0[0], v1[1] - v0[1], v1[2] - v0[2])
    e2 = (v2[0] - v0[0], v2[1] - v0[1], v2[2] - v0[2])
    e3 = (v3[0] - v0[0], v3[1] - v0[1], v3[2] - v0[2])
    d = det3(e1, e2, e3)
    if d == 0:
        return False
    p0 = (y1[0] - v0[0], y1[1] - v0[1], y1[2] - v0[2])
    dy = (y2[0] - y1[0], y2[1] - y1[1], y2[2] - y1[2])
    # Barycentric coords of y1 + t*dy are l_i(t) = a_i + b_i * t >= 0 (i=1,2,3) and l_1+l_2+l_3 <= 1
    a1, b1 = Fraction(det3(p0, e2, e3), d), Fraction(det3(dy, e2, e3), d)
    a2, b2 = Fraction(det3(e1, p0, e3), d), Fraction(det3(e1, dy, e3), d)
    a3, b3 = Fraction(det3(e1, e2, p0), d), Fraction(det3(e1, e2, dy), d)
    a0, b0 = 1 - (a1 + a2 + a3), -(b1 + b2 + b3)
    lo, hi = Fraction(0), Fraction(1)
    for ai, bi in ((a0, b0), (a1, b1), (a2, b2), (a3, b3)):
        if bi == 0:
            if ai < 0:
                return False
        elif bi > 0:
            lo = max(lo, -ai / bi)
        else:
            hi = min(hi, -ai / bi)
        if lo > hi:
            return False
    return True


def is_three_colorable(n_verts: int, adj: list[list[int]]) -> bool:
    colors = [-1] * n_verts

    def solve() -> bool:
        best_v = -1
        best_sat = -1
        best_deg = -1
        best_avail: list[int] = []
        for v in range(n_verts):
            if colors[v] != -1:
                continue
            used = {colors[u] for u in adj[v] if colors[u] != -1}
            if len(used) == 3:
                return False
            if len(used) > best_sat or (len(used) == best_sat and len(adj[v]) > best_deg):
                best_sat = len(used)
                best_deg = len(adj[v])
                best_v = v
                best_avail = [c for c in (0, 1, 2) if c not in used]
        if best_v == -1:
            return True
        for c in best_avail:
            colors[best_v] = c
            if solve():
                return True
            colors[best_v] = -1
        return False

    for u in range(n_verts):
        if adj[u]:
            colors[u] = 0
            colors[adj[u][0]] = 1
            break
    return solve()


def verify_prop9_representatives() -> dict[str, int]:
    t3 = [
        (x1, x2, x3)
        for x1 in range(-3, 2)
        for x2 in range(-3, 2)
        for x3 in range(-3, 2)
        if x1 <= 1 and x2 <= 1 and x3 <= 1 and x1 + x2 + x3 >= 0
    ]
    assert len(t3) == 20
    s1 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    reps = {
        "Delta_3": s1,
        "S_2": s1 + [(-1, 0, 1)],
        "S_3": s1 + [(-1, 0, 1), (-1, 1, 0)],
        "S_4": s1 + [(-1, 0, 1), (0, -1, 1)],
    }
    counts: dict[str, int] = {}
    for name, x_pts in reps.items():
        x_set = set(x_pts)
        tets = [tet for tet in itertools.combinations(x_pts, 4) if det3(
            (tet[1][0] - tet[0][0], tet[1][1] - tet[0][1], tet[1][2] - tet[0][2]),
            (tet[2][0] - tet[0][0], tet[2][1] - tet[0][1], tet[2][2] - tet[0][2]),
            (tet[3][0] - tet[0][0], tet[3][1] - tet[0][1], tet[3][2] - tet[0][2]),
        ) != 0]
        cands = [
            (x, y, z)
            for x in range(-2, 3)
            for y in range(-2, 3)
            for z in range(-2, 3)
            if (x, y, z) not in x_set
        ]
        adj_map: dict[tuple[int, int, int], set[tuple[int, int, int]]] = {p: set() for p in cands}
        for i in range(len(cands)):
            for j in range(i + 1, len(cands)):
                if any(segment_meets_tetra(cands[i], cands[j], tet) for tet in tets):
                    adj_map[cands[i]].add(cands[j])
                    adj_map[cands[j]].add(cands[i])
        active = set(cands)
        changed = True
        while changed:
            changed = False
            for p in list(active):
                if len(adj_map[p] & active) < 3:
                    active.remove(p)
                    changed = True
        verts = sorted(active)
        idx = {p: i for i, p in enumerate(verts)}
        adj = [[idx[q] for q in sorted(adj_map[p] & active)] for p in verts]
        assert not is_three_colorable(len(verts), adj), f"{name} unexpectedly 3-colorable"
        counts[name] = len(verts)
    return counts


def main() -> None:
    n6a = verify_case6a()
    nrow = verify_interior_row()
    nxab = verify_xab()
    p9 = verify_prop9_representatives()
    print(f"PASS Case6a={n6a} InteriorRow={nrow} Xab={nxab} Prop9_3core={p9}")


if __name__ == "__main__":
    main()
