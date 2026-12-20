"""verify_q21.py — exact checks of the three finite facts used in the d=3 counterexample to
Question 21 of Averkov–Hojny–Schymura (Math. Program. 2022, arXiv 2105.12509).

phi(x,y) = 20 x^2 - 18 x y + 20 y^2 + psi(x mod 4, y mod 4)  with psi below.
T = periodic unimodular triangulation: T0 (diagonal direction (1,1)) with a K4 block inserted
    at the centres (1,1) + 4Z^2 (see k4sparse.py for the construction).

Facts checked (all in exact rational arithmetic):
 (A) T is a triangulation (unimodular, 32 triangles per 4x4 period, edges in exactly 2
     triangles) and phi is strictly locally convex across every edge of T; hence the lower
     convex envelope phihat of the lifted lattice is the PL interpolation of phi on T and
     every lattice point is a vertex.  As an independent check the lower facets anchored in
     one period are recomputed by brute force from the lifted points.
 (B) For every 4-set S of lattice points of diameter < 3.6 there is a probability vector mu on
     S with  sum mu_w phi(w) - phihat(sum mu_w w) >= 1.  Hence no 4 lattice points lie strictly
     within vertical distance 1 above a common affine minorant of phi, i.e. |P(s)| <= 3.
 (C) Z^2 is partitioned (periodically) into the translates of one K4 block and four triangles
     of T; each part is a clique of T's edge graph.
"""
import itertools
from fractions import Fraction as Fr

P = 4
PSI = {(0, 0): 0, (0, 1): 15, (0, 2): 20, (0, 3): 20,
       (1, 0): 15, (1, 1): 20, (1, 2): 10, (1, 3): 20,
       (2, 0): 20, (2, 1): 10, (2, 2): 20, (2, 3): 20,
       (3, 0): 20, (3, 1): 20, (3, 2): 20, (3, 3): 20}

def phi(w):
    x, y = w
    return 20*x*x - 18*x*y + 20*y*y + PSI[(x % P, y % P)]

def area2(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def triangles(lo, hi):
    cs = {(1 + 4*i, 1 + 4*j) for i in range(lo//4 - 2, hi//4 + 3) for j in range(lo//4 - 2, hi//4 + 3)}
    star, new = set(), []
    for (x, y) in cs:
        hexv = [(x-1, y-1), (x, y-1), (x+1, y), (x+1, y+1), (x, y+1), (x-1, y)]
        for k in range(6):
            star.add(frozenset(((x, y), hexv[k], hexv[(k+1) % 6])))
        a, b, d, c = (x-1, y-1), (x+1, y), (x, y+1), (x, y)
        new += [(a, b, c), (b, d, c), (d, a, c), (a, (x, y-1), b), (b, (x+1, y+1), d), (d, (x-1, y), a)]
    tris = []
    for x in range(lo, hi):
        for y in range(lo, hi):
            for t in (((x, y), (x+1, y), (x+1, y+1)), ((x, y), (x+1, y+1), (x, y+1))):
                if frozenset(t) not in star:
                    tris.append(t)
    tris += [t for t in new if all(lo - 3 <= v[0] <= hi + 3 and lo - 3 <= v[1] <= hi + 3 for v in t)]
    return tris

TRIS = triangles(-12, 16)
BYV = {}
for t in TRIS:
    for v in t:
        BYV.setdefault(v, []).append(t)

def check_A():
    for t in TRIS:
        assert abs(area2(*t)) == 1
    anch = [t for t in TRIS if all(0 <= v < P for v in min(t))]
    assert len(anch) == 2*P*P, len(anch)
    ed = {}
    for t in TRIS:
        for k in range(3):
            e = frozenset((t[k], t[(k+1) % 3]))
            ed.setdefault(e, []).append(t[(k+2) % 3])
    mmin = None; nchk = 0
    for e, opp in ed.items():
        u, v = sorted(e)
        if not (0 <= u[0] < P and 0 <= u[1] < P): continue
        assert len(opp) == 2, (e, opp)
        p, r = opp
        assert area2(u, v, p) * area2(u, v, r) < 0, ("same side", e, opp)   # triangles on opposite sides
        D = area2(u, v, p)
        lu = Fr(area2(r, v, p), D); lv = Fr(area2(u, r, p), D); lp = 1 - lu - lv
        mar = phi(r) - (lu*phi(u) + lv*phi(v) + lp*phi(p))
        assert mar > 0, (e, mar)
        mmin = mar if mmin is None or mar < mmin else mmin; nchk += 1
    # coverage: generic rational points of one period lie in exactly one triangle
    for i in range(52):
        for j in range(68):
            q_ = (Fr(i, 13), Fr(j, 17))
            cnt = 0
            for t in TRIS:
                a, b, c = t
                s1 = (b[0]-a[0])*(q_[1]-a[1]) - (b[1]-a[1])*(q_[0]-a[0])
                s2 = (c[0]-b[0])*(q_[1]-b[1]) - (c[1]-b[1])*(q_[0]-b[0])
                s3 = (a[0]-c[0])*(q_[1]-c[1]) - (a[1]-c[1])*(q_[0]-c[0])
                if (s1 > 0 and s2 > 0 and s3 > 0) or (s1 < 0 and s2 < 0 and s3 < 0):
                    cnt += 1
                elif s1 == 0 or s2 == 0 or s3 == 0:
                    cnt = -10**6   # on an edge: skip this sample
            assert cnt == 1 or cnt < 0, (q_, cnt)
    # independent brute-force lower hull: facets with lexicographic-min vertex in [0,4)^2
    pts = [(x, y) for x in range(-8, 13) for y in range(-8, 13)]
    near = [(x, y) for x in range(-2, 7) for y in range(-2, 7)]
    found = set()
    for a in [(x, y) for x in range(P) for y in range(P)]:
        for b, c in itertools.combinations(near, 2):
            if not (a < b and a < c): continue
            D = area2(a, b, c)
            if D == 0: continue
            ok = True
            for w in pts:
                if w in (a, b, c): continue
                lb = Fr(area2(w, b, c), D); lc_ = Fr(area2(a, w, c), D); la = 1 - lb - lc_
                # plane value at w through lifted a,b,c
                pv = lb*phi(a) + lc_*phi(b) + la*phi(c)
                # careful with roles: barycentric of w wrt (a,b,c) is (area(w,b,c), area(a,w,c), area(a,b,w))/D
                pv = Fr(area2(w, b, c), D)*phi(a) + Fr(area2(a, w, c), D)*phi(b) + Fr(area2(a, b, w), D)*phi(c)
                if phi(w) <= pv:
                    ok = False; break
            if ok:
                found.add(frozenset((a, b, c)))
    tset = {frozenset(t) for t in anch}
    assert found == tset, (len(found), len(tset), found ^ tset)
    return nchk, mmin, len(found)

def locate(p):
    """exact phihat(p) for a rational point p (PL interpolation on T)."""
    cand = set()
    fx, fy = int(p[0]) if p[0] >= 0 else int(p[0]) - 1, int(p[1]) if p[1] >= 0 else int(p[1]) - 1
    for dx in range(-2, 3):
        for dy in range(-2, 3):
            for t in BYV.get((fx + dx, fy + dy), []):
                cand.add(t)
    for t in cand:
        a, b, c = t
        D = area2(a, b, c)
        l1 = Fr(area2(p, b, c), D) if False else None
        # barycentric coordinates with rational p
        def A2(u, v, w):
            return (v[0]-u[0])*(w[1]-u[1]) - (v[1]-u[1])*(w[0]-u[0])
        la = A2(p, b, c) / Fr(D); lb = A2(a, p, c) / Fr(D); lc = A2(a, b, p) / Fr(D)
        if la >= 0 and lb >= 0 and lc >= 0:
            return la*phi(a) + lb*phi(b) + lc*phi(c)
    raise RuntimeError(p)

def check_B():
    base = [(x, y) for x in range(P) for y in range(P)]
    ball = [(dx, dy) for dx in range(-4, 5) for dy in range(-4, 5) if dx*dx + dy*dy < 3.6**2]
    nsets = 0; worst = None
    for a in base:
        others = sorted({(a[0]+dx, a[1]+dy) for dx, dy in ball if (a[0]+dx, a[1]+dy) > a})
        for b, c, d in itertools.combinations(others, 3):
            S = (a, b, c, d)
            if any((u[0]-v[0])**2 + (u[1]-v[1])**2 >= 3.6**2 for u, v in itertools.combinations(S, 2)):
                continue
            nsets += 1
            best = None
            for k in (2, 3, 4):
                for sub in itertools.combinations(S, k):
                    bx = Fr(sum(w[0] for w in sub), k); by = Fr(sum(w[1] for w in sub), k)
                    h = Fr(sum(phi(w) for w in sub), k) - locate((bx, by))
                    if best is None or h > best[0]:
                        best = (h, sub)
                    if h >= 1: break
                if best[0] >= 1: break
            if best[0] < 1:
                # try weighted pairs (1/3,2/3) and (1/4,3/4) as extra witnesses
                for u, v in itertools.permutations(S, 2):
                    for wu in (Fr(1, 3), Fr(1, 4), Fr(2, 5)):
                        bx = wu*u[0] + (1-wu)*v[0]; by = wu*u[1] + (1-wu)*v[1]
                        h = wu*phi(u) + (1-wu)*phi(v) - locate((bx, by))
                        if h > best[0]: best = (h, (u, v, wu))
                if best[0] < 1:
                    raise AssertionError(("no witness", S, best))
            if worst is None or best[0] < worst[0]:
                worst = (best[0], S, best[1])
    return nsets, worst

def check_C():
    blocks = [((0, 0), (2, 1), (1, 2), (1, 1))]
    tri_parts = [((-1, 0), (-1, 1), (0, 1)), ((0, 2), (0, 3), (-1, 2)), ((1, 0), (1, -1), (2, 0)), ((2, 2), (2, 3), (3, 3))]
    tset = {frozenset(t) for t in TRIS}
    edges = set()
    for t in TRIS:
        for u, v in itertools.combinations(t, 2):
            edges.add(frozenset((u, v)))
    for t in tri_parts:
        assert frozenset(t) in tset, t
    for blk in blocks:
        for u, v in itertools.combinations(blk, 2):
            assert frozenset((u, v)) in edges, (u, v)
    res = [(w[0] % P, w[1] % P) for part in blocks + tri_parts for w in part]
    assert sorted(res) == sorted((x, y) for x in range(P) for y in range(P)), sorted(res)
    return len(blocks) + len(tri_parts)

if __name__ == "__main__":
    print("(A) edges checked, min margin, lower facets per period:", check_A(), flush=True)
    print("(C) parts per period (16 points):", check_C(), flush=True)
    print("(B) 4-sets checked, smallest witness value:", check_B(), flush=True)
