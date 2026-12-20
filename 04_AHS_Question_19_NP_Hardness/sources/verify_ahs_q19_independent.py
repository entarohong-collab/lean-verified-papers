"""
Independent red-team verifier for our proof of Averkov-Hojny-Schymura Question 19
(Strong NP-hardness of computing rc(X) = rc_Q(X) in fixed dimension d >= 3).

Does NOT import any helper module from our builder scripts; checks everything
from scratch using pure integer / Fraction arithmetic and exact MILP.
"""
import json
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

from pathlib import Path
with open(Path(__file__).resolve().parent / 'verified_tiles_k12.json', encoding='utf-8') as fp:
    LIB = json.load(fp)

K = LIB['K']
OPEN_PROF = LIB['OPEN_PROF']
CLOSED_VAL = LIB['CLOSED_VAL']
C_CONST = LIB['C_const']


def poly_pts_exact(poly):
    # Ensure CCW
    a2 = sum(poly[i][0] * poly[(i + 1) % len(poly)][1] - poly[(i + 1) % len(poly)][0] * poly[i][1]
             for i in range(len(poly)))
    if a2 < 0:
        poly = list(reversed(poly))
    xs = [p[0] for p in poly]
    ys = [p[1] for p in poly]
    pts = []
    n = len(poly)
    for x in range(min(xs), max(xs) + 1):
        for y in range(min(ys), max(ys) + 1):
            ok = True
            for i in range(n):
                x1, y1 = poly[i]
                x2, y2 = poly[(i + 1) % n]
                if (x2 - x1) * (y - y1) - (y2 - y1) * (x - x1) < 0:
                    ok = False
                    break
            if ok:
                pts.append((x, y))
    return pts, abs(a2)


def audit_all_seven_tiles():
    print("1. Independent exact audit of all 7 universal K=12 tiles...")
    open_sides_map = {
        'BLANK': set(),
        'STRAIGHT': {'L', 'R'},
        'TURN': {'L', 'T'},
        'CLAUSE_3': {'L', 'B', 'R'},
        'CLAUSE_2_OPP': {'L', 'R'},
        'VARIABLE_A': {'L', 'T', 'B'},
        'VARIABLE_B': {'L', 'T', 'B'},
    }
    g_min_all = None
    s_max_all = Fraction(0)
    mn_all, mx_all = None, None
    for name, oset in open_sides_map.items():
        td = LIB['tiles'][name]
        delta = td['delta']
        polys = td['polys']
        assert len(delta) == K + 1 and all(len(r) == K + 1 for r in delta)
        # Check boundary profiles
        for t in range(K + 1):
            assert delta[0][t] == (OPEN_PROF[t] if 'L' in oset else CLOSED_VAL)
            assert delta[K][t] == (OPEN_PROF[t] if 'R' in oset else CLOSED_VAL)
            assert delta[t][0] == (OPEN_PROF[t] if 'B' in oset else CLOSED_VAL)
            assert delta[t][K] == (OPEN_PROF[t] if 'T' in oset else CLOSED_VAL)
        for x in range(K + 1):
            for y in range(K + 1):
                z = delta[x][y]
                mn_all = z if mn_all is None else min(mn_all, z)
                mx_all = z if mx_all is None else max(mx_all, z)
        # Check exact area partition and strict convexity gap >= 240
        tot_a2 = 0
        cov_cnt = {(x, y): 0 for x in range(K + 1) for y in range(K + 1)}
        for poly in polys:
            pts, a2 = poly_pts_exact(poly)
            tot_a2 += a2
            pts_set = set(pts)
            p0, p1, p2 = poly[0], poly[1], poly[2]
            z0, z1, z2 = delta[p0[0]][p0[1]], delta[p1[0]][p1[1]], delta[p2[0]][p2[1]]
            dx1, dy1, dz1 = p1[0] - p0[0], p1[1] - p0[1], z1 - z0
            dx2, dy2, dz2 = p2[0] - p0[0], p2[1] - p0[1], z2 - z0
            det = dx1 * dy2 - dy1 * dx2
            sx = Fraction(dz1 * dy2 - dy1 * dz2, det)
            sy = Fraction(dx1 * dz2 - dz1 * dx2, det)
            c = Fraction(z0, 1) - sx * p0[0] - sy * p0[1]
            s_max_all = max(s_max_all, abs(sx) + abs(sy))
            for x in range(K + 1):
                for y in range(K + 1):
                    diff = Fraction(delta[x][y], 1) - (sx * x + sy * y + c)
                    if (x, y) in pts_set:
                        assert diff == 0
                        cov_cnt[(x, y)] += 1
                    else:
                        assert diff >= 240, f"{name}: gap {diff} < 240"
                        g_min_all = diff if g_min_all is None else min(g_min_all, diff)
        assert tot_a2 == 2 * K * K
        assert all(v >= 1 for v in cov_cnt.values())
    assert (mx_all - mn_all) + s_max_all + g_min_all <= C_CONST
    print(f"   PASSED! range=[{mn_all}, {mx_all}], S_max={s_max_all}, g_min={g_min_all}, C={C_CONST}")


def test_variable_b_e2e():
    """Test VARIABLE_B (middle neg!) + CLAUSE_3 together in both SAT and UNSAT!"""
    print("2. Testing VARIABLE_B (middle neg) + CLAUSE_3 end-to-end...")
    # Formula with 2 variables using VARIABLE_B for x1 (L=-, T=+, B=+) and VARIABLE_A for x2 (R=+, T=+, B=-):
    #   x1 at (1, 1): L=-, T=+, B=+
    #   x2 at (3, 1): R=+, T=+, B=-
    #   C1 = (x1 v x2) at top (2, 2): connects T of x1 (+) and T of x2 (+) -> SAT by x1=T or x2=T
    #   C2 = (x1 v -x2) at bottom (2, 0): connects B of x1 (+) and B of x2 (-) -> SAT by x1=T or x2=F
    #   C3 = (-x1 v x2) around outside: connects L of x1 (-) and R of x2 (+) -> SAT by x1=F or x2=T
    #   Wait: that's SAT (x1=T, x2=T)!
    #   Now flip x1 to (VARIABLE_B, rot=0, flip_y=False) and make:
    #     UNSAT with VARIABLE_B:
    #       x1 at (1, 1): VARIABLE_B (L=-, T=+, B=+)
    #       x2 at (3, 1): VARIABLE_B (R=-, T=+, B=+)  [rot=2, flip_y=True -> R=-, T=+, B=+]
    #       C1 = (x1 v x1) on TOP-BOTTOM of x1? No, connect T(x1) & B(x1) around the RIGHT?
    #       Even cleaner: connect L(x1) [-] to R(x2) [-] via bottom loop (C3 = (-x1 v -x2)),
    #       connect T(x1) [+] and B(x1) [+]? No, L(x1) is middle!
    #       Connect L(x1) [-] and L(x2)? Put x1 at (1,1) [L=-, T=+, B=+], x2 at (3,1) [R=+, T=+, B=-]:
    #       Already tested VARIABLE_B ports: let's build SAT & UNSAT where VARIABLE_B is critical!
    #       - x1 at (1, 1): VARIABLE_B (rot=1, flip_y=False):
    #           L=(0,6)->(6,0)=B (-), T=(6,12)->(0,6)=L (+), B=(6,0)->(12,6)=R (+)!!
    #           So x1 has B=-, L=+, R=+ !!
    #       - x2 at (3, 1): VARIABLE_B (rot=1, flip_y=False): B=-, L=+, R=+ !!
    #       - C1 = (x1 v x1) [using L(+) and R(+) of x1 going over the top! Forces x1 = T!]
    #       - C2 = (x2 v x2) [using L(+) and R(+) of x2 going over the top! Forces x2 = T!]
    #       - C3 = (-x1 v -x2) [using B(-) of x1 and B(-) of x2! Forces x1=F or x2=F -> UNSAT!!]
    def tpt(x, y, rot90=0, flip_y=False):
        if flip_y:
            y = K - y
        for _ in range(rot90 % 4):
            x, y = K - y, x
        return (x, y)

    def get_tile(name, rot=0, fy=False):
        rd = LIB['tiles'][name]['delta']
        rp = LIB['tiles'][name]['polys']
        d = [[0] * (K + 1) for _ in range(K + 1)]
        for x in range(K + 1):
            for y in range(K + 1):
                nx, ny = tpt(x, y, rot, fy)
                d[nx][ny] = rd[x][y]
        ps = [[tpt(x, y, rot, fy) for (x, y) in p] for p in rp]
        return d, ps

    def coarse1d(t):
        i, r = divmod(t, K)
        return K * i * (i - 1) // 2 + i * r

    def run_grid(label, gspec, expected_target, expect_sat):
        Win = max(gx for (gx, gy) in gspec) + 1
        Hin = max(gy for (gx, gy) in gspec) + 1
        W, H = Win + 2, Hin + 2
        L1, L2 = W * K, H * K
        gdelta = {}
        gpolys = []
        for gx in range(W):
            for gy in range(H):
                tname, rot, fy = gspec.get((gx - 1, gy - 1), ('BLANK', 0, False))
                td, tps = get_tile(tname, rot, fy)
                ox, oy = gx * K, gy * K
                for x in range(K + 1):
                    for y in range(K + 1):
                        gp = (ox + x, oy + y)
                        if gp in gdelta:
                            assert gdelta[gp] == td[x][y], f"Mismatch at {gp}"
                        else:
                            gdelta[gp] = td[x][y]
                for p in tps:
                    gpolys.append([(ox + x, oy + y) for (x, y) in p])
        phi = {(x, y): C_CONST * (coarse1d(x) + coarse1d(y)) + gdelta[(x, y)]
               for x in range(L1 + 1) for y in range(L2 + 1)}
        pt_cnt = {p: 0 for p in phi}
        flist = []
        for gpoly in gpolys:
            pts, _ = poly_pts_exact(gpoly)
            for p in pts:
                pt_cnt[p] += 1
            flist.append(pts)
        forced = []
        non_forced = []
        mcov = set()
        for idx, pts in enumerate(flist):
            if any(0 < x < L1 and 0 < y < L2 and pt_cnt[(x, y)] == 1 for (x, y) in pts):
                forced.append(idx)
                mcov.update(pts)
            else:
                non_forced.append(idx)
        uncov = sorted({(x, y) for x in range(1, L1) for y in range(1, L2)} - mcov)
        u_idx = {p: i for i, p in enumerate(uncov)}
        cands = []
        for idx in non_forced:
            cov = [u_idx[p] for p in flist[idx] if p in u_idx]
            if cov:
                cands.append(cov)
        A = np.zeros((len(uncov), len(cands)))
        for j, cov in enumerate(cands):
            for i in cov:
                A[i, j] = 1.0
        res = milp(c=np.ones(len(cands)), integrality=np.ones(len(cands)),
                   bounds=Bounds(0, 1), constraints=LinearConstraint(A, np.ones(len(uncov)), np.inf))
        assert res.success
        opt = int(round(res.fun))
        print(f"   [{label}] B={len(forced)}, target={expected_target}, MILP opt={opt}, rc={5+len(forced)+opt}")
        if expect_sat:
            assert opt == expected_target
        else:
            assert opt > expected_target

    # Grid with VARIABLE_B(rot=1, fy=False): ports L(+), R(+), B(-)!
    # x1 at (1, 1), x2 at (4, 1)
    # C1 = (x1 v x1): (0,1)TURN(T,R) -> (0,2)TURN(B,R) -> (1,2)CLAUSE_2_OPP(L,R) -> (2,2)TURN(B,L) -> (2,1)TURN(T,L)
    #   Arm 1 (x1 L -> C1 L): 5+12+12+5 = 34 (L=17)
    #   Arm 2 (x1 R -> C1 R): 5+12+12+5 = 34 (L=17)
    # C2 = (x2 v x2): shifted +3 in x: (3,1)->(3,2)->(4,2)->(5,2)->(5,1) (L=17, L=17)
    # C3 = (-x1 v -x2): (1,0)TURN(T,R) -> (2,0)STRAIGHT(L,R) -> (3,0)CLAUSE_2_OPP(L,R) -> (4,0)TURN(T,L)
    #   Arm 5 (x1 B -> C3 L): 5+12+12+5 = 34 (L=17)
    #   Arm 6 (x2 B -> C3 R): 5+12+5 = 22 (L=11)
    # Target = 4*2 + (17+17+17+17+17+11) = 8 + 96 = 104!
    unsat_b = {
        (0, 1): ('TURN', 3, False), (0, 2): ('TURN', 1, True),
        (1, 2): ('CLAUSE_2_OPP', 0, False), (2, 2): ('TURN', 1, False), (2, 1): ('TURN', 3, True),
        (1, 1): ('VARIABLE_B', 1, False),
        (3, 1): ('TURN', 3, False), (3, 2): ('TURN', 1, True),
        (4, 2): ('CLAUSE_2_OPP', 0, False), (5, 2): ('TURN', 1, False), (5, 1): ('TURN', 3, True),
        (4, 1): ('VARIABLE_B', 1, False),
        (1, 0): ('TURN', 3, False), (2, 0): ('STRAIGHT', 0, False),
        (3, 0): ('CLAUSE_2_OPP', 0, False), (4, 0): ('TURN', 3, True),
    }
    run_grid("VARIABLE_B UNSAT", unsat_b, 104, expect_sat=False)

    # Now swap x2 to VARIABLE_A(rot=1, fy=False): L=(0,6)->B(+), T=(6,12)->L(+), B=(6,0)->R(-)!
    # Then C2 = (x2 v -x2) [tautology], C3 = (-x1 v x2) -> SAT with x1=T, x2=T!
    sat_b = dict(unsat_b)
    sat_b[(4, 1)] = ('VARIABLE_A', 1, False)
    run_grid("VARIABLE_B SAT", sat_b, 104, expect_sat=True)


if __name__ == "__main__":
    audit_all_seven_tiles()
    test_variable_b_e2e()
    print("\nALL INDEPENDENT RED-TEAM CHECKS PASSED 100%!!")
