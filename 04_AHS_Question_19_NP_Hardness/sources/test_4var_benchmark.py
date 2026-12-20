"""
Comprehensive 3D benchmark using ALL 7 universal K=12 tiles simultaneously
(BLANK, STRAIGHT, TURN, CLAUSE_3, CLAUSE_2_OPP, VARIABLE_A, VARIABLE_B)
on a Planar 2P1N-SAT instance with both 2-clauses and 3-clauses!

Formula (3 variables x1, x2, x3 — every variable 2 pos + 1 neg, 100% planar):
  UNSAT:
    C1 = (x1 v x1)           [forces x1 = T]
    C2 = (x2 v x2)           [forces x2 = T]
    C3 = (x3 v x3)           [forces x3 = T]
    C4 = (-x1 v -x2 v -x3)   [3-clause! forces at least one FALSE -> UNSAT!!]
  SAT (flip x3's polarity on C4 by swapping x3's negative/positive ports!):
    C1 = (x1 v x1)           [forces x1 = T]
    C2 = (x2 v x2)           [forces x2 = T]
    C3 = (x3 v -x3)          [tautology]
    C4 = (-x1 v -x2 v x3)    [3-clause! SAT by x1=T, x2=T, x3=T!!]

Uses: BLANK, STRAIGHT, TURN, CLAUSE_3, CLAUSE_2_OPP, VARIABLE_A, VARIABLE_B ALL AT ONCE!
"""
import json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

from pathlib import Path
with open(Path(__file__).resolve().parent / 'verified_tiles_k12.json', encoding='utf-8') as fp:
    LIB = json.load(fp)

K = LIB['K']
C_CONST = LIB['C_const']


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


def poly_pts_exact(poly):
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
    return pts


def run_3var_test():
    # Layout on inner grid x in 0..8, y in 0..3:
    #   x1 at (1, 2): VARIABLE_B(rot=1, fy=False) -> L(+), R(+), B(-)
    #   x2 at (4, 2): VARIABLE_B(rot=1, fy=False) -> L(+), R(+), B(-)
    #   x3 at (7, 2): VARIABLE_B(rot=1, fy=False) -> L(+), R(+), B(-)  [UNSAT]
    #                 or VARIABLE_A(rot=1, fy=False) -> L(+), R(-), B(+) [SAT!]
    #   Top loops for C1=(x1 v x1), C2=(x2 v x2), C3=(x3 v x3 or x3 v -x3):
    #     For each center cx in {1, 4, 7}:
    #       (cx-1, 2): TURN(T,R) = (3, False)
    #       (cx-1, 3): TURN(B,R) = (1, True)
    #       (cx,   3): CLAUSE_2_OPP(L,R) = (0, False)
    #       (cx+1, 3): TURN(B,L) = (1, False)
    #       (cx+1, 2): TURN(T,L) = (3, True)
    #   Bottom 3-clause C4 at (4, 0) = CLAUSE_3(rot=2, fy=False)?
    #     Wait: CLAUSE_3(rot=0) has ports L, B, R. We want ports L, T, R!
    #     CLAUSE_3(rot=0, flip_y=True) has ports L, T, R!
    #   Connect B of x1=(1,2), B of x2=(4,2), B of x3=(7,2) to C4 at (4,0):
    #     x1 B -> (1,1) STRAIGHT_V(1, False) -> (1,0) TURN(T,R)(3,False) -> (2,0) STRAIGHT_H -> (3,0) STRAIGHT_H -> (4,0) C4 L
    #       arm length = 5 + 4*12 + 5 = 58 (L = 29)
    #     x2 B -> (4,1) STRAIGHT_V(1, False) -> (4,0) C4 T
    #       arm length = 5 + 1*12 + 5 = 22 (L = 11)
    #     x3 B -> (7,1) STRAIGHT_V(1, False) -> (7,0) TURN(T,L)(3,True) -> (6,0) STRAIGHT_H -> (5,0) STRAIGHT_H -> (4,0) C4 R
    #       arm length = 5 + 4*12 + 5 = 58 (L = 29)
    #   Each top loop arm has length 5 + 2*12 + 5 = 34 (L = 17), 6 such arms -> 6*17 = 102
    #   Total target non-moat = 4*3 + (102 + 29 + 11 + 29) = 12 + 171 = 183!
    base_grid = {
        # C4 = CLAUSE_3 (L, T, R)
        (4, 0): ('CLAUSE_3', 0, True),
        (1, 1): ('STRAIGHT', 1, False), (1, 0): ('TURN', 3, False),
        (2, 0): ('STRAIGHT', 0, False), (3, 0): ('STRAIGHT', 0, False),
        (4, 1): ('STRAIGHT', 1, False),
        (7, 1): ('STRAIGHT', 1, False), (7, 0): ('TURN', 3, True),
        (6, 0): ('STRAIGHT', 0, False), (5, 0): ('STRAIGHT', 0, False),
    }
    for cx in (1, 4, 7):
        base_grid[(cx - 1, 2)] = ('TURN', 3, False)
        base_grid[(cx - 1, 3)] = ('TURN', 1, True)
        base_grid[(cx, 3)] = ('CLAUSE_2_OPP', 0, False)
        base_grid[(cx + 1, 3)] = ('TURN', 1, False)
        base_grid[(cx + 1, 2)] = ('TURN', 3, True)
        base_grid[(cx, 2)] = ('VARIABLE_B', 1, False)

    for label, x3_tile, expect_sat in [
        ("3-VAR ALL-7-TILES UNSAT: (x1) & (x2) & (x3) & (-x1 v -x2 v -x3)", ('VARIABLE_B', 1, False), False),
        ("3-VAR ALL-7-TILES SAT:   (x1) & (x2) & (x3 v -x3) & (-x1 v -x2 v x3)", ('VARIABLE_A', 1, False), True),
    ]:
        gspec = dict(base_grid)
        gspec[(7, 2)] = x3_tile
        W, H = 11, 6
        L1, L2 = W * K, H * K
        gdelta = {}
        gpolys = []
        used_types = set()
        for gx in range(W):
            for gy in range(H):
                tname, rot, fy = gspec.get((gx - 1, gy - 1), ('BLANK', 0, False))
                used_types.add(tname)
                td, tps = get_tile(tname, rot, fy)
                ox, oy = gx * K, gy * K
                for x in range(K + 1):
                    for y in range(K + 1):
                        gp = (ox + x, oy + y)
                        if gp in gdelta:
                            assert gdelta[gp] == td[x][y], f"Boundary mismatch at {gp}"
                        else:
                            gdelta[gp] = td[x][y]
                for p in tps:
                    gpolys.append([(ox + x, oy + y) for (x, y) in p])
        pt_cnt = {p: 0 for p in gdelta}
        flist = []
        for gpoly in gpolys:
            pts = poly_pts_exact(gpoly)
            for p in pts:
                pt_cnt[p] += 1
            flist.append(pts)
        forced, non_forced = [], []
        mcov = set()
        for idx, pts in enumerate(flist):
            if any(0 < x < L1 and 0 < y < L2 and pt_cnt[(x, y)] == 1 for (x, y) in pts):
                forced.append(idx); mcov.update(pts)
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
        target = 183
        print(f"[{label}]")
        print(f"  tiles_used={sorted(used_types)}, grid={W}x{H} ({L1+1}x{L2+1} pts)")
        print(f"  B={len(forced)}, target={target}, MILP_opt={opt}, exact rc(X)=rc_Q(X)={5 + len(forced) + opt}")
        if expect_sat:
            assert opt == target
        else:
            assert opt > target
    print("\n3-VARIABLE ALL-7-TILES SAT & UNSAT BENCHMARK PASSED 100%!!")


if __name__ == "__main__":
    run_3var_test()
