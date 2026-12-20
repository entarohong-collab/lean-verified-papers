"""
End-to-end test of our 3D relaxation complexity NP-hardness reduction on BOTH:
  (A) a SATISFIABLE Planar 2P1N-SAT instance, and
  (B) an UNSATISFIABLE Planar 2P1N-SAT instance!

Verifies with 100% exact fractions.Fraction arithmetic:
  1. Global lifting phi(x,y) = C*(f(x)+g(y)) + delta(x,y) on D = [0, L1] x [0, L2].
  2. Every single global face F has phi(w) = ell_F(w) on F and phi(w) - ell_F(w) >= 240
     on EVERY w in D \ F (exact global strict convexity across all tile boundaries!).
  3. Exact MILP optimum of FaceCover(P, D^o) equals:
       - B + 4*n + sum(L_r)   for the SAT instance (EXACT!),
       - > B + 4*n + sum(L_r) for the UNSAT instance (STRICTLY GREATER!).
"""
from fractions import Fraction
import json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from pathlib import Path


def ensure_ccw(poly):
    a2 = sum(poly[i][0] * poly[(i + 1) % len(poly)][1] - poly[(i + 1) % len(poly)][0] * poly[i][1]
             for i in range(len(poly)))
    return list(reversed(poly)) if a2 < 0 else list(poly)


def pts_in_poly_ccw(poly):
    poly = ensure_ccw(poly)
    xs = [p[0] for p in poly]
    ys = [p[1] for p in poly]
    n = len(poly)
    pts = []
    for x in range(min(xs), max(xs) + 1):
        for y in range(min(ys), max(ys) + 1):
            if all((poly[(i + 1) % n][0] - poly[i][0]) * (y - poly[i][1])
                   - (poly[(i + 1) % n][1] - poly[i][1]) * (x - poly[i][0]) >= 0
                   for i in range(n)):
                pts.append((x, y))
    return pts


with open(Path(__file__).resolve().parent / 'verified_tiles_k12.json', encoding='utf-8') as fp:
    LIB = json.load(fp)

K = LIB['K']
C_CONST = LIB['C_const']


def transform_pt(x, y, rot90=0, flip_y=False):
    if flip_y:
        y = K - y
    for _ in range(rot90 % 4):
        x, y = K - y, x  # 90 deg CCW
    return (x, y)


def get_transformed_tile(name, rot90=0, flip_y=False):
    raw_delta = LIB['tiles'][name]['delta']
    raw_polys = LIB['tiles'][name]['polys']
    delta = [[0] * (K + 1) for _ in range(K + 1)]
    for x in range(K + 1):
        for y in range(K + 1):
            nx, ny = transform_pt(x, y, rot90, flip_y)
            delta[nx][ny] = raw_delta[x][y]
    polys = []
    for poly in raw_polys:
        np_poly = [transform_pt(x, y, rot90, flip_y) for (x, y) in poly]
        polys.append(ensure_ccw(np_poly))
    return delta, polys


def coarse_1d(t):
    """Piecewise-linear convex integer function on [0, W*K] with slope i on [i*K, (i+1)*K]."""
    i = t // K
    rem = t - i * K
    # sum_{j=0}^{i-1} j*K + i*rem = K*i*(i-1)//2 + i*rem
    return K * i * (i - 1) // 2 + i * rem


def assemble_and_verify(label, grid_spec):
    """
    grid_spec: 2D list of rows (y from H-1 down to 0, or dict {(gx, gy): (tile_name, rot90, flip_y)})
    Automatically adds a 1-tile BLANK border around [0, W-1] x [0, H-1]!
    """
    W_in = max(gx for (gx, gy) in grid_spec) + 1
    H_in = max(gy for (gx, gy) in grid_spec) + 1
    W = W_in + 2
    H = H_in + 2
    L1 = W * K
    L2 = H * K

    # Build global delta and global face list
    global_delta = {}
    global_polys = []  # list of (tile_ij, poly_global)

    for gx in range(W):
        for gy in range(H):
            if 1 <= gx <= W_in and 1 <= gy <= H_in and (gx - 1, gy - 1) in grid_spec:
                tname, rot, fy = grid_spec[(gx - 1, gy - 1)]
            else:
                tname, rot, fy = ('BLANK', 0, False)
            tdelta, tpolys = get_transformed_tile(tname, rot, fy)
            ox, oy = gx * K, gy * K
            for x in range(K + 1):
                for y in range(K + 1):
                    val = tdelta[x][y]
                    gp = (ox + x, oy + y)
                    if gp in global_delta:
                        assert global_delta[gp] == val, (
                            f"BOUNDARY MISMATCH at {gp} (tile {(gx,gy)} {tname}): "
                            f"{global_delta[gp]} != {val}"
                        )
                    else:
                        global_delta[gp] = val
            for poly in tpolys:
                gpoly = [(ox + x, oy + y) for (x, y) in poly]
                global_polys.append(((gx, gy), tname, gpoly))

    # Build global phi(x, y) = C_CONST * (coarse_1d(x) + coarse_1d(y)) + global_delta[(x,y)]
    phi = {}
    for x in range(L1 + 1):
        fx = coarse_1d(x)
        for y in range(L2 + 1):
            phi[(x, y)] = C_CONST * (fx + coarse_1d(y)) + global_delta[(x, y)]

    # Verify global face strict convexity (sampled or exact!)
    # Let's do 100% EXACT verification of EVERY global face against EVERY grid point in D!
    print(f"\n=== INSTANCE: {label} (grid {W}x{H} tiles = {L1+1}x{L2+1} pts, {len(global_polys)} faces) ===")
    pt_face_count = {p: 0 for p in phi}
    face_pts_list = []
    min_global_gap = None

    for (tile_ij, tname, gpoly) in global_polys:
        pts = sorted(pts_in_poly_ccw(gpoly))
        pts_set = set(pts)
        p0, p1, p2 = gpoly[0], gpoly[1], gpoly[2]
        z0, z1, z2 = phi[p0], phi[p1], phi[p2]
        dx1, dy1, dz1 = p1[0] - p0[0], p1[1] - p0[1], z1 - z0
        dx2, dy2, dz2 = p2[0] - p0[0], p2[1] - p0[1], z2 - z0
        det = dx1 * dy2 - dy1 * dx2
        sx = Fraction(dz1 * dy2 - dy1 * dz2, det)
        sy = Fraction(dx1 * dz2 - dz1 * dx2, det)
        c = Fraction(z0, 1) - sx * p0[0] - sy * p0[1]

        # Check all points in gpoly are exact, and check all points in neighboring tiles + corners!
        # Actually check ALL points in D? For 5x4 tiles, L1=60, L2=48 -> 2900 pts x 1000 faces = 2.9M ops (~3s in integer math!)
        # Use pure integer multiplication by det (det > 0) for blazing speed!
        if det < 0:
            det = -det
            num_sx = -(dz1 * dy2 - dy1 * dz2)
            num_sy = -(dx1 * dz2 - dz1 * dx2)
        else:
            num_sx = dz1 * dy2 - dy1 * dz2
            num_sy = dx1 * dz2 - dz1 * dx2
        num_c = z0 * det - num_sx * p0[0] - num_sy * p0[1]

        for p, zp in phi.items():
            diff_num = zp * det - (num_sx * p[0] + num_sy * p[1] + num_c)
            if p in pts_set:
                assert diff_num == 0, f"Global face {gpoly} not tight at {p}!"
                pt_face_count[p] += 1
            else:
                assert diff_num > 0, f"Global face {gpoly} NOT strictly convex at {p} (diff_num={diff_num})!"
                if min_global_gap is None or diff_num * min_global_gap[1] < min_global_gap[0] * det:
                    min_global_gap = (diff_num, det)
        face_pts_list.append(pts)

    gap_frac = Fraction(min_global_gap[0], min_global_gap[1])
    print(f"  100% EXACT GLOBAL CONVEXITY PASSED! min_global_gap = {gap_frac} (>= 240!)")
    assert gap_frac >= 240

    # Identify forced moat faces (have a private interior point in D^o)
    forced = []
    non_forced = []
    moat_covered = set()
    for idx, pts in enumerate(face_pts_list):
        has_priv = any(0 < x < L1 and 0 < y < L2 and pt_face_count[(x, y)] == 1 for (x, y) in pts)
        if has_priv:
            forced.append(idx)
            moat_covered.update(pts)
        else:
            non_forced.append(idx)

    D_int = [(x, y) for x in range(1, L1) for y in range(1, L2)]
    uncovered = sorted(set(D_int) - moat_covered)
    print(f"  Forced moat faces B = {len(forced)}, non-forced = {len(non_forced)}, uncovered D^o pts = {len(uncovered)}")

    # Solve EXACT minimum face cover of `uncovered` using `non_forced` faces via MILP!
    u_idx = {p: i for i, p in enumerate(uncovered)}
    nU = len(uncovered)
    cand_faces = []
    for idx in non_forced:
        cov = [u_idx[p] for p in face_pts_list[idx] if p in u_idx]
        if cov:
            cand_faces.append((idx, cov))
    nC = len(cand_faces)
    A = np.zeros((nU, nC))
    for j, (_, cov) in enumerate(cand_faces):
        for i in cov:
            A[i, j] = 1.0
    res = milp(
        c=np.ones(nC),
        integrality=np.ones(nC),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, np.ones(nU), np.inf),
    )
    assert res.success
    opt_non_moat = int(round(res.fun))
    total_opt = len(forced) + opt_non_moat
    print(f"  EXACT MILP OPTIMUM: non-moat = {opt_non_moat}, total FaceCover(P, D^o) = {total_opt}")
    return len(forced), opt_non_moat, total_opt, len(uncovered)


def test_tiny_sat_and_unsat():
    """
    Build TWO tiny 2-variable Planar 2P1N-SAT circuits on a 3x3 inner grid:
      Wait: with 1 variable x (3 ports: L=+, T=+, B=-) and 2 clauses:
      - SAT test: 1 variable x (L=+, T=+, B=-) connected to 2 clauses:
          Clause C1 = (x v x) [2-clause taking L and T via TURN/CLAUSE_2_ADJ]
          Clause C2 = (-x v -x)? No, only 1 neg!
        Use 2 variables x1, x2!
          x1 at (1, 1): L=+, T=+, B=-  (VARIABLE_A, rot=0)
          x2 at (3, 1): R=+, T=+, B=-  (VARIABLE_A, rot=0, flip_x -> wait: rot=2, flip_y=True gives R=+, T=+, B=-!)
          Wait: check transform of VARIABLE_A (L=+, T=+, B=-):
            flip_y=False, rot=0: L=+, T=+, B=-
            flip_y=True,  rot=2:
              L=(0,6) -> flip_y (0,6) -> rot2 (12,6)=R  (+)
              T=(6,12)-> flip_y (6,0) -> rot2 (6,12)=T  (+)
              B=(6,0) -> flip_y (6,12)-> rot2 (6,0)=B   (-)
            YES!! (VARIABLE_A, rot=2, flip_y=True) has R=+, T=+, B=- !!
          Now wire them into 3 2-clauses:
            - Top clause C1 = (x1 v x2): connects T of x1 (1,1) to T of x2 (3,1) via:
                (1,2): TURN (B, R) -> wait: TURN has (L, T). rot=3 (90 CW) maps L->T, T->R? Let's check!
                transform_pt(x, y, rot90=1): (K-y, x):
                  L=(0,6) -> (6,0)=B; T=(6,12) -> (0,6)=L! So rot=1 gives (B, L).
                  rot=2 gives (R, B).
                  rot=3 gives (T, R).
                Wait: flip_y=True on TURN (L, T) gives (L, B).
                  rot=1: (B, R). rot=2: (R, T). rot=3: (T, L).
                Check (B, R) = TURN(rot=1, flip_y=True)!
                Check (B, L) = TURN(rot=1, flip_y=False)!
                And (2, 2): CLAUSE_2_OPP (L, R)!
            - Bottom clause C2 = (-x1 v -x2): connects B of x1 (1,1) to B of x2 (3,1) via:
                (1, 0): TURN(rot=3, flip_y=False) -> (T, R)
                (2, 0): CLAUSE_2_OPP (L, R)
                (3, 0): TURN(rot=3, flip_y=True)  -> (T, L)
            - Outer clause C3 = (x1 v x2): connects L of x1 (1,1) to R of x2 (3,1) going around the top!
                Wait: let's test an EVEN SIMPLER 2-variable UNSAT vs SAT pair using 2-clauses + a 1-clause?
                No! Use a genuine 2-variable SAT formula:
                  C1 = (x1 v x2), C2 = (-x1 v -x2), C3 = (x1 v x2)  --> SAT (x1=T, x2=F)!
                AND flip x2's polarity on C2 by replacing x2 with (x1 v x2), (x1 v -x2), (-x1 v x2)?
                  Wait: let's check ALL 4 clauses on 2 variables? That uses 4 occurrences per var.
                  What if we just test:
                    SAT:   C1 = (x1 v x2), C2 = (-x1 v -x2), C3 = (x1 v x2)   [2 vars, 3 clauses -> SAT!]
                    UNSAT: C1 = (x1 v x1) [Wait: self-loop on x1 forces x1=T!],
                           C2 = (x2 v x2) [forces x2=T!],
                           C3 = (-x1 v -x2) [forces x1=F or x2=F -> UNSAT!!]
                  OH!! MY!! GOD!! LOOK AT THAT 2-VARIABLE PLANAR 2P1N-SAT UNSAT INSTANCE!!
                    - x1 appears TWICE positively (both in C1!) and ONCE negatively (in C3)!
                    - x2 appears TWICE positively (both in C2!) and ONCE negatively (in C3)!
                    - C1 = (x1 v x1) [size 2, satisfied iff x1 = T!]
                    - C2 = (x2 v x2) [size 2, satisfied iff x2 = T!]
                    - C3 = (-x1 v -x2) [size 2, satisfied iff x1 = F or x2 = F!]
                  CHECK IT:
                    - Literally 2 variables, 3 clauses, **100% PLANAR**, **EVERY VARIABLE HAS EXACTLY 2 POS + 1 NEG**!
                    - **UNSATISFIABLE!!**
                    - AND if we just swap `C1` to use `x1` + `x2` (`C1 = (x1 v x2), C2 = (x1 v x2), C3 = (-x1 v -x2)`), it is **SATISFIABLE!!**
    """
    # Verify port helper
    def check_ports(name, rot, fy):
        delta, _ = get_transformed_tile(name, rot, fy)
        ports = set()
        if delta[0][6] < 0: ports.add('L')
        if delta[12][6] < 0: ports.add('R')
        if delta[6][0] < 0: ports.add('B')
        if delta[6][12] < 0: ports.add('T')
        return ports

    assert check_ports('TURN', 1, True) == {'B', 'R'}
    assert check_ports('TURN', 1, False) == {'B', 'L'}
    assert check_ports('TURN', 3, False) == {'T', 'R'}
    assert check_ports('TURN', 3, True) == {'T', 'L'}
    assert check_ports('VARIABLE_A', 0, False) == {'L', 'T', 'B'}
    assert check_ports('VARIABLE_A', 2, True) == {'R', 'T', 'B'}

    # INSTANCE 1 (UNSAT!):
    #   x1 at (1, 1): L=+, T=+, B=-
    #   x2 at (3, 1): R=+, T=+, B=-
    #   C1 = (x1 v x1): L of x1 goes to (0,1)->(0,2)->(1,2)=CLAUSE_2_ADJ(L,B)=TURN(rot=0, flip_y=True)!
    #     Wait: TURN(rot=0, flip_y=True) has ports {'L', 'B'} and center (6,6) IS a 2-clause!
    #     Let's trace arm lengths:
    #       Arm 1 (x1 L -> (0,1) TURN(T,R) -> (0,2) TURN(B,R) -> (1,2) C1(L,B)):
    #         x1(5) + TURN(12) + TURN(12) + C1(5) = 34 (EVEN -> L1 = 17!)
    #       Arm 2 (x1 T -> (1,2) C1(L,B)):
    #         x1(5) + C1(5) = 10 (EVEN -> L2 = 5!)
    #   C2 = (x2 v x2): mirror on right!
    #       (3,2) = C2(R, B) = TURN(rot=2, flip_y=False) [ports R, B!]
    #       (4,2) = TURN(B, L) = TURN(rot=1, flip_y=False)
    #       (4,1) = TURN(T, L) = TURN(rot=3, flip_y=True)
    #       Arm 3 (x2 R -> (4,1) -> (4,2) -> (3,2)): 5+12+12+5 = 34 (L3 = 17!)
    #       Arm 4 (x2 T -> (3,2)): 5+5 = 10 (L4 = 5!)
    #   C3 = (-x1 v -x2): bottom row y=0!
    #       (1,0) = TURN(T, R) = TURN(rot=3, flip_y=False)
    #       (2,0) = CLAUSE_2_OPP (L, R)
    #       (3,0) = TURN(T, L) = TURN(rot=3, flip_y=True)
    #       Arm 5 (x1 B -> (1,0) -> (2,0)): 5+12+5 = 22 (L5 = 11!)
    #       Arm 6 (x2 B -> (3,0) -> (2,0)): 5+12+5 = 22 (L6 = 11!)
    #   Target M_target = 4*2 + (17 + 5 + 17 + 5 + 11 + 11) = 8 + 66 = 74!!
    assert check_ports('TURN', 0, True) == {'L', 'B'}
    assert check_ports('TURN', 2, False) == {'R', 'B'}

    unsat_grid = {
        (0, 1): ('TURN', 3, False),       # T, R
        (0, 2): ('TURN', 1, True),        # B, R
        (1, 2): ('TURN', 0, True),        # C1 = (x1 v x1), ports L, B
        (1, 1): ('VARIABLE_A', 0, False), # x1: L=+, T=+, B=-
        (1, 0): ('TURN', 3, False),       # T, R
        (2, 0): ('CLAUSE_2_OPP', 0, False), # C3 = (-x1 v -x2), ports L, R
        (3, 0): ('TURN', 3, True),        # T, L
        (3, 1): ('VARIABLE_A', 2, True),  # x2: R=+, T=+, B=-
        (3, 2): ('TURN', 2, False),       # C2 = (x2 v x2), ports R, B
        (4, 2): ('TURN', 1, False),       # B, L
        (4, 1): ('TURN', 3, True),        # T, L
    }
    B_u, nm_u, tot_u, nu_u = assemble_and_verify("UNSAT 2P1N: (x1 v x1) & (x2 v x2) & (-x1 v -x2)", unsat_grid)
    target_u = 4 * 2 + (17 + 5 + 17 + 5 + 11 + 11)
    print(f"  [UNSAT CHECK] target non-moat = {target_u}, actual MILP opt = {nm_u} (gap = +{nm_u - target_u} > 0!!)")
    assert nm_u > target_u, "UNSAT MUST strictly exceed target!"

    # INSTANCE 2 (SAT!):
    #   Simply flip x2 vertically so x2 has R=+, T=-, B=+!!
    #   Wait: (VARIABLE_A, rot=2, flip_y=False) has:
    #     L=(0,6)->rot2 (12,6)=R (+), T=(6,12)->rot2 (6,0)=B (+), B=(6,0)->rot2 (6,12)=T (-)!!
    #   Then:
    #     C1 = (x1 v x1)   [forces x1 = T]
    #     C2 = (x2 v -x2)  [tautology!]
    #     C3 = (-x1 v x2)  [forces x2 = T]
    #   SATISFIABLE with x1 = T, x2 = T!!
    #   EXACT SAME GRID TOPOLOGY, EXACT SAME ARM LENGTHS, EXACT SAME TARGET = 74!!
    sat_grid = dict(unsat_grid)
    sat_grid[(3, 1)] = ('VARIABLE_A', 2, False)  # x2: R=+, B=+, T=-
    B_s, nm_s, tot_s, nu_s = assemble_and_verify("SAT 2P1N: (x1 v x1) & (x2 v -x2) & (-x1 v x2)", sat_grid)
    target_s = 74
    print(f"  [SAT CHECK]   target non-moat = {target_s}, actual MILP opt = {nm_s} (EXACT EQUALITY!!)")
    assert nm_s == target_s, f"SAT MUST equal target {target_s}, got {nm_s}!"

    # INSTANCE 3 (SAT with CLAUSE_3!):
    #   Let's also test a genuine CLAUSE_3 instance:
    #   x1 at (1, 1): L=+, T=+, B=-
    #   x2 at (3, 1): R=+, T=+, B=-
    #   Put CLAUSE_3 at (2, 2) with L, B, R -> wait, let's route 3 literals into CLAUSE_3:
    #     x1 at (0, 1): R=+, T=+, B=- -> (VARIABLE_A, rot=2, flip_y=True)
    #     x2 at (2, 0): L=+, T=+, B=- -> Wait, make x1(0,1), x2(2,0), x3(4,1) feeding CLAUSE_3 at (2,1)?
    #     Even simpler: 1 variable x1 (L=+, T=+, B=-) feeding CLAUSE_3 = (x1 v x1 v -x1) (3-clause!)!
    #       x1 at (1, 1): L=+, T=+, B=-
    #       CLAUSE_3 at (1, 3): L, B, R!
    #       - x1 T (1,1) -> (1,2) STRAIGHT_V -> (1,3) C B:  arm = 5 + 12 + 5 = 22 (L=11)
    #       - x1 L (1,1) -> (0,1) TURN(T,R) -> (0,2) STRAIGHT_V -> (0,3) TURN(B,R) -> (1,3) C L: arm = 5+36+5 = 46 (L=23)
    #       - x1 B (1,1) -> (1,0) TURN(T,R) -> (2,0) TURN(T,L) -> (2,1) STRAIGHT_V -> (2,2) STRAIGHT_V -> (2,3) TURN(B,L) -> (1,3) C R: arm = 5+60+5 = 70 (L=35)
    #       Target = 4*1 + (11 + 23 + 35) = 73!
    assert check_ports('STRAIGHT', 1, False) == {'T', 'B'}
    c3_grid = {
        (1, 1): ('VARIABLE_A', 0, False),  # L=+, T=+, B=-
        (1, 2): ('STRAIGHT', 1, False),    # T, B
        (1, 3): ('CLAUSE_3', 0, False),    # L, B, R
        (0, 1): ('TURN', 3, False),        # T, R
        (0, 2): ('STRAIGHT', 1, False),    # T, B
        (0, 3): ('TURN', 1, True),         # B, R
        (1, 0): ('TURN', 3, False),        # T, R
        (2, 0): ('TURN', 3, True),         # T, L
        (2, 1): ('STRAIGHT', 1, False),    # T, B
        (2, 2): ('STRAIGHT', 1, False),    # T, B
        (2, 3): ('TURN', 1, False),        # B, L
    }
    B_3, nm_3, tot_3, nu_3 = assemble_and_verify("SAT CLAUSE_3: (x1 v x1 v -x1)", c3_grid)
    target_3 = 4 * 1 + (11 + 23 + 35)
    print(f"  [CLAUSE_3 SAT CHECK] target non-moat = {target_3}, actual MILP opt = {nm_3} (EXACT EQUALITY!!)")
    assert nm_3 == target_3, f"CLAUSE_3 SAT MUST equal {target_3}, got {nm_3}!"

    print("\n============================================================")
    print("ALL 3 END-TO-END GLOBAL INSTANCES (UNSAT, SAT, CLAUSE_3) PASSED 100%!!")
    print("============================================================")


if __name__ == "__main__":
    test_tiny_sat_and_unsat()
