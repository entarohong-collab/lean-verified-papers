"""Exact finite tests for all words over rational matrices, with certified limit rows.

A row r is admitted when it is a real row g A_w, the image of an admitted row under a step,
or the top coefficient of a family of real rows u M^n whose exact closed form is
  u M^n = rho^n * sum_i n^i d_i + sum_j mu_j^n * sum_i n^i s_{j,i},  |mu_j| < rho.
Only rational spectra are certified. Everything is exact Fraction arithmetic.
Conventions follow 20261218T214928Z replay.py: pull(w) = g A_{w[-1]} ... A_{w[0]}.
"""
import json, sys
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

def check(ok, msg):
    if not ok: raise ValueError(msg)

def num(t):
    check(type(t) in (int, str, F), "expected integer or rational string")
    return F(t)

def vec(xs, n):
    check(type(xs) in (tuple, list) and len(xs) == n, "vector dimensions")
    return tuple(map(num, xs))

def read(problem):
    A, g = problem["steps"], problem["output"]
    n = len(g)
    check(n > 0 and type(A) == list and len(A) > 0, "empty system")
    check(all(type(a) == list and len(a) == n for a in A), "square matrices required")
    return [tuple(vec(row, n) for row in a) for a in A], vec(g, n)

def dot(r, x): return sum((a*b for a, b in zip(r, x, strict=True)), F(0))
def extend(r, a): return tuple(dot(r, c) for c in zip(*a, strict=True))
def add(u, v): return tuple(a+b for a, b in zip(u, v, strict=True))
def scale(c, u): return tuple(c*a for a in u)
def zero(n): return (F(0),)*n

def pull(steps, r, w):
    check(type(w) == list and all(type(j) == int and 0 <= j < len(steps) for j in w), "invalid word")
    for j in reversed(w): r = extend(r, steps[j])
    return r

def word_matrix(steps, v, n):
    rows = [tuple(F(int(i == j)) for j in range(n)) for i in range(n)]
    return tuple(pull(steps, e, v) for e in rows)

def matmul(A, B): return tuple(extend(r, B) for r in A)

def matpow(M, k, n):
    R = tuple(tuple(F(int(i == j)) for j in range(n)) for i in range(n))
    while k:
        if k & 1: R = matmul(R, M)
        M = matmul(M, M); k >>= 1
    return R

# ---------- rational algebra ----------
def solve(columns, target):
    """Exact solution c with sum c_i columns_i = target, or None. Columns are independent."""
    m = len(columns)
    z = [list(v)+[t] for v, t in zip(zip(*columns, strict=True), target, strict=True)]
    piv = []
    r = 0
    for c in range(m):
        p = next((i for i in range(r, len(z)) if z[i][c]), None)
        if p is None: return None
        z[r], z[p] = z[p], z[r]
        z[r] = [v/z[r][c] for v in z[r]]
        for i in range(len(z)):
            if i != r and z[i][c]:
                z[i] = [a - z[i][c]*b for a, b in zip(z[i], z[r])]
        piv.append(c); r += 1
    if any(row[-1] for row in z[r:]): return None
    return [z[i][-1] for i in range(m)]

def krylov_poly(u, M):
    """Monic annihilating polynomial of u under r -> r M, lowest degree. Coefficients low to high."""
    seq = [u]
    while True:
        nxt = extend(seq[-1], M)
        a = solve(seq, nxt) if any(any(v) for v in seq) else []
        if not any(u): return [F(1)]
        if a is not None:
            return [-c for c in a] + [F(1)]
        seq.append(nxt)
        check(len(seq) <= len(u)+1, "Krylov overflow")

def divisors(n):
    n = abs(n); return [d for d in range(1, n+1) if n % d == 0] if n else [1]

def rational_roots(p):
    """Rational roots with multiplicity of a polynomial with Fraction coefficients, or None if it does not split."""
    from math import lcm
    roots = []
    p = list(p)
    while len(p) > 1 and p[0] == 0:
        roots.append(F(0)); p = p[1:]
    while len(p) > 1:
        D = lcm(*[c.denominator for c in p])
        q = [int(c*D) for c in p]
        found = None
        for a in divisors(q[0]):
            for b in divisors(q[-1]):
                for s in (1, -1):
                    r = F(s*a, b)
                    if sum(c*r**i for i, c in enumerate(p)) == 0:
                        found = r; break
                if found is not None: break
            if found is not None: break
        if found is None: return None
        # synthetic division by (x - found)
        n = len(p)-1
        out = [F(0)]*n
        acc = F(0)
        for i in range(n, 0, -1):
            acc = p[i] + acc*found if i < n else p[i]
            out[i-1] = acc
        p = out
        roots.append(found)
    return roots

def chain_identities(M, mu, s):
    """Check s_l M = mu sum_i C(i,l) s_i for l = 0..k."""
    k = len(s)-1
    for l in range(k+1):
        rhs = zero(len(s[0]))
        for i in range(k+1):
            if comb(i, l): rhs = add(rhs, scale(mu*comb(i, l), s[i]))
        if extend(s[l], M) != rhs: return False
    return True

def closed_form(u, M):
    """Split the family u M^n into chains per rational eigenvalue. Returns list of (mu, [s_0..s_K]) or None."""
    n = len(u)
    p = krylov_poly(u, M)
    if len(p) == 1: return []
    roots = rational_roots(p)
    if roots is None or F(0) in roots: return None
    mult = {}
    for r in roots: mult[r] = mult.get(r, 0)+1
    keys = sorted(mult)
    t = len(p)-1
    # unknowns: s_{mu,i} for i < mult; equations u M^m = sum mu^m m^i s_{mu,i}, m = 0..t-1
    seq = [u]
    for _ in range(t-1): seq.append(extend(seq[-1], M))
    cols = [(mu, i) for mu in keys for i in range(mult[mu])]
    coef = [[mu**m * (m**i if (m or i) else 1) for (mu, i) in cols] for m in range(t)]
    # solve coef * S = seq, coordinatewise
    S = [[None]*n for _ in cols]
    for c in range(n):
        sol = solve([tuple(coef[m][j] for m in range(t)) for j in range(len(cols))], tuple(seq[m][c] for m in range(t)))
        check(sol is not None, "generalized Vandermonde system is singular")
        for j in range(len(cols)): S[j][c] = sol[j]
    chains = []
    for mu in keys:
        chains.append((mu, [tuple(S[cols.index((mu, i))]) for i in range(mult[mu])]))
    return chains

def limit_from(u, M):
    """Return (rho, top chain, other chains) when one positive rate strictly dominates, else None."""
    chains = closed_form(u, M)
    if not chains: return None
    rho = max(chains, key=lambda c: abs(c[0]))[0]
    if rho <= 0 or sum(1 for mu, _ in chains if abs(mu) == rho) != 1: return None
    top = next(s for mu, s in chains if mu == rho)
    rest = [(mu, s) for mu, s in chains if mu != rho]
    return rho, top, rest

# ---------- certificates ----------
def family_ok(steps, g, n, cert):
    """Verify a limit-row derivation; return the row."""
    w0, v = cert["base"], cert["power"]
    check(len(v) > 0, "empty power word")
    u = pull(steps, g, w0)
    M = word_matrix(steps, v, n)
    rho = num(cert["rho"])
    check(rho > 0, "rate must be positive")
    top = [vec(x, n) for x in cert["top"]]
    check(chain_identities(M, rho, top), "top chain identity fails")
    total = top[0]
    for part in cert["rest"]:
        mu = num(part["mu"]); s = [vec(x, n) for x in part["chain"]]
        check(abs(mu) < rho, "remainder rate not dominated")
        check(chain_identities(M, mu, s), "remainder chain identity fails")
        total = add(total, s[0])
    check(total == u, "chains do not sum to the base row")
    return top[-1]

def rows_of(steps, g, derivs):
    n = len(g); rows = []
    for d in derivs:
        if "word" in d: rows.append(pull(steps, g, d["word"]))
        elif "limit" in d: rows.append(family_ok(steps, g, n, d["limit"]))
        else:
            i, j = d["image"]
            check(0 <= i < len(rows) and 0 <= j < len(steps), "bad image")
            rows.append(extend(rows[i], steps[j]))
    return rows

class Budget(Exception): pass

def decompose(rows, t, budget):
    """Nonnegative c with sum c_i rows_i = t, or None. Exact phase-I simplex, Bland's rule.
    Each pivot spends one unit of budget. The answer is checked exactly before it is returned."""
    if not any(t): return {}
    if t in rows: return {rows.index(t): F(1)}
    m, n = len(rows), len(t)
    tab = []
    for k in range(n):
        sg = -1 if t[k] < 0 else 1
        tab.append([sg*rows[i][k] for i in range(m)] + [F(int(k == l)) for l in range(n)] + [sg*t[k]])
    basis = [m+k for k in range(n)]
    while True:
        cost = [-sum(tab[k][j] for k in range(n)) if j < m else F(0) for j in range(m+n)]
        for k, bj in enumerate(basis):
            if bj < m:
                for j in range(m+n): cost[j] += tab[k][j]
        enter = next((j for j in range(m) if j not in basis and cost[j] < 0), None)
        if enter is None: break
        cand = [(tab[k][-1]/tab[k][enter], basis[k], k) for k in range(n) if tab[k][enter] > 0]
        if not cand: break
        _, _, r = min(cand)
        budget[0] -= 1
        if budget[0] < 0: raise Budget
        piv = tab[r][enter]; tab[r] = [x/piv for x in tab[r]]
        for k in range(n):
            if k != r and tab[k][enter] != 0:
                f = tab[k][enter]; tab[k] = [x - f*y for x, y in zip(tab[k], tab[r])]
        basis[r] = enter
    if any(tab[k][-1] != 0 for k, bj in enumerate(basis) if bj >= m): return None
    c = {bj: tab[k][-1] for k, bj in enumerate(basis) if bj < m and tab[k][-1] != 0}
    check(all(v > 0 for v in c.values()), "negative simplex value")
    acc = zero(n)
    for i, v in c.items(): acc = add(acc, scale(v, rows[i]))
    check(acc == tuple(t), "simplex answer does not reproduce the target")
    return c

def close(steps, rows, derivs, max_rows, budget):
    rows, derivs = list(rows), list(derivs)
    arcs = []
    i = 0
    while i < len(rows):
        edges = []
        for j, a in enumerate(steps):
            q = extend(rows[i], a)
            c = decompose(rows, q, budget)
            if c is None:
                if len(rows) >= max_rows: raise Budget
                c = {len(rows): F(1)}
                rows.append(q); derivs.append({"image": [i, j]})
            edges.append(c)
        arcs.append(edges); i += 1
    return rows, derivs, arcs

def words_upto(r, L):
    for l in range(1, L+1):
        yield from (list(w) for w in product(range(r), repeat=l))

def search(p, max_rows=40, max_trials=200000, power_len=2):
    steps, g = read(p); n = len(g)
    budget = [max_trials]
    # phase 1: real rows only, breadth first, collecting words
    rows, derivs = [g], [{"word": []}]
    try:
        rows, derivs, arcs = close(steps, rows, derivs, max_rows, budget)
        return pack(rows, derivs, arcs, "closed")
    except Budget:
        pass
    # real words seen so far (as bases)
    bases = [[]] + [w for w in words_upto(len(steps), 2)]
    cands = []
    for w0 in bases:
        u = pull(steps, g, w0)
        for v in words_upto(len(steps), power_len):
            M = word_matrix(steps, v, n)
            lim = limit_from(u, M)
            if lim is None: continue
            rho, top, rest = lim
            if len(top) == 1 and not rest: continue
            row = top[-1]
            if any(row == scale(c, r) for r, _ in cands for c in [F(1)]) : continue
            cands.append((row, {"limit": {"base": w0, "power": v, "rho": str(rho),
                     "top": [[str(x) for x in s] for s in top],
                     "rest": [{"mu": str(mu), "chain": [[str(x) for x in s] for s in ch]} for mu, ch in rest]}}))
    # phase 2: closure from g and the limit rows, pruning rows already in the cone
    budget = [max_trials]
    rows, derivs = [g], [{"word": []}]
    for r, d in cands:
        try:
            if decompose(rows, r, [10**6]) is None:
                rows.append(r); derivs.append(d)
        except Budget: pass
    try:
        rows, derivs, arcs = close(steps, rows, derivs, max_rows, budget)
    except Budget:
        return dict(kind="unknown", rows=len(rows), limit_candidates=len(cands), reason="search budget exhausted")
    return pack(rows, derivs, arcs, "closed")

def pack(rows, derivs, arcs, kind):
    coeff = [[[str(c.get(k, 0)) for k in range(len(rows))] for c in edge] for edge in arcs]
    return dict(kind=kind, rows=derivs, coefficients=coeff)

def witness(p, cert):
    """When some admitted row is negative at the initial point, produce an explicit finite word."""
    steps, g = read(p); n = len(g)
    x = vec(p["initial"], n)
    rows = rows_of(steps, g, cert["rows"])
    for idx, r in enumerate(rows):
        if dot(r, x) >= 0: continue
        # unwind images to a prefix word over a base derivation
        prefix = []
        d = cert["rows"][idx]
        while "image" in d:
            i, j = d["image"]; prefix = [j] + prefix; d = cert["rows"][i]
        # prefix lists the steps in the order they are applied to the row
        if "word" in d:
            return dict(kind="witness", after=prefix, base=d["word"], power=[], count=0)
        L = d["limit"]
        u = pull(steps, g, L["base"]); M = word_matrix(steps, L["power"], n)
        P = word_matrix(steps, list(reversed(prefix)), n)
        k = 1
        while True:
            val = dot(extend(extend(u, matpow(M, k, n)), P), x)
            if val < 0:
                lo, hi = k//2, k
                while hi - lo > 1:
                    mid = (lo+hi)//2
                    if dot(extend(extend(u, matpow(M, mid, n)), P), x) < 0: hi = mid
                    else: lo = mid
                # first negative not required, any negative suffices
                return dict(kind="witness", after=prefix, base=L["base"], power=L["power"], count=hi)
            k *= 2
            check(k < 2**80, "no negative term found")
    return None

def replay(p, cert):
    steps, g = read(p); n = len(g)
    if cert["kind"] == "witness":
        u = pull(steps, g, cert["base"])
        M = word_matrix(steps, cert["power"], n) if cert["power"] else None
        if M is not None: u = extend(u, matpow(M, cert["count"], n))
        for j in cert["after"]:
            check(type(j) == int and 0 <= j < len(steps), "invalid step")
            u = extend(u, steps[j])
        x = vec(p["initial"], n)
        v = dot(u, x)
        check(v < 0, "not a counterexample")
        return "REFUTED", str(v)
    check(cert["kind"] == "closed", "no closure proof")
    check(cert["rows"] and cert["rows"][0] == {"word": []}, "row 0 must be the output row")
    rows = rows_of(steps, g, cert["rows"])
    check(len(cert["coefficients"]) == len(rows), "missing transitions")
    for row, arcs in zip(rows, cert["coefficients"], strict=True):
        check(len(arcs) == len(steps), "missing transition")
        for a, weights in zip(steps, arcs, strict=True):
            c = vec(weights, len(rows))
            check(min(c) >= 0, "negative multiplier")
            lhs = extend(row, a)
            rhs = zero(n)
            for ci, r in zip(c, rows):
                if ci: rhs = add(rhs, scale(ci, r))
            check(lhs == rhs, "false closure")
    if "initial" not in p:
        return "CRITERION", [[str(v) for v in r] for r in rows]
    x = vec(p["initial"], n)
    if all(dot(r, x) >= 0 for r in rows): return "PROVED", None
    return "NEGATIVE ROW", None

if __name__ == "__main__":
    p = json.loads(open(sys.argv[1], encoding="utf8").read())
    c = search(p)
    print(json.dumps(c)[:3000])
    if c["kind"] != "unknown":
        res = replay(p, c)
        print(res)
        if res[0] == "NEGATIVE ROW":
            w = witness(p, c); print(w); print(replay(p, w))
