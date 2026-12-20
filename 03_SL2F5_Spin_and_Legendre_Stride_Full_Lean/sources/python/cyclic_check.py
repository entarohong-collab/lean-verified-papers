"""A second check using cyclic eigenvalues and Ramanujan sums, independent of spin.py.
Run with ordinary CPython, without -O. No downloads or numerical tolerances.
"""
from math import gcd
from functools import cache
from collections import Counter
from itertools import product

# Conjugacy class sizes and exponents of an eigenvalue of the defining SU(2) module
# in units of 1/60 of a turn.
classes = ((1,0),(1,30),(30,15),(20,20),(20,10),(12,6),(12,18),(12,12),(12,24))
spin = ((1,-1),(7,-7),(1,-1,3,-3),(1,-1,3,-3,5,-5))
even = ((0,), (0,2,-2), (0,14,-14), (8,-8,6,-6), (0,2,-2,4,-4))
V = (0,0,0,1)

def spectrum(b, r):
    m = 60 // gcd(60,r)
    a = r // gcd(60,r)
    multiplicity = Counter()
    for weight, exponents in zip(b, spin):
        for e in exponents:
            multiplicity[(e*a) % m] += weight
    assert min(multiplicity.values()) >= 0
    return m, a, sorted(multiplicity.elements())

@cache
def ram(m, j):
    # Sum of primitive m-th roots raised to the j-th power.
    return (m if j % m == 0 else 0) - sum(ram(d,j) for d in range(1,m) if m % d == 0)

@cache
def tests(m, a, odd, extra):
    # Galois trace after multiplying by the conjugate test character.
    # Optionally multiply first by a fixed virtual character.
    extra_weights = ((1,(0,)),) if extra is None else tuple(zip(extra,spin))
    return [[sum(n*ram(m,(j+a*(s-t)) % m) for n,E in extra_weights
                 for s in E for t in T) for j in range(m)] for T in (spin if odd else even)]

def powers(b, end, exterior=False, extra=None):
    answer = [[0]*(4 if (i+(extra is not None)) % 2 else 5) for i in range(end+1)]
    for size,r in classes:
        m,a,eigs = spectrum(b,r)
        H = [[0]*m for _ in range(end+1)]
        H[0][0] = 1
        for e in eigs:
            # Complete homogeneous functions use ascending updates.
            # Elementary symmetric functions use descending updates.
            for i in (range(end,0,-1) if exterior else range(1,end+1)):
                for j,v in enumerate(H[i-1]):
                    H[i][(j+e) % m] += v
        for i,row in enumerate(H):
            for t,test in enumerate(tests(m,a,len(answer[i]) == 4,extra)):
                answer[i][t] += size*(16//ram(m,0))*sum(x*y for x,y in zip(row,test))
    assert all(v % 1920 == 0 for row in answer for v in row)
    return [tuple(v//1920 for v in row) for row in answer]

def positive(rows):
    return all(v>=0 for row in rows for v in row)

def forever(b, rank, first, factor=None):
    H = powers(b,first+60*rank-1,extra=factor)
    minima = [10**40]*rank
    for r in range(first,first+60):
        series = H[r::60]
        assert len(series) == rank
        for i in range(rank):
            minima[i] = min(minima[i],min(series[0]))
            series = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(series,series[1:])]
    assert min(minima) >= 0
    return tuple(minima)

def candidates(n):
    # Scan the original coordinates without assuming the transformed parametrization.
    # Each coordinate lies in [-n,n] by the five inequalities and the degree.
    for a,b,c,d in product(range(-n,n+1),repeat=4):
        if (a+b+2*c+3*d == n and min(d,c+d,a+c+d,b+c+d,a+b+d) >= 0):
            yield a,b,c,d

seeds = []
for n in range(1,5):
    total = list(candidates(n))
    bad = [b for b in total if min(b)<0]
    survivors = []
    for b in bad:
        E = powers(b,2*n,True)
        assert E == E[::-1] and E[1] == b
        if positive(E[2:-2]) and positive(powers(b,2)[2:]) and positive([E[2]]):
            survivors.append(b)
    print(2*n,len(total),len(bad),survivors)
    if n<4:
        assert survivors == []
    else:
        seeds = survivors
assert len(seeds)==6
for x in seeds:
    print('seed',x)
    print('Sym^j X, j>=2:',forever(x,8,2))
    print('X Sym^j V, j>=1:',forever(V,6,1,x))
    assert positive(powers(V,5,True,x)[1:])
    a = powers(x,2,True,V)[2]
    assert min(z+2*w for z,w in zip(a,x))>=0
    b,c = powers(x,2,True,x)[2],powers(x,2,False,x)[2]
    assert min(p+q for p,q in zip(b,c))>=0
print('PASS')
