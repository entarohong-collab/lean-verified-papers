"""Replay finite certificates using exact arithmetic only. No search and no evaluation of code."""
from fractions import Fraction as F

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def num(t):
    check(type(t) in (int, str, F), "expected integer or rational string")
    return F(t)

def vec(xs, n):
    check(type(xs) in (tuple,list) and len(xs)==n, "vector dimensions")
    return tuple(map(num,xs))

def read(problem):
    A, g = problem["steps"], problem["output"]
    n = len(g)
    check(n>0 and type(A)==list and len(A)>0, "empty system")
    check(all(type(a)==list and len(a)==n for a in A), "square matrices required")
    return [tuple(vec(row,n) for row in a) for a in A],vec(g,n)

def dot(row,x):
    return sum((a*b for a,b in zip(row,x,strict=True)),F(0))

def extend(row,a):
    return tuple(dot(row,c) for c in zip(*a,strict=True))

def pull(steps,g,w):
    check(type(w)==list and all(type(j)==int and 0<=j<len(steps) for j in w), "invalid word")
    for j in reversed(w):
        g=extend(g,steps[j])
    return g

def replay(problem, cert):
    steps,g=read(problem)
    if cert["kind"]=="witness":
        state=vec(problem["initial"],len(g))
        v=dot(pull(steps,g,cert["word"]),state)
        check(v==num(cert["value"]) and v<0,"not a counterexample")
        return "REFUTED"
    check(cert["kind"]=="closed","no closure proof")
    words=cert["words"]
    check(words and words[0]==[] and len(words)==len(cert["coefficients"]), "missing root or rows")
    rows=[pull(steps,g,w) for w in words]
    check(cert['depth']==max(map(len,words)),"depth")
    for row,arcs in zip(rows,cert["coefficients"],strict=True):
        check(len(arcs)==len(steps),"missing transition")
        for a,weights in zip(steps,arcs,strict=True):
            c=vec(weights,len(rows))
            check(min(c)>=0,"negative multiplier")
            check(extend(row,a)==extend(c,rows),"false closure")
    if "initial" not in problem:
        return "CRITERION"
    x=vec(problem["initial"],len(g))
    check(all(dot(r,x)>=0 for r in rows),"unsafe initial point")
    return "PROVED"

