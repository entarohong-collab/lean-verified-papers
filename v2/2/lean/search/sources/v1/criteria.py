"""Search for exact finite tests for all finite words over rational matrices."""
import json,sys
from itertools import combinations
from pathlib import Path
from replay import F,read,check,vec,extend,dot,replay,num

def independent_solution(columns,target):
    """Rational elimination. Dependent columns can be skipped by conic Carathéodory."""
    m=len(columns)
    z=[list(v)+[rhs] for v,rhs in zip(zip(*columns,strict=True),target,strict=True)]
    for i in range(m):
        j=next((j for j in range(i,len(z)) if z[j][i]),None)
        if j is None:return None
        z[i],z[j]=z[j],z[i]
        z[i]=[v/z[i][i] for v in z[i]]
        for j in range(len(z)):
            if i!=j and z[j][i]:
                z[j]=[x-z[j][i]*y for x,y in zip(z[j],z[i])]
    if any(r[-1] for r in z[m:]):return None
    c=[r[-1] for r in z[:m]]
    return c if min(c)>=0 else None

class Budget(Exception):pass

def decompose(rows,t,budget):
    if not any(t):return {}
    if t in rows:return {rows.index(t):F(1)}
    for n in range(1,min(len(t),len(rows))+1):
        for idx in combinations(range(len(rows)),n):
            budget[0]-=1
            if budget[0]<0:raise Budget
            c=independent_solution([rows[i] for i in idx],t)
            if c is not None:return dict(zip(idx,c))
    return None

def search(p,max_rows=20,max_trials=50000):
    steps,g=read(p)
    x=vec(p["initial"],len(g)) if "initial" in p else None
    def bad(r,w):
        if x is not None and dot(r,x)<0:
            return dict(kind="witness",word=w,value=str(dot(r,x)))
    rows,words,arcs=[g],[[]],[]
    if b:=bad(g,[]):return b
    budget=[max_trials]
    try:
        for i,row in enumerate(rows):
            edges=[]
            for j,a in enumerate(steps):
                q=extend(row,a)
                word=[j]+words[i]
                if b:=bad(q,word):return b
                c=decompose(rows,q,budget)
                if c is None:
                    if len(rows)>=max_rows:raise Budget
                    c={len(rows):F(1)}
                    rows.append(q)
                    words.append(word)
                edges.append(c)
            arcs.append(edges)
    except Budget:
        return dict(kind="unknown",rows=len(rows),reason="search budget exhausted")
    coeff=[[[str(c.get(k,0)) for k in range(len(rows))] for c in edge] for edge in arcs]
    return dict(kind="closed",words=words,depth=max(map(len,words)),coefficients=coeff)

def staircase(h,L,k,geometric=None):
    """All interpolation weights in [1-L,L] on distinct equal-color tips."""
    h,L=num(h),num(L)
    check(0<h<=1 and F(1,2)<=L<1 and type(k)==int and k>0,"outside theorem assumptions")
    if geometric is None:
        a,b=9,209
        for _ in range(k):
            a,b=b,34*b-a-128
        q=F(9,a)
    else:
        r=num(geometric)
        check(0<r<=F(1,2),"expected contraction in (0,1/2]")
        q=r**k
    threshold=(L+(1-L)*q)**2/(L+(1-L)*q*q)
    return dict(k=k,critical_height=str(threshold),ratio=str(q),paintable=h>=threshold,
                some_finite_coloring=h>L,proof="index modulo k" if h>=threshold else "clique 0 through k")

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    sub=ap.add_subparsers(dest='mode',required=True)
    for name in ['solve','check']:
        s=sub.add_parser(name)
        s.add_argument('problem',type=Path)
        s.add_argument('certificate',type=Path)
    s=sub.add_parser('tips')
    s.add_argument('height')
    s.add_argument('weight')
    s.add_argument('colors',type=int)
    s.add_argument('--ratio')
    a=ap.parse_args()
    if a.mode=='tips':
        print(json.dumps(staircase(a.height,a.weight,a.colors,a.ratio),indent=2))
    else:
        p=json.loads(a.problem.read_bytes())
        if a.mode=='solve':
            cert=search(p)
            if cert['kind']!='unknown':replay(p,cert)
            with a.certificate.open('x',encoding='utf8') as f:json.dump(cert,f,indent=2)
        else:cert=json.loads(a.certificate.read_bytes())
        print('UNKNOWN' if cert['kind']=='unknown' else replay(p,cert))

