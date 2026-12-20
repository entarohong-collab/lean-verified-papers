from itertools import product
from math import comb
from collections import Counter
# 1, -1, 4, 3, 6, 10A,10B,5A,5B. phi^2 = phi+1
sz=[1,1,30,20,20,12,12,12,12]
tr=[(x,0) for x in (2,-2,0,-1,1)]+[(0,1),(1,-1),(0,-1),(-1,1)]
def mul(x,y):
 a,b=x;c,d=y;return a*c+b*d,a*d+b*c+b*d
def add(*X):return tuple(map(sum,zip(*X)))
def sc(n,x):return n*x[0],n*x[1]
def cj(x):return x[0]+x[1],-x[1]
def sym(t):
 U=[(1,0),t]
 for i in range(2,6):U.append(add(mul(t,U[-1]),sc(-1,U[-2])))
 return U
def chars(t):
 u=sym(t)
 return u[0],u[2],cj(u[2]),mul(t,cj(t)),u[4],t,cj(t),u[3],u[5]
basis=list(zip(*(chars(t) for t in tr)))
def ip(x,y):
 a,b=add(*(sc(m,mul(u,v)) for u,v,m in zip(x,y,sz)));assert b==0 and a%120==0;return a//120
assert all(ip(x,y)==int(i==j) for i,x in enumerate(basis) for j,y in enumerate(basis))
def mult(x,y):return [mul(a,b) for a,b in zip(x,y)]
def powers(n):
 T=[(2,0)]*9
 if n==0:return T
 U=tr
 for _ in range(2,n+1):T,U=U,[add(mul(a,b),sc(-1,c)) for a,b,c in zip(tr,U,T)]
 return U
def char(b,ts):
 return [add(*(sc(k,c) for k,c in zip(b,chars(t)[5:]))) for t in ts]
def sq(b):
 x=char(b,tr);u=mult(x,x);v=char(b,powers(2))
 return tuple(tuple((ip(u,y)+z*ip(v,y))//2 for y in basis[:5]) for z in (-1,1))
def cone(n):
 for A in range(n+1):
  for B in range(n-A+1):
   D=n-A-B
   for C in range(n//2+1):yield (A-C,B-C,C-D,D)
def ok(b):return min(sum(sq(b),()))>=0

def powerops(b,m,ext):
 y=[basis[0]];P=[None]+[char(b,powers(i)) for i in range(1,m+1)]
 for r in range(1,m+1):
  row=[]
  for j in range(9):
   u,v=add(*(sc((-1)**(i-1) if ext else 1,mul(P[i][j],y[-i][j])) for i in range(1,r+1)))
   assert u%r==v%r==0
   row.append((u//r,v//r))
  y.append(row)
 return [tuple(ip(x,z) for z in (basis[5:] if k%2 else basis[:5])) for k,x in enumerate(y)]

def expand(b):
 return [add(*(sc(u,v) for u,v in zip(b,row))) for row in zip(*(basis[5:] if len(b)==4 else basis[:5]))]
def tensor(a,b):
 y=mult(expand(a),expand(b))
 return tuple(ip(y,z) for z in (basis[:5] if len(a)==len(b) else basis[5:]))

def seq(b,last):
 # Inverse of det(1-tg); the denominator is the alternating exterior series.
 d=sum(k*e for k,e in zip(b,(2,2,4,6)))
 ex=powerops(b,d,True)
 assert ex[-1]==(1,0,0,0,0) and ex==ex[::-1]
 poly=[expand(z) for z in ex]
 h=[list(basis[0])]
 for n in range(1,last+1):
  h.append([add(*(sc((-1)**(i+1),mul(poly[i][j],h[n-i][j])) for i in range(1,min(d,n)+1))) for j in range(9)])
 v=[tuple(ip(x,z) for z in (basis[5:] if i%2 else basis[:5])) for i,x in enumerate(h)]
 assert v[:11]==powerops(b,10,False)
 return v
def certify(L,d,start):
 # Each residue begins at its first admissible index. Store minima by difference order.
 m=[10**80]*d
 for r in range(start,start+60):
  T=[L[r+60*j] for j in range(d+1)]
  for k in range(d):
   m[k]=min(m[k],min(T[0]))
   T=[tuple(v-u for u,v in zip(x,y)) for x,y in zip(T,T[1:])]
  assert not any(T[0])
 assert min(m)>=0,m
 return tuple(m)
V=(0,0,0,1)
SV=seq(V,7*60)
EV=powerops(V,6,True)
seeds=[]
for n in range(1,5):
 C=list(cone(n));bad=[x for x in C if min(x)<0];quad=[x for x in bad if ok(x)]
 cand=[x for x in quad if all(min(y)>=0 for y in powerops(x,n,True)[2:])]
 print('degree / total / nongenuine / square survivors / through middle exterior:',2*n,len(C),len(bad),len(quad),len(cand))
 if n==3:assert quad==[(1,1,-1,1)]
 if n<4:assert not cand
 else:seeds=cand
assert len(seeds)==6
for x in seeds:
 print('seed',x)
 print('Sym^j X, j>=2:',certify(seq(x,9*60+1),8,2))
 print('X Sym^j V, j>=1:',certify([tensor(x,y) for y in SV],6,1))
 print('X Lambda^j V, 1<=j<=5:',[min(tensor(x,y)) for y in EV[1:-1]])
 assert min(tensor(x,tensor(x,x)))>=0
 assert all(min(tensor(x,y))>=0 for y in EV[1:-1])
 q=tuple(a+2*b for a,b in zip(tensor(sq(x)[0],V),x))
 print('Lambda^2(X) V + 2X:',q)
 assert min(q)>=0
print('PASS')
