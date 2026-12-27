"""Check two certificate contracts using the hash-pinned released replayer.
Run: python -I -B words.py path/to/software.zip
"""
import zipfile, hashlib, sys
from fractions import Fraction as Q
from pathlib import Path
if not __debug__: raise RuntimeError("Do not disable assertions")
def sha(s): return hashlib.sha256(s).hexdigest()
p=Path(sys.argv[1])
assert sha(p.read_bytes())=='c773dbfcb8b7d18d625fffb3b9727e2f97dd636b6f84b9f82a9c11c1dbbd9ae4'
with zipfile.ZipFile(p) as z:
    key,=[k for k in z.namelist() if k.endswith('/unified_replay.py')]
    b=z.read(key)
print('replay SHA-256',sha(b))
assert sha(b)=='74b8281833c3b5623bdf54d0e81885fb23f2418bce2698beb56b1cdc6f327eb7'
ns=dict(__name__='review_replay',__file__=key)
exec(compile(b,key,'exec'),ns)
check=ns['replay_unified']
def y(P,w):
    v=P['initial']
    for i in w:
        v=[sum(a*b for a,b in zip(row,v)) for row in P['steps'][i]]
    return sum(a*b for a,b in zip(v,P['output']))
P=dict(steps=[[[1,1],[0,1]],[[1,0],[0,-1]]],output=[1,0],initial=[0,1])
L=dict(kind='limit_witness',base=[],power=[],count=0,after=[0,1])
res=check(P,L)
assert res[0]=='REFUTED' and y(P,[0,1])==1 and y(P,[1,0])==-1
print('limit_witness:',res,'chronological [0,1]: +1, [1,0]: -1')
P=dict(steps=[[[101,0,0],[0,100,-1],[0,1,100]]],output=[1,1,0],initial=[-1,2,0])
C=dict(kind='hybrid_complex_refutation',lambda_=101,quad_s=200,quad_p=10001,r_vec=[1,0,0],
       e0=[0,1,0],e1=[0,100,-1],scale_c=1,r_value=-1)
res=check(P,C)
assert res==('REFUTED',None)
q=Q(C['lambda_']**2,C['quad_p'])
E=200**2-C['quad_s']*200*2+C['quad_p']*4
R=Q(E*C['scale_c'],C['r_value']**2)
N=1+max(0,R-1)//(q-1)
assert 1+N*(q-1)>R and y(P,[0]*N)<0 and y(P,[])>0
j=next(i for i in range(N+1) if y(P,[0]*i)<0)
print('hybrid_complex_refutation:',res,'constructive bound:',N,'first negative index:',j)
print('PASS')
