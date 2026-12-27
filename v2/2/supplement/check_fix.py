"""Build and test a candidate diff on isolated copies of Zenodo 25444313. No publication."""
from pathlib import Path
import itertools,difflib,json,hashlib,sys,zipfile
from fractions import Fraction as F
from runpy import run_path
if not __debug__:raise RuntimeError("assertions required")
if len(sys.argv)!=3: raise SystemExit("Usage: python -I -B check_fix.py unified-verifier-1.2.3.zip NEW_WORK_DIRECTORY")
Z=Path(sys.argv[1]).resolve(strict=True)
O=Path(sys.argv[2]).resolve()
W=O/'source'
assert hashlib.sha256(Z.read_bytes()).hexdigest()=='c773dbfcb8b7d18d625fffb3b9727e2f97dd636b6f84b9f82a9c11c1dbbd9ae4'
O.mkdir(exist_ok=False)
W.mkdir()
a={}
with zipfile.ZipFile(Z) as z:
 for name in z.namelist():
    if not name.endswith(('.py','.lean')):continue
    rel=name.split('unified-verifier-1.2.3/')[-1]
    a[rel]=z.read(name).decode('utf-8-sig').replace('\r\n','\n')
if 'unified_replay.py' not in a:
 prefix=next(name[:-len('unified_replay.py')] for name in a if name.endswith('/unified_replay.py'))
 a={name[len(prefix):]:t for name,t in a.items() if name.startswith(prefix)}
assert len(a)==27
orig=a.copy()
def replace(name,x,y):
 assert a[name].count(x)==1,(name,x)
 a[name]=a[name].replace(x,y)
t='sources/v2/criteria_v2.py'
replace(t,'    # Phase 1: Standard finite-word BFS', '''    # A nonempty all-zero output family has a depth-zero certificate.
    # Keep one actual zero row so that both the depth and the row format are defined.
    if not rows:
        rows.append(outputs[0])
        word_entries.append(dict(word=[], output_index=0))

    # Phase 1: Standard finite-word BFS''')
replace(t,'def _build_sharpness(steps, outputs, depth):','''def _affine_witness(prev_rows, r):
    """Find Bx >= 0, r.x < 0 on x[-1] = 1, using two homogeneous alternatives."""
    e = (F(0),) * (len(r) - 1) + (F(1),)
    rows = prev_rows + [e, tuple(-q for q in r)]
    # On the same cone, require each of two weak inequalities to be strict.
    # A positive sum of the two witnesses then makes both inequalities strict.
    _, first = exact_conic_decompose(rows, r)
    if first is None:
        return None
    if first[-1] == 0:
        _, second = exact_conic_decompose(rows, tuple(-q for q in e))
        if second is None:
            return None
        first = tuple(x + y for x, y in zip(first, second, strict=True))
    check(first[-1] > 0, "affine normalization failed")
    v = tuple(x / first[-1] for x in first)
    check(dot(r, v) < 0 and all(dot(b, v) >= 0 for b in prev_rows), "invalid slice witness")
    return v


def _build_sharpness(steps, outputs, depth, affine=False):''')
replace(t,'        c, farkas = exact_conic_decompose(prev_rows, r)\n        if c is None and farkas is not None:', '''        if affine:
            farkas = _affine_witness(prev_rows, r)
        else:
            _, farkas = exact_conic_decompose(prev_rows, r)
        if farkas is not None:''')
replace(t,'_build_sharpness(steps, outputs, depth) if','_build_sharpness(steps, outputs, depth, "affine_biases" in problem or "output_offsets" in problem) if')
for name,p in [('unified_replay.py','            x_sh = _strict_vec(sh.get("witness_state"), n, "sharpness.witness_state")'),('sources/v2/replay_v2.py','        x_sh = vec(sh["witness_state"], n)')]:
 indent=p[:p.index('x_sh')]
 replace(name,p,p+'\n'+indent+'if "affine_biases" in problem or "output_offsets" in problem:\n'+indent+'    check(x_sh[-1] == 1, "sharpness witness must lie on affine slice u=1")')
t='sources/v2/emit_lean_v2.py'
replace(t,'    if cert["kind"] == "closed":\n        lines += [','''    if cert["kind"] == "closed" and not any(g):
        # A constant output needs no state projections, simplification of step, or linarith.
        lines = [line.replace(", x =>", ", _ =>") if "=> " in line and "x.z" not in line else line
                 for line in lines[:-2]]
        lines += [
            "def safe (_x : State) := 0 ≤ (0 : ℝ)",
            "def test (_x : State) := 0 ≤ (0 : ℝ)",
            "theorem result (x : State) :",
            "    (Paths.Always step safe x ↔ test x) ∧",
            f"    (Paths.Always step safe x ↔ Paths.Through step safe {cert['depth']} x) := by",
            "  have allw : Paths.Always step safe x := fun _ => le_refl _",
            "  exact ⟨⟨fun _ => le_refl _, fun _ => allw⟩,",
            "         ⟨fun _ w _ => allw w, fun _ => allw⟩⟩",
            f"end {namespace}",
            f"#print axioms {namespace}.result",
        ]
        return "\\n".join(lines) + "\\n"

    if cert["kind"] == "closed":
        lines += [''')
replace(t,'''            lines += [
                f"theorem sharp : ∃ x : State, Paths.Through step safe {d_prev} x ∧ ¬ Paths.Always step safe x := by",
                f"  refine ⟨⟨{wit}⟩, ?_, ?_⟩",''','''            affine = "affine_biases" in problem or "output_offsets" in problem
            guard = f"x.z{n - 1} = 1 ∧ " if affine else ""
            unit_proof = "rfl, " if affine else ""
            lines += [
                f"theorem sharp : ∃ x : State, {guard}Paths.Through step safe {d_prev} x ∧ ¬ Paths.Always step safe x := by",
                f"  refine ⟨⟨{wit}⟩, {unit_proof}?_, ?_⟩",''')
t='unified_replay.py'
replace(t,'check(any(Q[r][c] != 0 for r in range(n) for c in range(n)), "quadratic_output Q cannot be identically zero")',
'check(any(Q[r][c] != -Q[c][r] for r in range(n) for c in range(n)), "quadratic_output form cannot be identically zero")')
t='sources/v3/replay_v3.py'
replace(t,'        Q = _read_mat(Q_prob, n)','''        Q = _read_mat(Q_prob, n)
        check(any(Q[r][c] != -Q[c][r] for r in range(n) for c in range(n)), "quadratic_output form cannot be identically zero")''')
t='sources/v3/sos_engine.py'
replace(t,'    if init is not None and quad_eval(Q, init) < 0:', '''    if all(Q[i][j] == -Q[j][i] for i in range(len(Q)) for j in range(len(Q))):
        return None
    if init is not None and quad_eval(Q, init) < 0:''')
patch=[]
for n,data in a.items():
 path=W/n
 assert W in path.resolve().parents
 path.parent.mkdir(exist_ok=True,parents=True)
 path.write_bytes(data.encode('utf8'))
 if orig[n]!=data:patch.extend(difflib.unified_diff(orig[n].splitlines(True),data.splitlines(True),'a/'+n,'b/'+n))
(O/'verifier-proposed.patch').write_bytes(''.join(patch).encode('utf8'))
v=run_path(str(W/'unified_verifier.py'))
solve=v['solve_unified']
replay=v['replay_unified']
import criteria_v2 as c
assert W in Path(c.__file__).parents
p={'steps':[[[0]]],'output':[1],'affine_biases':[[1]]}
cert=solve(p)
assert cert['kind']=='closed' and cert['depth']==1 and cert['sharpness'] is None
(O/'ReviewConstant.lean').write_text(v['emit_lean_unified'](p,cert,namespace='ReviewConstant'),encoding='utf8',newline='\n')
zero={'steps':[[[0]]],'output':[0]}
zc=solve(zero)
assert zc['depth']==0 and replay(zero,zc)[0]=='CRITERION'
zd=v['emit_lean_unified'](zero,zc,namespace='ReviewZero')
assert 'have allw' in zd and '| .a0, _ => ⟨(0 : ℝ)⟩' in zd
(O/'ReviewZero.lean').write_text(zd,encoding='utf8',newline='\n')
print('zero output: closed at depth 0, theorem emitted')
for z in [-1,0,2]:
 q=dict(cert,sharpness={'depth_insufficient':0,'witness_state':[0,z],'failing_word':[0],'output_index':0,'value':z})
 for fn in [replay,c.replay_v2]:
    try:fn(p,q)
    except ValueError as e:assert 'affine slice' in str(e)
    else:raise AssertionError('accepted nonslice witness')
print('constant transition: no false sharpness, non-unit last coordinates rejected by both replayers')
for g in (1,2,-1):
 p={'steps':[[[-1]]],'output':[g],'affine_biases':[[0]]}
 cert=solve(p)
 assert cert['kind']=='closed' and F(cert['sharpness']['witness_state'][-1])==1 and replay(p,cert)[0]=='CRITERION'
 if g==1:
    code=v['emit_lean_unified'](p,cert,namespace='ReviewAffine')
    assert 'x.z1 = 1 ∧ Paths.Through' in code
    (O/'ReviewAffine.lean').write_bytes(code.encode('utf8'))
print('nonvacuous sharpness on signed affine slices passed')
Q=[[0,1],[-1,0]]
qp={'steps':[[[1,0],[0,1]]],'quadratic_output':Q,'initial':[1,2]}
assert solve(qp)['kind']=='unknown'
try:replay(qp,{'kind':'sos_quadratic_cone','Q':Q,'alphas':[1],'step_sos':[[]]})
except ValueError as e:assert 'identically zero' in str(e)
else:raise AssertionError('zero form accepted')
qp['quadratic_output']=[[1,0],[0,1]]
assert replay(qp,solve(qp))[0]=='PROVED_SOS_CONE'
print('zero quadratic form rejected and positive form accepted')
# Independent one-variable oracle, no simplex: Bx>=0 gives intersecting closed intervals.
def interval(B,target):
 lo=hi=None
 for u,b in B:
    if u==0:
        if b<0:return False
    elif u>0:lo=max(-b/u,lo) if lo is not None else -b/u
    else:hi=min(-b/u,hi) if hi is not None else -b/u
 if lo is not None and hi is not None and lo>hi:return False
 u,b=target
 if u==0:return b<0
 x=lo if u>0 else hi
 return x is None or u*x+b<0
def rows(xs):
 return [tuple(map(F,z)) for z in itertools.product(xs,repeat=2)]
count=found=0
for pair in itertools.product(rows(range(-1,2)),repeat=2):
 for r in rows(range(-2,3)):
    w=c._affine_witness(list(pair),r)
    assert (w is not None)==interval(pair,r),(pair,r,w)
    if w is not None:
        assert w[-1]==1 and all(u*w[0]+b>=0 for u,b in pair) and r[0]*w[0]+r[1]<0
        found+=1
    count+=1
print('exact interval oracle',count,'present',found,'absent',count-found)
def wordrows(alph,A,g):
 for word in itertools.product(range(len(A)),repeat=alph):
    u,b=g
    for j in reversed(word):
        aa,bb=A[j]
        u,b=u*aa,u*bb+b
    yield u,b
count=found=0
for A in itertools.product(rows(range(-1,2)),repeat=2):
 for g in rows(range(-1,2)):
    B=[]
    for d in range(4):
        R=list(wordrows(d,A,g))
        if d:
            w=c._build_sharpness([((u,b),(F(0),F(1))) for u,b in A],[g],d,True)
            assert (w is not None)==any(interval(B,r) for r in R)
            if w:
                x,t=map(F,w['witness_state'])
                assert t==1 and all(u*x+b>=0 for u,b in B)
                y=x
                for j in w['failing_word']:y=A[j][0]*y+A[j][1]
                assert g[0]*y+g[1]==F(w['value'])<0
                found+=1
            count+=1
        B+=R
print('two switched affine maps, depths 1..3',count,'present',found,'absent',count-found)
# Cross-check ordinary signed safety verdicts on the released entry point, using a separate finite simulation.
systems=verdicts=unknown=0
for (aa,bb),(u,b),x0 in itertools.product(rows(range(-1,2)),rows(range(-1,2)),range(-1,2)):
 p={'steps':[[[int(aa)]]],'affine_biases':[[int(bb)]],'output':[int(u)],'output_offsets':[int(b)],'initial':[x0]}
 states=[x0]
 for _ in range(10):states.append(aa*states[-1]+bb)
 truth=min(u*x+b for x in states)>=0
 # A=-1 gives period 2, A=0 becomes constant, A=1 gives arithmetic progression.
 if aa==1 and u*bb<0:truth=False
 t=solve(p)
 if t['kind']=='unknown':unknown+=1
 else:
    z=replay(p,t)[0]
    assert z==('PROVED' if truth else 'REFUTED'),(p,z,truth)
    verdicts+=1
 systems+=1
print('exact all-time truth on scalar family',systems,'decisive',verdicts,'unknown',unknown)
print('PASS')
