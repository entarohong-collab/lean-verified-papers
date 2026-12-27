"""Build an amalgamation from eight source files and replay just that module locally."""
from pathlib import Path
from datetime import datetime, timezone
from tests import area,A,V,validate
import tempfile,os,hashlib,subprocess,json,re,sys,time
root=area("80_Work")
base=A.parents[2]/'95_LocalOnly/Lean/l435_923546b8'
bin_dir=base/'t/bin'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def build():
    validate()
    order="Band Colors Pell Limit Paths Recurrence Switches Applications".split()
    parts=[];imports=[];files={}
    for n in order:
        p=A/(n+'.lean')
        files[p.name]=sha(p)
        body=[]
        for l in p.read_text(encoding='utf8').splitlines():
            if l.startswith('import '):
                if l not in imports and l.startswith('import Mathlib.'):imports.append(l)
                else:assert l in imports or l[7:] in order
            else:body.append(l)
        parts.append('\n-- '+p.name+'\n'+'\n'.join(body))
    text='\n'.join(imports+parts)+'\n'
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|ofReduceBool|run_tac|implemented_by)\b',text)
    w=Path(tempfile.mkdtemp(prefix='kernel-',dir=root))
    src=w/'FiniteCriteria.lean';src.write_bytes(text.encode())
    libs=sorted((base/'p/.lake/packages').glob('*/.lake/build/lib/lean'))
    env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_PATH=os.pathsep.join(map(str,[w,*libs])),PATH=str(bin_dir)+os.pathsep+os.environ['PATH'])
    def call(prog,args):
        t=time.monotonic()
        proc=subprocess.run([str(bin_dir/(prog+'.exe')),*args],cwd=w,env=env,capture_output=True,timeout=900)
        log=(proc.stdout+proc.stderr).decode('utf8','replace')
        print(prog,proc.returncode,round(time.monotonic()-t,1),log[-330:],flush=True)
        (w/(prog+".log")).write_bytes(log.encode())
        if proc.returncode:raise RuntimeError(str(w))
        return dict(prog=prog,rc=proc.returncode,args=args,log=log,seconds=round(time.monotonic()-t,2))
    ver=call('lean',['--version'])
    a=call('lean',['-j2','-t0','-DwarningAsError=true','-o','FiniteCriteria.olean','FiniteCriteria.lean'])
    assert 'sorryAx' not in a['log']
    for name in re.findall(r'(?m)^#print axioms (\S+)',text):
        assert any("'"+name+"'" in l and ('depends on axioms:' in l or 'does not depend on any axioms' in l) for l in a['log'].splitlines()),name
    b=call('leanchecker',['FiniteCriteria'])
    data=dict(at=datetime.now(timezone.utc).isoformat(),sources=files,merged=sha(src),olean=sha(w/'FiniteCriteria.olean'),versions=ver,runs=[a,b],scope='Same PC, toolchain and prebuilt Mathlib. Only FiniteCriteria replayed.')
    if '--record' in sys.argv:
        (A/src.name).write_bytes(src.read_bytes())
        (V/'kernel.json').write_text(json.dumps(data,ensure_ascii=False,indent=2),encoding='utf8')
    else:
        original=json.loads((V/'kernel.json').read_bytes())
        assert data['sources']==original['sources'] and data['merged']==original['merged']==sha(A/src.name)
    print("PASS",w)
if __name__=="__main__":build()
