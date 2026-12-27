"""Replay in an empty temporary build directory. No network access required."""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

src=Path(__file__).resolve().parent
def require(ok,why):
    if not ok: raise RuntimeError(why)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(s):return json.loads((src/s).read_bytes())

def integrity():
    seen=set()
    for line in (src/'SHA256SUMS.txt').read_text('utf8').splitlines():
        h,n=line.split('  ',1)
        p=src/n
        require(n not in seen and p.is_file() and not p.is_symlink() and src in p.resolve().parents and sha(p)==h,n)
        seen.add(n)
    for n in ['VerifiedCore.lean','VerifiedProgram.lean','Main.lean','Solve.lean','PrintSolver.lean','candidate.py','fixtures/tests.json']:
        require(n in seen,n)
    results=load('checks/build.json')
    for m in ('VerifiedCore','VerifiedProgram','Main','Solve'):
        r=results[m]
        require(r['source_sha256']==sha(src/(m+'.lean')) and r['compile_rc']==r['checker_rc']==0,m)
    t=load('fixtures/tests.json')
    for x in t:
        for k in ['p','c']:
            require(sha(src/'fixtures'/x[k])==x[k+'_sha256'],x['test'])
    got=(src/'checks/tests.stdout.log').read_text('utf8').splitlines()
    require(got==[x['expect'] for x in t],'recorded CLI')
    require(sorted(set(json.loads((src/'fixtures'/x['c']).read_bytes())['kind'] for x in t if x['expect']!='UNKNOWN'))==sorted(results['kinds']),'coverage')
    lint((src/'checks/VerifiedProgram.build.log').read_text('utf8'),20)
    lint((src/'checks/PrintSolver.log').read_text('utf8'),2)
    require((src/'checks/solver.outputs.log').read_text('utf8').splitlines()==results['automatic']['answers'],'recorded search')
    print('PASS content hashes',len(seen),'checks',len(t),'certificate kinds',len(results['kinds']))
    return t,results
def lint(text,count):
    sets=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text)
    require(len(sets)==count and all(set(s.split(', '))<={'propext','Classical.choice','Quot.sound'} for s in sets),'axiom report')
    require('sorryAx' not in text and 'warning:' not in text,'unexpected warning')
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--verify-only',action='store_true')
    ap.add_argument('--bin',type=Path)
    ap.add_argument('--packages',type=Path)
    args=ap.parse_args()
    tests,report=integrity()
    if args.verify_only:return
    if not args.bin or not args.packages:ap.error('supply Lean bin and .lake/packages directories')
    tool=args.bin.resolve()
    lean=tool/('lean.exe' if os.name=='nt' else 'lean')
    checker=tool/('leanchecker.exe' if os.name=='nt' else 'leanchecker')
    libs=[d/'.lake/build/lib/lean' for d in sorted(args.packages.resolve().iterdir()) if d.is_dir() and (d/'.lake/build/lib/lean').is_dir()]
    require(any((j/'Mathlib.olean').is_file() for j in libs),'Mathlib 4.35.0')
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        for p in src.glob('*.lean'):shutil.copyfile(p,w/p.name)
        shutil.copyfile(src/'candidate.py',w/'candidate.py')
        for sub in ['search','fixtures']:shutil.copytree(src/sub,w/sub)
        e=os.environ.copy();e['LEAN_NUM_THREADS']='1'
        e['LEAN_PATH']=os.pathsep.join(map(str,[w,*libs]))
        e['PATH']=str(Path(sys.executable).resolve().parent)+os.pathsep+e.get('PATH','')
        def run(cmd):
            r=subprocess.run(cmd,env=e,cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            s=r.stdout.decode('utf8','replace')
            if r.returncode:raise RuntimeError(s[:3000] or str(r.returncode))
            return s
        require('4.35.0' in run([lean,'--version']),'Lean 4.35.0')
        cmds=[lean,'-j','1','-DwarningAsError=true']
        for mod in ('VerifiedCore','VerifiedProgram','Main','Solve'):
            print('Checking',mod,flush=True)
            out=run(cmds+['-o',mod+'.olean',mod+'.lean'])
            if mod=='VerifiedProgram':lint(out,20)
            run([checker,mod])
        lint(run(cmds+['PrintSolver.lean']),2)
        files=[str(Path('fixtures')/row[key]) for row in tests for key in ('p','c')]
        ans=run(cmds+['--run','Main.lean',*files]).splitlines()
        require(ans==[x['expect'] for x in tests],'CLI output changed')
        post=report['automatic']
        auto=run(cmds+['--run','Solve.lean',*post['files']]).splitlines()
        require(auto==post['answers'],'single-input output changed')
        print('PASS rebuilt 4 modules, checked 22 theorem dependencies, both CLIs')
if __name__=='__main__':main()
