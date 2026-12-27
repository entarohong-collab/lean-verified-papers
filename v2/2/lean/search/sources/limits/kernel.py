"""Compile each Lean file of this job in a fresh work folder, then re-check the module with leanchecker.
Same PC, same toolchain and prebuilt Mathlib as job 20261218T214928Z. Usage: kernel.py [--record]"""
from pathlib import Path
from datetime import datetime, timezone
import tempfile, os, hashlib, subprocess, json, re, sys, time
JOB = Path(__file__).resolve().parent.name
MATH = Path(__file__).resolve().parents[3]
A = MATH/'03_Proofs/finite-criteria'/JOB
V = MATH/'09_Verification/finite-criteria'/JOB
base = MATH/'95_LocalOnly/Lean/l435_923546b8'
bin_dir = base/'t/bin'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def run(name):
    src0 = A/(name+'.lean')
    text = src0.read_text(encoding='utf8')
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|ofReduceBool|run_tac|implemented_by)\b', text), name
    w = Path(tempfile.mkdtemp(prefix='kernel-', dir=MATH/'80_Work'))
    src = w/src0.name; src.write_bytes(src0.read_bytes())
    libs = sorted((base/'p/.lake/packages').glob('*/.lake/build/lib/lean'))
    env = dict(os.environ, LEAN_NUM_THREADS='2', LEAN_PATH=os.pathsep.join(map(str, [w, *libs])),
               PATH=str(bin_dir)+os.pathsep+os.environ['PATH'])
    def call(prog, args):
        t = time.monotonic()
        p = subprocess.run([str(bin_dir/(prog+'.exe')), *args], cwd=w, env=env, capture_output=True, timeout=1800)
        log = (p.stdout+p.stderr).decode('utf8', 'replace')
        print(prog, name, p.returncode, round(time.monotonic()-t, 1), flush=True)
        if p.returncode: raise RuntimeError(log[-2000:])
        return dict(prog=prog, rc=p.returncode, args=args, log=log, seconds=round(time.monotonic()-t, 2))
    a = call('lean', ['-j2', '-t0', '-DwarningAsError=true', '-o', name+'.olean', src.name])
    assert 'sorryAx' not in a['log']
    decls = re.findall(r'(?m)^#print axioms (\S+)', text)
    axioms = {}
    for d in decls:
        line = next(l for l in a['log'].splitlines() if "'"+d+"'" in l)
        axioms[d] = line
        assert set(re.findall(r'\b(propext|Classical\.choice|Quot\.sound|[A-Za-z_.]+)\b', line.split('axioms:')[-1])) <= {'propext', 'Classical.choice', 'Quot.sound'} or 'does not depend' in line, line
    b = call('leanchecker', [name])
    return dict(file=src0.name, sha256=sha(src0), olean=sha(w/(name+'.olean')), declarations=len(decls),
                axioms=axioms, runs=[a, b], workdir=str(w))
if __name__ == '__main__':
    ver = subprocess.run([str(bin_dir/'lean.exe'), '--version'], capture_output=True).stdout.decode().strip()
    out = dict(at=datetime.now(timezone.utc).isoformat(), lean=ver,
               scope='Same PC, same toolchain and prebuilt Mathlib. leanchecker re-checks only the named module. Not an independent implementation.',
               files=[run('LimitRows'), run('SlowColors')])
    if '--record' in sys.argv:
        (V/'kernel.json').write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding='utf8')
    print('PASS', sum(f['declarations'] for f in out['files']), 'declarations')
