"""Recheck receipts, or rebuild in a fresh temporary directory using stock Lean."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CHECKS = ROOT / 'checks'
DEPS = ['Tiles', 'Core', 'Bridge', 'Defs', 'Parallel', 'Prop9', 'Main']
EXTRA = {'ProofExtensions': ('',79), 'Interior': ('interior-',3), 'AHS20': ('q-',406), 'TapeNP': ('tape-',58), 'SingleTape': ('single-',192)}
NAMES = DEPS + list(EXTRA)
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def lines(path):
    return path.read_text(encoding='utf-8-sig').splitlines()

def doc(name):
    return json.loads((CHECKS / (name + '.json')).read_bytes())

def source(name):
    return (ROOT if name in EXTRA else ROOT / 'sources') / (name + '.lean')

def profiles(log):
    found = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        require(name not in found, 'duplicate axiom report for ' + name)
        found[name] = [x.strip() for x in values.split(',') if x.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        require(name not in found, 'duplicate axiom report for ' + name)
        found[name] = []
    require(all(set(x) <= ALLOWED for x in found.values()), 'unexpected axiom')
    return found

def receipts():
    files = set()
    for row in lines(ROOT / 'SHA256SUMS.txt'):
        key, rel = row.split('  ', 1)
        require(re.fullmatch('[a-f0-9]{64}', key) and rel not in files, 'bad manifest')
        f = (ROOT / rel).resolve()
        require(ROOT in f.parents and digest(f) == key, 'mismatch ' + rel)
        files.add(rel)
    for rel in ('Paper4.tex', 'Paper4.pdf', 'checks/pdf-audit.json', 'checks/proof-index.json', 'replay.py', 'README.md'):
        require(rel in files, 'missing from manifest ' + rel)
    primary = doc('verification')
    index = doc('proof-index')
    require(len(index) == sum(n for _,n in EXTRA.values()), 'index count')
    out = {}
    for label, (prefix, total) in EXTRA.items():
        v = doc(prefix+'verification')
        require(v['name'] == label and '4.35.0' in v['version'], 'version')
        if label in ('AHS20','TapeNP','SingleTape'):
            want = dict(primary['deps'])
            for u, e in [('ProofExtensions', primary),('Interior', doc('interior-verification'))]:
                want[u] = {'lean': e['sha256'], 'olean': e['olean_sha256']}
            if label in ('TapeNP','SingleTape'):
                prior = doc('q-verification')
                want['AHS20'] = {'lean': prior['sha256'], 'olean': prior['olean_sha256']}
            if label == 'SingleTape':
                prior = doc('tape-verification')
                want['TapeNP'] = {'lean': prior['sha256'], 'olean': prior['olean_sha256']}
            require(want == v['deps'], 'dependency fingerprints')
        else:
            require(v['deps'] == primary['deps'], 'dependency receipt')
        if label == 'Interior':
            require(v['imports'] == {'ProofExtensions': primary['olean_sha256']}, 'import receipt')
        for n in DEPS+[label]:
            path = source(n)
            require(path.relative_to(ROOT).as_posix() in files, 'missing from manifest ' + n)
            want = v['deps'][n]['lean'] if n in v['deps'] else v['sha256']
            require(digest(path) == want, 'source mismatch ' + n)
        for step in ['compile','checker']:
            entry = v[step]
            require(entry['exit'] == 0 and entry['log_sha256'] == digest(CHECKS / (prefix+step+'.log')), step)
        require('-DwarningAsError=true' in v['compile']['command'], 'warnings')
        require(v['checker']['command'][-1] == label, 'wrong checker target')
        log = (CHECKS / (prefix+'compile.log')).read_text(encoding='utf8')
        ax = profiles(log)
        require(ax == doc(prefix+'axioms'), 'profiles mismatch')
        text = lines(source(label))
        queries = [s.split()[2] for s in text if s.startswith('#print axioms ')]
        require(len(queries) == len(ax) == v['public_proofs'] == total and set(queries) == set(ax), 'theorem list')
        rows = [x for x in index if x['file'] == label+'.lean']
        require(len(rows) == total and {x['name'] for x in rows} == set(ax), 'index list')
        for x in rows:
            short = x['name'].split('.')[-1]
            require(re.search(r'(?:theorem|lemma) (?:[A-Za-z0-9_]+\.)*'+re.escape(short)+r'(?=\s|$)', text[x['line']-1]), 'line ' + short)
        out[label] = ax
    for n, row in doc('pdf-audit').items():
        for suffix, key in [('.pdf','pdf_sha'),('.tex','source_sha')]:
            manuscript = 'Paper'+n+suffix
            if manuscript in files:
                require(digest(ROOT / manuscript) == row[key], 'paper digest')
    print('Receipts OK:', len(files), 'file hashes, 7 base modules, 738 axiom reports.')
    return out

def run(args, cwd, env):
    print('+', *args, flush=True)
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding='utf8', errors='replace')
    print(proc.stdout, end='', flush=True)
    proc.check_returncode()
    return proc.stdout

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify-only', action='store_true', help='check recorded files and logs without invoking Lean')
    parser.add_argument('--bin', type=Path, help='directory containing stock lean and leanchecker')
    parser.add_argument('--packages', type=Path, help='built Mathlib workspace .lake/packages directory')
    a = parser.parse_args()
    if not a.verify_only and (not a.bin or not a.packages):
        parser.error('supply both --bin and --packages, or use --verify-only')
    expected = receipts()
    if a.verify_only:
        print('Static verification only. No Lean process was started.')
        return
    ext = '.exe' if os.name == 'nt' else ''
    lean = a.bin.resolve() / ('lean'+ext)
    checker = a.bin.resolve() / ('leanchecker'+ext)
    lib = [a.packages.resolve() / name / '.lake/build/lib/lean' for name in doc('package-revisions')]
    lib = [p for p in lib if p.is_dir()]
    require(any((p / 'Mathlib.olean').is_file() for p in lib), 'Mathlib.olean not found')
    with tempfile.TemporaryDirectory(prefix='proof-extensions-') as td:
        tmp = Path(td)
        env = os.environ.copy()
        env['LEAN_NUM_THREADS'] = '1'
        env['LEAN_PATH'] = os.pathsep.join(map(str, [tmp, *lib]))
        require('version 4.35.0,' in run([lean, '--version'],tmp,env), 'use Lean 4.35.0')
        for name in NAMES:
            src = source(name)
            shutil.copyfile(src, tmp / src.name)
            require(digest(src) == digest(tmp/src.name), 'copy mismatch')
            log = run([lean, '-j', '1', '-DwarningAsError=true', '-o', name+'.olean', src.name], tmp, env)
            if name in EXTRA:
                require(profiles(log) == expected[name], 'axiom list differs after compilation')
                run([checker, name], tmp, env)
    print('Fresh Lean build and extension replay OK.')

if __name__ == '__main__':
    main()
