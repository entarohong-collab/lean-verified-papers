"""Local candidate generation only. The Lean caller performs every definitive check."""
from pathlib import Path
import sys, json
from runpy import run_path

def candidate(path):
    with path.open('rb') as f:
        data=f.read(2_000_001)
    if len(data)>2_000_000:
        return None
    u=run_path(str(Path(__file__).resolve().parent / 'search' / 'unified_verifier.py'))
    p=u['load_json_strict'](data.decode('utf-8'))
    c=u['solve_unified'](p)
    if c.get('kind')=='unknown':
        return None
    u['replay_unified'](p,c)
    blob=json.dumps(c,separators=(',',':'),ensure_ascii=True,allow_nan=False)
    if len(blob)<=2_000_000:
        return blob

if __name__=='__main__':
    try:
        cert=candidate(Path(sys.argv[1]))
    except Exception:
        cert=None
    if cert is None:
        sys.exit(1)
    sys.stdout.write(cert)
