"""Self-Contained Full-Lean Verifier for Package 03 (SL2(F5) Spin Powers & Legendre Stride, 51 Lean modules).

1. Compiles and `leanchecker`-verifies all 29 Paper 3A (`SL2(F5)`) modules, all 20 Paper 3B (`Stride*.lean`) modules,
   and the 2 companion modules (`TraceFrameOptimal.lean`, `TwistFiveVerified.lean`) = 51 Lean 4.35.0 modules total.
2. Executes both bundled independent Python scripts (`sources/python/spin.py` and `cyclic_check.py`).
3. Recomputes the exact headerless ASCII table (`184` primes, `110,092` pairs, SHA-256 `2166989580c5585d...`).
Defaults to writing build artifacts into `%TEMP%` without mutating any package file.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent
SRC_DIR = PKG_DIR / "sources"
DEFAULT_OUT = Path(tempfile.mkdtemp(prefix="audit_pkg03_full_"))

import shutil


def _resolve_lean_env(pkg_dir: Path) -> tuple[Path, Path, list[str]]:
    exe = ".exe" if os.name == "nt" else ""
    rel_lean = Path(".elan") / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / f"lean{exe}"
    rel_chk = Path(".elan") / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / f"leanchecker{exe}"
    roots = [Path.home(), *pkg_dir.parents]
    lean_exe = Path(os.environ["LEAN_EXE"]) if os.environ.get("LEAN_EXE") else next(
        (r / rel_lean for r in roots if (r / rel_lean).exists()),
        Path(shutil.which("lean") or f"lean{exe}"),
    )
    chk_exe = Path(os.environ["LEANCHK_EXE"]) if os.environ.get("LEANCHK_EXE") else next(
        (r / rel_chk for r in roots if (r / rel_chk).exists()),
        Path(shutil.which("leanchecker") or f"leanchecker{exe}"),
    )
    if os.environ.get("LEAN_PATH"):
        entries = [e.strip() for e in os.environ["LEAN_PATH"].split(os.pathsep) if e.strip()]
    elif os.environ.get("LEAN_PATH_FILE"):
        raw = Path(os.environ["LEAN_PATH_FILE"]).read_text(encoding="utf-8").strip()
        entries = [e.strip() for e in re.split(r"[;:]+" if os.name != "nt" else r"[;]+", raw) if e.strip()]
    else:
        rel_pf = Path("shared_mathlib_v435") / "pure_mathlib_lean_path_v435.txt"
        pf = next((r / rel_pf for r in pkg_dir.parents if (r / rel_pf).exists()), None)
        if pf is not None:
            raw = pf.read_text(encoding="utf-8").strip()
            entries = [e.strip() for e in raw.split(";") if e.strip()]
        else:
            raw = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
            entries = [e.strip() for e in raw.split(os.pathsep) if e.strip()]
    return lean_exe, chk_exe, entries


LEAN_EXE, LEANCHK_EXE, _DEFAULT_LEAN_PATHS = _resolve_lean_env(PKG_DIR)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("axiom", r"\baxiom\b"),
    ("unsafe", r"\bunsafe\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("extern", r"@\[\s*extern\b|\bextern\s+\""),
    ("bv_decide", r"\bbv_decide\b"),
    ("skipKernelTC", r"\bskipKernelTC\b"),
]
EXPECTED_STRIDE_SHA = "2166989580c5585deb6af87392ec219269e4ab57713e8643db36e33cd46ee19e"


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse_axioms(stdout: str) -> dict[str, list[str]]:
    res: dict[str, list[str]] = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout, flags=re.DOTALL):
        res[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", stdout):
        res[m.group(1)] = []
    return res


def check_forbidden(src_path: Path) -> list[str]:
    text = src_path.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    code = re.sub(r"--.*$", "", code, flags=re.MULTILINE)
    return [name for name, pat in FORBIDDEN_PATTERNS if re.search(pat, code)]


def topo_compile_dir(group: str, root: Path, raw_entries: list[str], out_root: Path) -> list[dict]:
    build_dir = out_root / group
    build_dir.mkdir(parents=True, exist_ok=True)
    mods: dict[str, Path] = {}
    rel_no_ext: dict[str, str] = {}
    for p in sorted(root.rglob("*.lean")):
        r = p.relative_to(root).as_posix()[:-5]
        m = r.replace("/", ".")
        mods[m] = p
        rel_no_ext[m] = r
        (build_dir / r).parent.mkdir(parents=True, exist_ok=True)
    deps = {
        m: [
            ln.split()[1]
            for ln in mods[m].read_text(encoding="utf-8").splitlines()
            if ln.startswith("import ") and ln.split()[1] in mods
        ]
        for m in mods
    }
    order: list[str] = []
    seen: set[str] = set()

    def visit(m: str) -> None:
        if m in seen:
            return
        seen.add(m)
        for d in deps[m]:
            visit(d)
        order.append(m)

    for m in sorted(mods):
        visit(m)

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build_dir)] + raw_entries)
    results = []
    for m in order:
        src_p = mods[m]
        rel_lean = src_p.relative_to(root).as_posix()
        olean_p = build_dir / f"{rel_no_ext[m]}.olean"
        t0 = time.time()
        c = subprocess.run(
            [str(LEAN_EXE), "-DwarningAsError=true", "-o", str(olean_p), rel_lean],
            cwd=str(root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            timeout=1200,
        )
        c_sec = round(time.time() - t0, 2)
        if c.returncode != 0:
            raise RuntimeError(f"[{group}] Compile failed for {m}:\n{c.stdout}\n{c.stderr}")
        t1 = time.time()
        lc = subprocess.run(
            [str(LEANCHK_EXE), "--tstack=400000", m],
            cwd=str(root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            timeout=1200,
        )
        lc_sec = round(time.time() - t1, 2)
        if lc.returncode != 0:
            raise RuntimeError(f"[{group}] leanchecker failed for {m}:\n{lc.stdout}\n{lc.stderr}")
        amap = parse_axioms(c.stdout)
        bad = {d: [a for a in axs if a not in ALLOWED_AXIOMS] for d, axs in amap.items() if any(a not in ALLOWED_AXIOMS for a in axs)}
        forb = check_forbidden(src_p)
        results.append({
            "group": group,
            "module": m,
            "source_rel": src_p.relative_to(PKG_DIR).as_posix(),
            "sha256": sha256_file(src_p),
            "compile_rc": c.returncode,
            "compile_sec": c_sec,
            "leanchecker_rc": lc.returncode,
            "leanchecker_sec": lc_sec,
            "audited_decls": len(amap),
            "non_standard_axioms": bad,
            "forbidden_tokens": forb,
            "ok": (c.returncode == 0 and lc.returncode == 0 and not bad and not forb),
        })
    return results


def verify_stride_table_pure_python() -> dict:
    limit = 2600
    sieve = bytearray([1]) * (limit + 1)
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            for k in range(i * i, limit + 1, i):
                sieve[k] = 0
    ps = [p for p in range(5, limit + 1, 4) if sieve[p]]
    sha = hashlib.sha256()
    total_pairs = 0
    failures = []
    for p in ps:
        chi = [-1] * p
        chi[0] = 0
        for x in range(1, (p + 1) // 2):
            chi[(x * x) % p] = 1
        s = [0] * p
        acc = 0
        for x in range(p):
            acc += chi[x]
            s[x] = acc
        vals = []
        for h in range(1, (p + 1) // 2):
            t = 0
            mn = 0
            mx = 0
            idx = 0
            for _ in range(1, p):
                idx += h
                if idx >= p:
                    idx -= p
                t += s[idx]
                if t < mn:
                    mn = t
                if t > mx:
                    mx = t
            v = mx - mn
            vals.append(v)
            sha.update(f"{p},{h},{v}\n".encode("ascii"))
            total_pairs += 1
        if p > 5 and any(v >= vals[0] for v in vals[1:]):
            failures.append(p)
    digest = sha.hexdigest()
    return {
        "primes": len(ps),
        "pairs": total_pairs,
        "sha256": digest,
        "matches_canonical": digest == EXPECTED_STRIDE_SHA,
        "failures": failures,
        "ok": len(ps) == 184 and total_pairs == 110092 and digest == EXPECTED_STRIDE_SHA and not failures,
    }


def main() -> None:
    t0 = time.time()
    write_in_place = "--write-in-place" in sys.argv
    audit_path = (PKG_DIR if write_in_place else DEFAULT_OUT) / "audit_spin_and_stride_full_package.json"
    raw_entries = list(_DEFAULT_LEAN_PATHS)

    comp_res = topo_compile_dir("companion", SRC_DIR / "companion", raw_entries, DEFAULT_OUT)
    p3a_res = topo_compile_dir("paper3a", SRC_DIR / "paper3a", raw_entries, DEFAULT_OUT)
    p3b_res = topo_compile_dir("paper3b", SRC_DIR / "paper3b", raw_entries, DEFAULT_OUT)

    sp1 = subprocess.run([sys.executable, "-I", "-B", str(SRC_DIR / "python" / "spin.py")], capture_output=True, text=True, timeout=180)
    sp2 = subprocess.run([sys.executable, "-I", "-B", str(SRC_DIR / "python" / "cyclic_check.py")], capture_output=True, text=True, timeout=180)
    py_ok = sp1.returncode == 0 and sp2.returncode == 0 and "17981900" in sp1.stdout and "17981900" in sp2.stdout
    stride_py = verify_stride_table_pure_python()

    all_mods = comp_res + p3a_res + p3b_res
    all_ok = len(all_mods) == 51 and all(m["ok"] for m in all_mods) and py_ok and stride_py["ok"]
    payload = {
        "package": "03_SL2F5_Spin_and_Legendre_Stride_Full_Lean",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "toolchain": "leanprover/lean4:v4.35.0",
        "self_contained_sources": True,
        "all_verified": all_ok,
        "total_lean_modules_verified": len(all_mods),
        "python_dual_sl2f5_ok": py_ok,
        "python_stride_110092_ok": stride_py,
        "modules": all_mods,
        "elapsed_total_sec": round(time.time() - t0, 2),
    }
    audit_path.write_bytes((json.dumps(payload, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    print(f"PKG03 FULL 51-MODULE AUDIT PASSED: {all_ok} | Modules={len(all_mods)}/51 | Elapsed={payload['elapsed_total_sec']}s")
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
