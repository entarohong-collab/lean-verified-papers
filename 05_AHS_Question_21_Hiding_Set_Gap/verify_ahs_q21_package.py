"""Self-Contained Verifier for Package 05 (Averkov-Hojny-Schymura Open Question 21).

1. Compiles and `leanchecker`-verifies all 9 Lean 4.35.0 modules under `sources/lean/`
   (`Q21Data` .. `Q21Thm2`) with `-DwarningAsError=true`, `--tstack=400000`, standard axioms only,
   and zero forbidden tokens.
2. Runs the bundled exact-rational stdlib script `sources/python/verify_q21.py` (Facts A, B, C).
Defaults to writing build artifacts into `%TEMP%` without modifying any file in the package.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent
LEAN_SRC = PKG_DIR / "sources" / "lean"
PY_SRC = PKG_DIR / "sources" / "python" / "verify_q21.py"
DEFAULT_OUT = Path(tempfile.mkdtemp(prefix="audit_ahs_q21_"))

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
ORDER = [
    "Q21Data",
    "Q21Win",
    "Q21Core",
    "Q21Main",
    "Q21Ext",
    "Q21Band2",
    "Q21Count2",
    "Q21HChi",
    "Q21Thm2",
]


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


def main() -> None:
    t0 = time.time()
    write_in_place = "--write-in-place" in sys.argv
    audit_path = (PKG_DIR if write_in_place else DEFAULT_OUT) / "audit_ahs_q21_package.json"
    raw_entries = list(_DEFAULT_LEAN_PATHS)

    build_dir = DEFAULT_OUT / "build"
    build_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build_dir)] + raw_entries)

    mods_res = []
    for m in ORDER:
        src_p = LEAN_SRC / f"{m}.lean"
        olean_p = build_dir / f"{m}.olean"
        t1 = time.time()
        c = subprocess.run(
            [str(LEAN_EXE), "-DwarningAsError=true", "-o", str(olean_p), f"{m}.lean"],
            cwd=str(LEAN_SRC),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            timeout=900,
        )
        c_sec = round(time.time() - t1, 2)
        if c.returncode != 0:
            raise RuntimeError(f"Compile failed for {m}:\n{c.stdout}\n{c.stderr}")
        t2 = time.time()
        lc = subprocess.run(
            [str(LEANCHK_EXE), "--tstack=400000", m],
            cwd=str(LEAN_SRC),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            timeout=900,
        )
        lc_sec = round(time.time() - t2, 2)
        if lc.returncode != 0:
            raise RuntimeError(f"leanchecker failed for {m}:\n{lc.stdout}\n{lc.stderr}")
        amap = parse_axioms(c.stdout)
        bad = {d: [a for a in axs if a not in ALLOWED_AXIOMS] for d, axs in amap.items() if any(a not in ALLOWED_AXIOMS for a in axs)}
        forb = check_forbidden(src_p)
        mods_res.append({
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

    py_t0 = time.time()
    py_r = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(PY_SRC)], capture_output=True, text=True, timeout=300)
    py_ok = (
        py_r.returncode == 0
        and "(48, Fraction(2, 1), 32)" in py_r.stdout
        and "6416" in py_r.stdout
    )

    all_ok = len(mods_res) == 9 and all(x["ok"] for x in mods_res) and py_ok
    payload = {
        "package": "05_AHS_Question_21_Hiding_Set_Gap",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "toolchain": "leanprover/lean4:v4.35.0",
        "self_contained_sources": True,
        "all_verified": all_ok,
        "total_lean_modules_verified": len(mods_res),
        "verify_q21_py": {
            "rc": py_r.returncode,
            "sec": round(time.time() - py_t0, 2),
            "stdout": py_r.stdout.strip(),
            "ok": py_ok,
        },
        "modules": mods_res,
        "elapsed_total_sec": round(time.time() - t0, 2),
    }
    audit_path.write_bytes((json.dumps(payload, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    print(f"AHS Q21 FULL 9-MODULE AUDIT PASSED: {all_ok} | Modules={len(mods_res)}/9 | verify_q21={py_ok} | Elapsed={payload['elapsed_total_sec']}s")
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
