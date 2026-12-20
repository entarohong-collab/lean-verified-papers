"""Self-Contained Full-Lean Verifier for Package 01 (Lubin-Vielma-Zadik Questions 1 & 3, 29 Lean modules).

Compiles and `leanchecker`-verifies all 29 bundled Lean 4.35.0 modules under `sources/`
with `-DwarningAsError=true`, `--tstack=400000`, standard axioms only, and zero forbidden tokens.
Defaults to building into `%TEMP%` without modifying any file in the package.
Pass `--write-in-place` only to update `audit_micp_full_package.json`.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent
SRC_DIR = PKG_DIR / "sources"
DEFAULT_OUT = Path(tempfile.mkdtemp(prefix="audit_micp_full_"))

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

V2_ORDER = ["FiniteCriteriaV2", "StairBridge", "Paper1AStair"]
SC_ORDER = ["SlowColors", "MICPLemmaL", "SlowAllD", "Paper1ASlow"]
Q1_ORDER = [
    "ExternalTests",
    "SharpLoss",
    "ConvexRanks",
    "ConvexConsequences",
    "TableLink",
    "PellMidpoint",
    "PellBands",
    "TwoColor",
    "Standalone",
    "Paper1AClaims",
    "Paper1AQ1Bridge",
]
Q3_MOD_ORDER = ["Diameter", "StrictGrowth", "SharpDiameter", "Threshold", "SqrtBound"]
Q3_STD_ORDER = ["Standalone", "PaperCheck", "EuclideanCheck", "UnclosedCone", "Paper1BClaims", "EuclidDirect"]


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


def compile_group(
    group: str,
    files: list[tuple[str, Path]],
    extra_build_dirs: list[Path],
    raw_entries: list[str],
    out_root: Path,
) -> list[dict]:
    work_src = out_root / f"{group}_src"
    build_dir = out_root / group
    work_src.mkdir(parents=True, exist_ok=True)
    build_dir.mkdir(parents=True, exist_ok=True)
    for mod_name, src_path in files:
        shutil.copy2(src_path, work_src / f"{mod_name}.lean")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build_dir)] + [str(d) for d in extra_build_dirs] + raw_entries)
    results = []
    for mod_name, src_path in files:
        olean_path = build_dir / f"{mod_name}.olean"
        t0 = time.time()
        c = subprocess.run(
            [str(LEAN_EXE), "-DwarningAsError=true", "-o", str(olean_path), f"{mod_name}.lean"],
            cwd=str(work_src),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            timeout=900,
        )
        c_sec = round(time.time() - t0, 2)
        if c.returncode != 0:
            raise RuntimeError(f"[{group}] Compile failed for {mod_name}:\n{c.stdout}\n{c.stderr}")
        t1 = time.time()
        lc = subprocess.run(
            [str(LEANCHK_EXE), "--tstack=400000", mod_name],
            cwd=str(work_src),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            timeout=900,
        )
        lc_sec = round(time.time() - t1, 2)
        if lc.returncode != 0:
            raise RuntimeError(f"[{group}] leanchecker failed for {mod_name}:\n{lc.stdout}\n{lc.stderr}")
        amap = parse_axioms(c.stdout)
        bad = {d: [a for a in axs if a not in ALLOWED_AXIOMS] for d, axs in amap.items() if any(a not in ALLOWED_AXIOMS for a in axs)}
        forb = check_forbidden(src_path)
        results.append({
            "group": group,
            "module": mod_name,
            "source_rel": src_path.relative_to(PKG_DIR).as_posix(),
            "sha256": sha256_file(src_path),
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


def main() -> None:
    t0 = time.time()
    write_in_place = "--write-in-place" in sys.argv
    audit_path = (PKG_DIR if write_in_place else DEFAULT_OUT) / "audit_micp_full_package.json"
    raw_entries = list(_DEFAULT_LEAN_PATHS)

    v2_res = compile_group("v2", [(m, SRC_DIR / f"{m}.lean") for m in V2_ORDER], [], raw_entries, DEFAULT_OUT)
    sc_res = compile_group("slowcolors", [(m, SRC_DIR / "SlowColors" / f"{m}.lean") for m in SC_ORDER], [], raw_entries, DEFAULT_OUT)
    q1_res = compile_group("q1", [(m, SRC_DIR / "Q1" / f"{m}.lean") for m in Q1_ORDER], [DEFAULT_OUT / "v2"], raw_entries, DEFAULT_OUT)
    q3m_res = compile_group("q3_mod", [(m, SRC_DIR / "Q3" / f"{m}.lean") for m in Q3_MOD_ORDER], [], raw_entries, DEFAULT_OUT)
    q3s_res = compile_group("q3_std", [(m, SRC_DIR / "Q3" / f"{m}.lean") for m in Q3_STD_ORDER], [], raw_entries, DEFAULT_OUT)

    all_mods = v2_res + sc_res + q1_res + q3m_res + q3s_res
    all_verified = len(all_mods) == 29 and all(m["ok"] for m in all_mods)
    payload = {
        "package": "01_MICP_Questions_1_and_3_Full_Lean",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "toolchain": "leanprover/lean4:v4.35.0",
        "self_contained_sources": True,
        "all_verified": all_verified,
        "total_lean_modules_verified": len(all_mods),
        "modules": all_mods,
        "elapsed_total_sec": round(time.time() - t0, 2),
    }
    audit_path.write_bytes((json.dumps(payload, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    print(f"MICP FULL 29-MODULE AUDIT PASSED: {all_verified} | Modules={len(all_mods)}/29 | Elapsed={payload['elapsed_total_sec']}s")
    if not all_verified:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
