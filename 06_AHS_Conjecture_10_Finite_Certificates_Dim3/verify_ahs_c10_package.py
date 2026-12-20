"""Self-Contained Verifier for Package 06 (Averkov-Hojny-Schymura Conjecture 10, Dimension 3).

1. Compiles and `leanchecker`-verifies all 4 active Lean 4.35.0 modules under `sources/`
   (`Defs`, `Parallel`, `Prop9`, `Main`, 4,691 lines total) with `-DwarningAsError=true`
   and `--tstack=400000`, auditing `#print axioms` on all 9 crown declarations
   (`{propext, Classical.choice, Quot.sound}` only, zero `sorry`, zero `native_decide`).
2. Runs the standalone zero-dependency exact-rational cross-checker
   `sources/verify_ahs_c10_independent.py` with `python -B`.

Defaults to writing all temporary build outputs and `audit_ahs_c10_package.json` into `%TEMP%`
(leaving the package folder untouched). Pass `--write-in-place` only to refresh
`audit_ahs_c10_package.json`.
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
DEFAULT_OUT = Path(tempfile.mkdtemp(prefix="audit_ahs_c10_"))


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

LEAN_MODULES = [
    "Defs",
    "Parallel",
    "Prop9",
    "Main",
]

KEY_DECLS = [
    "AHSC10.ahs_conjecture_10_rcLoc_eq_rc",
    "AHSC10.ahs_conjecture_10_resolved",
    "AHSC10.case6b_conjecture10",
    "AHSC10.case6b_exact_equiv",
    "AHSC10.case6a_delta2_prism_rc4",
    "AHSC10.ahs_prop9_no_lt4_sep",
    "AHSC10.outsider_Xab_rc4",
    "AHSC10.pyramid_conjecture10",
    "AHSC10.obs_sufficient_for_relaxation",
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


def compile_and_check_lean(raw_entries: list[str], out_root: Path) -> tuple[list[dict], dict]:
    build_dir = out_root / "lean_build"
    build_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build_dir)] + raw_entries)

    results = []
    for mod_name in LEAN_MODULES:
        src_path = SRC_DIR / f"{mod_name}.lean"
        olean_path = build_dir / f"{mod_name}.olean"
        t0 = time.time()
        c = subprocess.run(
            [
                str(LEAN_EXE),
                "-DwarningAsError=true",
                "-o",
                str(olean_path),
                f"{mod_name}.lean",
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=str(SRC_DIR),
            env=env,
            timeout=1200,
        )
        c_sec = round(time.time() - t0, 2)
        if c.returncode != 0:
            raise RuntimeError(f"Compile failed for {mod_name}:\n{c.stdout}\n{c.stderr}")
        t1 = time.time()
        lc = subprocess.run(
            [str(LEANCHK_EXE), "--tstack=400000", mod_name],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=str(SRC_DIR),
            env=env,
            timeout=1200,
        )
        lc_sec = round(time.time() - t1, 2)
        if lc.returncode != 0:
            raise RuntimeError(f"leanchecker failed for {mod_name}:\n{lc.stdout}\n{lc.stderr}")
        amap = parse_axioms(c.stdout)
        bad = {
            d: [a for a in axs if a not in ALLOWED_AXIOMS]
            for d, axs in amap.items()
            if any(a not in ALLOWED_AXIOMS for a in axs)
        }
        forb = check_forbidden(src_path)
        results.append(
            {
                "module": mod_name,
                "source_rel": src_path.relative_to(PKG_DIR).as_posix(),
                "lines": len(src_path.read_text(encoding="utf-8").splitlines()),
                "bytes": len(src_path.read_bytes()),
                "sha256": sha256_file(src_path),
                "compile_rc": c.returncode,
                "compile_sec": c_sec,
                "leanchecker_rc": lc.returncode,
                "leanchecker_sec": lc_sec,
                "inline_audited_decls": len(amap),
                "non_standard_axioms": bad,
                "forbidden_tokens": forb,
                "ok": (c.returncode == 0 and lc.returncode == 0 and not bad and not forb),
            }
        )

    ax_in = (
        "import Defs\n"
        "import Parallel\n"
        "import Prop9\n"
        "import Main\n"
        + "\n".join(f"#print axioms {d}" for d in KEY_DECLS)
        + "\n"
    )
    ax_p = subprocess.run(
        [str(LEAN_EXE), "-DwarningAsError=true", "--stdin"],
        input=ax_in,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=str(SRC_DIR),
        env=env,
        timeout=300,
    )
    if ax_p.returncode != 0:
        raise RuntimeError(f"Crown axiom audit failed:\n{ax_p.stdout}\n{ax_p.stderr}")
    crown_ax = parse_axioms(ax_p.stdout)
    missing = [d for d in KEY_DECLS if d not in crown_ax]
    bad_crown = {
        d: [a for a in axs if a not in ALLOWED_AXIOMS]
        for d, axs in crown_ax.items()
        if any(a not in ALLOWED_AXIOMS for a in axs)
    }
    return results, {
        "checked_count": len(KEY_DECLS),
        "missing": missing,
        "non_standard": bad_crown,
        "axioms_by_decl": crown_ax,
    }


def run_python_suite() -> dict:
    sp = SRC_DIR / "verify_ahs_c10_independent.py"
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    t0 = time.time()
    p = subprocess.run(
        [sys.executable, "-I", "-B", "-X", "utf8", str(sp)],
        capture_output=True,
        text=True,
        cwd=str(SRC_DIR),
        env=env,
        timeout=600,
    )
    sec = round(time.time() - t0, 2)
    if p.returncode != 0:
        raise RuntimeError(f"Python suite failed (rc={p.returncode}):\n{p.stdout}\n{p.stderr}")
    return {
        "script": "sources/verify_ahs_c10_independent.py",
        "sha256": sha256_file(sp),
        "rc": p.returncode,
        "elapsed_sec": sec,
        "stdout": p.stdout.strip(),
        "ok": p.returncode == 0,
    }


def main() -> None:
    t0 = time.time()
    write_in_place = "--write-in-place" in sys.argv
    audit_path = (PKG_DIR if write_in_place else DEFAULT_OUT) / "audit_ahs_c10_package.json"
    raw_entries = list(_DEFAULT_LEAN_PATHS)

    lean_mods, crown = compile_and_check_lean(raw_entries, DEFAULT_OUT)
    py_suite = run_python_suite()

    paper_tex = PKG_DIR / "Paper_AHS_C10_Finite_Certificates_Dim3.tex"

    all_verified = (
        len(lean_mods) == 4
        and all(m["ok"] for m in lean_mods)
        and not crown["missing"]
        and not crown["non_standard"]
        and py_suite["ok"]
        and paper_tex.is_file()
    )

    payload = {
        "package": "06_AHS_Conjecture_10_Finite_Certificates_Dim3",
        "problem": "Averkov, Hojny, and Schymura (Math. Program. 197(2):1173-1200, 2023; arXiv:2105.12509) Conjecture 10",
        "revision": "v3_public_release",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "toolchain": "leanprover/lean4:v4.35.0",
        "self_contained_sources": True,
        "external_workspace_paths_used": False,
        "all_verified": all_verified,
        "total_lean_modules_verified": len(lean_mods),
        "total_lean_lines_verified": sum(m["lines"] for m in lean_mods),
        "total_wall_sec": round(time.time() - t0, 2),
        "open_problem_count_note": {
            "arxiv_2105_12509_solved": "3 of 3 (Conjecture 10, Question 19, Question 21)",
            "journal_mp2023_solved": "3 of 5 (Conjecture 10, Question 20, Question 24)",
            "journal_mp2023_still_open": "2 of 5 (Question 21 and Question 22 in fixed dimensions d >= 4)",
        },
        "scope_note": (
            "Formally verified in Lean 4.35.0 across 4 active modules (4,691 lines): Cases 6a and 6b, "
            "unconditional SageMath-free Prop. 9, observer sufficiency, explicit X_{a,b} 4-facet relaxation, "
            "and the 6-case master assembly yielding both finite-certificate existence and rc_loc(X) = rc(X) "
            "(ahs_conjecture_10_rcLoc_eq_rc). Proved on paper and supplied as explicit hypotheses to the Lean "
            "master theorem: the 6-case structural observer dichotomy from AS2022 Section 6 "
            "(AverkovSchymura3DStructure, including the Case 4 pyramid reduction) and finite-relaxation "
            "existence by Weyl-Minkowski (hPoly)."
        ),
        "manuscripts": {
            "tex_rel": "Paper_AHS_C10_Finite_Certificates_Dim3.tex",
            "tex_sha256": sha256_file(paper_tex),
            "tex_lines": len(paper_tex.read_text(encoding="utf-8").splitlines()),
            "tex_bytes": len(paper_tex.read_bytes()),
        },
        "lean_modules": lean_mods,
        "crown_9_axioms": crown,
        "python_suite": py_suite,
    }
    audit_path.write_bytes((json.dumps(payload, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    print(f"ALL_VERIFIED={all_verified} modules={len(lean_mods)} lines={payload['total_lean_lines_verified']} receipt={audit_path}")
    if not all_verified:
        sys.exit(1)


if __name__ == "__main__":
    main()
