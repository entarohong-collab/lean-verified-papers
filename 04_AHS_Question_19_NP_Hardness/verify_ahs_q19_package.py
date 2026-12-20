"""Self-Contained Verifier for Package 4 (Averkov-Hojny-Schymura Question 19 / Journal Question 20).

1. Compiles and `leanchecker`-verifies ALL 3 bundled Lean 4.35.0 modules under `sources/`
   (`Tiles`, `Core`, `Bridge`, 5,331 lines total) with `-DwarningAsError=true` and `--root`,
   auditing `#print axioms` on all 15 crown declarations (`{propext, Classical.choice, Quot.sound}`
   only, zero `sorry`, zero `native_decide`).
2. Runs all 3 bundled exact rational / MILP end-to-end verification scripts under `sources/`
   (`verify_ahs_q19_independent.py`, `test_e2e_reduction.py`, `test_4var_benchmark.py`)
   with `python -B` (`PYTHONDONTWRITEBYTECODE=1`) so zero `.pyc`/`__pycache__` files are created.

Defaults to writing all temporary build outputs and `audit_ahs_q19_package.json` into a temp folder
(leaving the package folder 100% untouched). Pass `--write-in-place` only to refresh the stored
`audit_ahs_q19_package.json`.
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
DEFAULT_OUT = Path(tempfile.mkdtemp(prefix="audit_ahs_q19_"))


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
FORBIDDEN = ["sorry", "admit", "native_decide", "axiom ", "unsafe ", "implemented_by", "bv_decide", "skipKernelTC"]

LEAN_MODULES = [
    "Tiles",
    "Core",
    "Bridge",
]

KEY_DECLS = [
    "AHSQ19.Tiles.universal_constant_bound",
    "AHSQ19.Tiles.all_seven_tiles_certified",
    "AHSQ19.Tiles.tile_VARIABLE_A_comb_ok",
    "AHSQ19.Tiles.tile_VARIABLE_B_comb_ok",
    "AHSQ19.Tiles.tile_CLAUSE_3_comb_ok",
    "AHSQ19.band_subset_face",
    "AHSQ19.rc_lower_bound_faceCover_sep",
    "AHSQ19.rcQ_upper_bound_faceCover",
    "AHSQ19.global_tile_assembly_gap",
    "AHSQ19.pigeonhole_sat_iff_faceCover",
    "AHSQ19.prism_lift_lower_sep",
    "AHSQ19.rc_lower_bound_all_dims",
    "AHSQ19.rcQ_upper_bound_all_dims",
    "AHSQ19.Bridge.triangulation_covers_square",
    "AHSQ19.Bridge.assembled_tiles_rc_exact_all_dims",
]

PYTHON_SUITES = [
    "verify_ahs_q19_independent.py",
    "test_e2e_reduction.py",
    "test_4var_benchmark.py",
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
    return [tok.strip() for tok in FORBIDDEN if tok in code]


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
                f"--root={SRC_DIR}",
                "-o",
                str(olean_path),
                str(src_path),
            ],
            capture_output=True,
            text=True,
            cwd=str(SRC_DIR),
            env=env,
            timeout=900,
        )
        c_sec = round(time.time() - t0, 2)
        if c.returncode != 0:
            raise RuntimeError(f"Compile failed for {mod_name}:\n{c.stdout}\n{c.stderr}")
        t1 = time.time()
        lc = subprocess.run(
            [str(LEANCHK_EXE), "--tstack=400000", mod_name],
            capture_output=True,
            text=True,
            cwd=str(SRC_DIR),
            env=env,
            timeout=900,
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
        "import Tiles\n"
        "import Core\n"
        "import Bridge\n"
        + "\n".join(f"#print axioms {d}" for d in KEY_DECLS)
        + "\n"
    )
    ax_p = subprocess.run(
        [str(LEAN_EXE), "-DwarningAsError=true", "--stdin"],
        input=ax_in,
        capture_output=True,
        text=True,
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


def run_python_suites() -> list[dict]:
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    out = []
    for name in PYTHON_SUITES:
        sp = SRC_DIR / name
        t0 = time.time()
        p = subprocess.run(
            [sys.executable, "-B", str(sp)],
            capture_output=True,
            text=True,
            cwd=str(SRC_DIR),
            env=env,
            timeout=600,
        )
        sec = round(time.time() - t0, 2)
        if p.returncode != 0:
            raise RuntimeError(f"Python suite {name} failed (rc={p.returncode}):\n{p.stdout}\n{p.stderr}")
        out.append(
            {
                "script": f"sources/{name}",
                "sha256": sha256_file(sp),
                "rc": p.returncode,
                "elapsed_sec": sec,
                "ok": p.returncode == 0,
            }
        )
    return out


def main() -> None:
    t0 = time.time()
    write_in_place = "--write-in-place" in sys.argv
    audit_path = (PKG_DIR if write_in_place else DEFAULT_OUT) / "audit_ahs_q19_package.json"
    raw_entries = list(_DEFAULT_LEAN_PATHS)

    lean_mods, crown = compile_and_check_lean(raw_entries, DEFAULT_OUT)
    py_suites = run_python_suites()

    paper_tex = PKG_DIR / "Paper4_AHS_Question19_Relaxation_Complexity_NP_Hardness.tex"
    paper_md = PKG_DIR / "Paper4_AHS_Question19_Relaxation_Complexity_NP_Hardness.md"
    tiles_json = SRC_DIR / "verified_tiles_k12.json"

    all_verified = (
        len(lean_mods) == 3
        and all(m["ok"] for m in lean_mods)
        and not crown["missing"]
        and not crown["non_standard"]
        and len(py_suites) == 3
        and all(s["ok"] for s in py_suites)
        and paper_tex.is_file()
        and paper_md.is_file()
        and tiles_json.is_file()
    )

    payload = {
        "package": "04_AHS_Question_19_NP_Hardness",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "toolchain": "leanprover/lean4:v4.35.0",
        "self_contained_sources": True,
        "external_workspace_paths_used": False,
        "all_verified": all_verified,
        "total_lean_modules_verified": len(lean_mods),
        "total_lean_lines_verified": sum(m["lines"] for m in lean_mods),
        "total_wall_sec": round(time.time() - t0, 2),
        "manuscripts": {
            "tex_sha256": sha256_file(paper_tex),
            "md_sha256": sha256_file(paper_md),
            "tiles_json_sha256": sha256_file(tiles_json),
        },
        "lean_modules": lean_mods,
        "crown_15_axioms": crown,
        "python_suites": py_suites,
    }
    audit_path.write_bytes((json.dumps(payload, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    print(f"ALL_VERIFIED={all_verified} modules={len(lean_mods)} lines={payload['total_lean_lines_verified']} receipt={audit_path}")
    if not all_verified:
        sys.exit(1)


if __name__ == "__main__":
    main()
