# Unified Exact-Rational Positivity Verification

## Starting at the input bytes

Use the paper in this directory and its Theorem 4.1 with the Lean checker here. The two entry points print the output of the checked functions on exactly the problem bytes read by Lean. The proof of a result does not depend on a Python search being correct or deterministic. The old Python checker on its own does not have this guarantee.

* `Solve.lean` accepts one or more problem filenames. It can use the corrected search in `search/` to propose a certificate. In this mode, Python must be on PATH under the name `python`. Run in this directory.
* `Main.lean` accepts consecutive pairs of problem and certificate filenames. It uses no search. For sample problems, exact input syntax and negative controls see `fixtures/tests.json`. Several negative controls are intentionally malformed.
* An input is a finite byte array. Files above 2,000,000 bytes, rejected proposals and invalid data can give `UNKNOWN`. A failed or interrupted process can return no result. Only use the status for a successfully processed input. An exit code alone does not mean safety.

The authoritative accepted language is the Lean UTF-8, JSON and typed decoder in VerifiedProgram. Mathematical scalars use integer tokens or quoted exact rationals. The checker acts on the decoded mathematical fields. Extra metadata gives no additional mathematical guarantees. For the formal definitions see `UV.Meaning`, `UV.AllSafe`, `UV.Failure` and `UV.decideBytes`.

| Status | Guarantee |
|---|---|
| PROVED | All finite words from the specified point satisfy the stated output inequalities. |
| REFUTED | There exists a finite violation. The printed verdict need not exhibit its index. |
| EXACT_CRITERION | The certified rows give a simultaneous necessary and sufficient test on initial states. Depth and sharpness claims apply only when supplied and checked. |
| SUFFICIENT_HYBRID_CONE, SUFFICIENT_ELLIPSOID | The checked sufficient test implies safety. |
| INVARIANT_QUADRATIC_CONE | The quadratic inequality is preserved, with no orientation assumption. |
| PROVED_ODE_LIE_NONPOS | The nonconstant candidate has nonpositive derivative along solutions. |
| PROVED_ODE_LYAPUNOV_PD | It also vanishes at zero and dominates a positive multiple of the squared Euclidean norm. |
| UNKNOWN | No mathematical decision. |

The statements cover the functions returning status strings. The operating system, file handling, compiled runtime and terminal are outside the proofs. There is no completeness or ODE existence claim. The printed label alone does not transmit the proof object or the certified rows.

## Reproduction

Use Python 3.11 or later. Run from this directory. Check the stored data without Lean using

```
python -I -B replay.py --verify-only
```

For a fresh build use Lean 4.35.0 and already built Mathlib at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The packages directory has Mathlib and its dependencies as sibling directories, each with its own .lake/build/lib/lean. Exact revisions are in checks/package-revisions.json. Supply the directory containing both lean and leanchecker.

```
python -I -B replay.py --bin LEAN_BIN --packages LAKE_PACKAGES
```

The full command performs a clean temporary build, checks four modules with leanchecker, checks 22 dependency reports and runs both CLIs. It uses one Lean thread and does not download dependencies. The first command only checks recorded data.

To run individual problems, put the current directory and the built library directories on LEAN_PATH. With the Lean tools and Python on PATH, run these commands in a working copy.

```
lean -j 1 -DwarningAsError=true -o VerifiedCore.olean VerifiedCore.lean
lean -j 1 -DwarningAsError=true -o VerifiedProgram.olean VerifiedProgram.lean
lean -j 1 -DwarningAsError=true --run Solve.lean fixtures/00p.json
lean -j 1 -DwarningAsError=true --run Main.lean fixtures/00p.json fixtures/00c.json
```

Both examples print `REFUTED`. Checks/build.json records the other single-input tests. The first 27 two-file tests exercise all 13 certificate kinds. The other 38 require rejection.

## Versions

The archived baseline, archived performance figures and independent external proof-checker results in the paper belong to [version 1.2.3](https://doi.org/10.5281/zenodo.25444313). The new Lean implementation has its own kernel checks. The separate earlier revision supplement documents the Python corrections and their examples. SHA256SUMS.txt covers this distribution except itself. Licenses are included.
