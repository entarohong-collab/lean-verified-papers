# Finite witnesses in dimension three

The final declarations in [AHS10.lean](AHS10.lean) are `AuditC10.conjecture10` (line 1732) and `AuditC10.conjecture10_local` (line 1739). The input is a finite set of integer triples, a proof of full dimension and a proof of lattice convexity. The first conclusion is

```lean
∃ Y : Finset Z3, (∀ y ∈ Y, y ∉ X) ∧ rc3 X = rcOn3 X Y
```

This is Conjecture 10 of Averkov, Hojny and Schymura, [arXiv:2105.12509](https://arxiv.org/abs/2105.12509). The second theorem also identifies the supremum over boxes and the supremum over exterior finite sets. The statement proves existence and makes no claim of a polynomial-time algorithm.

## Proof route

The original `AHSC10.ahs_conjecture_10_resolved` takes two additional hypotheses. The new proof uses that implication only for the concrete prism and four-fibre configurations, with the corresponding branch and relaxation supplied. `ProofExtensions.lean` proves the preliminary separation and observer results. In `AHS10.lean`, look for

* `circuit_hits`, `real_hits`, `no_tube` and `tube_sep` for the torus approximation and support argument.
* `finitely_many_wide_observers` for the integral changes of coordinates and the two-coordinate exceptional case.
* `Failed.to_axis`, `AxisData.no_prism`, `AxisData.transverse` and `Corners.form` for the geometric case split.

The original seven input sources and the earlier two supplements are unchanged. Three of the input sources belong to a separate problem and are needed to import the joint supplement. The conclusions above are independent of any NP-hardness assumption. See [proof-index.json](checks/proof-index.json) for line numbers. The module-level checker logs are separate from the external verification of the original publication.

## Verification

Use Lean 4.35.0 and the Mathlib revision pinned in [package-revisions.json](checks/package-revisions.json). Run these commands from this directory.

```
python -I -B replay.py --verify-only
python -I -B replay.py --bin PATH_TO_LEAN_BIN --packages PATH_TO_BUILT_LAKE_PACKAGES
```

The first checks the manifest and recorded logs. The second additionally rebuilds the ten modules from source in a temporary directory, runs the stock Lean checker on the three supplements and compares the axiom reports. No compiled Lean files are distributed. For the recorded build, dependency objects were reused with their hashes checked. The arithmetic and geometric results use no external oracle. The recorded axiom profiles are subsets of `propext`, `Classical.choice` and `Quot.sound`.
