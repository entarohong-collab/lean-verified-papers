# Lean-Verified Papers

Seven mathematics manuscripts by **Jae-Hwa Hong** (Independent Researcher, Republic of Korea), each accompanied by a self-contained Lean 4 verification package.

- ORCID: [0009-0000-2426-2695](https://orcid.org/0009-0000-2426-2695)
- Contact: entarohong@gmail.com
- Companion repository (verification tool, Paper 2): [unified-verifier](https://github.com/entarohong-collab/unified-verifier)
- Archived on Zenodo: every paper has its own DOI (see [DOIs](#dois))

These are preprints. None of them has been peer reviewed yet.

## Papers

| Paper | Title | Area | Problem addressed | Package |
|---|---|---|---|---|
| 1A | The Midpoint Condition, Exact Chromatic Thresholds, and Residue Tests in Mixed-Integer Convex Representability | Mixed-integer convex representability (math.OC) | Question 1 of Lubin, Vielma and Zadik, *Math. Oper. Res.* 47 (2022) — negative answer | `01_MICP_Questions_1_and_3_Full_Lean` |
| 1B | An Exact Diameter-Growth Criterion for Periodic Decomposition in Rational Mixed-Integer Convex Representability | Mixed-integer convex representability (math.OC) | Question 3 of Lubin, Vielma and Zadik (2022) | `01_MICP_Questions_1_and_3_Full_Lean` |
| 4 | Computing the Relaxation Complexity is Strongly NP-Hard in Every Fixed Dimension d ≥ 3 | Relaxation complexity (math.OC, cs.CC) | Question 20 of Averkov, Hojny and Schymura, *Math. Program.* 197 (2023) (Question 19 of arXiv:2105.12509) | `04_AHS_Question_19_NP_Hardness` |
| 5 | Relaxation Complexity Is Not Within an Additive Constant of the Hiding Set Bound in Dimension Three | Relaxation complexity (math.OC, math.CO) | Question 24 of Averkov, Hojny and Schymura (2023) (Question 21 of arXiv:2105.12509) — negative answer | `05_AHS_Question_21_Hiding_Set_Gap` |
| 6 | Finite Certificates for Relaxation Complexity in Dimension Three: Resolution of a Conjecture of Averkov, Hojny, and Schymura | Relaxation complexity (math.OC, math.CO) | Conjecture 10 of Averkov, Hojny and Schymura (2023) | `06_AHS_Conjecture_10_Finite_Certificates_Dim3` |
| 3A | Positive Powers of Nongenuine Spin Characters of SL₂(F₅) | Representation theory (math.RT) | New classification result | `03_SL2F5_Spin_and_Legendre_Stride_Full_Lean` |
| 3B | Maximum Stride Amplitude in Double Cumulative Sums of the Legendre Symbol | Number theory (math.NT) | New extremal result | `03_SL2F5_Spin_and_Legendre_Stride_Full_Lean` |

The PDF of every paper is in [`papers/`](papers/). The LaTeX source of each paper is inside its package.

## DOIs

Each paper is archived on Zenodo with its PDF, its LaTeX source and its Lean package (ZIP).

| Paper | DOI |
|---|---|
| 1A | [10.5281/zenodo.25443145](https://doi.org/10.5281/zenodo.25443145) |
| 1B | [10.5281/zenodo.25443369](https://doi.org/10.5281/zenodo.25443369) |
| 4 | [10.5281/zenodo.25443853](https://doi.org/10.5281/zenodo.25443853) |
| 5 | [10.5281/zenodo.25443957](https://doi.org/10.5281/zenodo.25443957) |
| 6 | [10.5281/zenodo.25444063](https://doi.org/10.5281/zenodo.25444063) |
| 3A | [10.5281/zenodo.25443508](https://doi.org/10.5281/zenodo.25443508) |
| 3B | [10.5281/zenodo.25443643](https://doi.org/10.5281/zenodo.25443643) |

Paper 2 (verification tool): [10.5281/zenodo.25444151](https://doi.org/10.5281/zenodo.25444151); the tool itself, unified_verifier 1.2.3: [10.5281/zenodo.25444313](https://doi.org/10.5281/zenodo.25444313).

## What is machine-checked, and what is not

Every Lean module in this repository compiles under `lean -DwarningAsError=true` (Lean 4.35.0 with a Mathlib build for that toolchain; the packages do not pin a Mathlib commit), passes `leanchecker --tstack=400000`, depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and contains no `sorry`, `admit` or `native_decide`. The exported declarations were also re-checked by the external checkers `nanoda_bin`, `con-leche --verified` and `con-ron --verified` (through `lean4export`). The manuscripts give the declaration counts; the audit receipts of packages 03, 05 and 06 also record the runs.

The parts that are proved on paper only, as each manuscript states:

| Paper | Outside the Lean formalization |
|---|---|
| 1A | A descriptive-set-theoretic remark (a non-Borel example) in the introduction, and the comparisons with the literature. |
| 1B | Nothing among the numbered results: every proposition, theorem, corollary and lemma is formalized. |
| 3A | The classical fact that the trace of the exterior power ∧ʲρ(g) equals the j-th elementary symmetric polynomial of the eigenvalues of ρ(g). It is standard background and is not in Mathlib v4.35.0. |
| 3B | Nothing in the two main theorems. The ten SWAR certificate shards use big-integer shift primitives, so they are checked by the Lean kernel, `leanchecker` and `nanoda_bin`, but not by `con-leche` or `con-ron`; an independent exact Python check covers them as well. |
| 4 | The outer complexity-theoretic reduction of Section 4 (Lemma 4.1, Proposition 4.2 and the polynomial encoding-size bounds). |
| 5 | Nothing among the main results: the sharp constants and the iterated prism bounds for every d ≥ 3 are formalized. |
| 6 | The six-case classification bridge and the Case 4 pyramid reduction. They enter the Lean theorems `ahs_conjecture_10_resolved` and `ahs_conjecture_10_rcLoc_eq_rc` as explicit hypotheses. |

## Verifying a package

Each package is sealed by its own `SHA256SUMS.txt` and contains a verification script. The scripts use the `LEAN_EXE`, `LEANCHK_EXE` and `LEAN_PATH` environment variables, or look for a local `leanprover/lean4:v4.35.0` toolchain. They build in a temporary directory and do not modify the package.

```bash
python -B 01_MICP_Questions_1_and_3_Full_Lean/verify_micp_full_package.py
python -B 03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/verify_spin_and_stride_full_package.py
python -B 04_AHS_Question_19_NP_Hardness/verify_ahs_q19_package.py
python -B 05_AHS_Question_21_Hiding_Set_Gap/verify_ahs_q21_package.py
python -B 06_AHS_Conjecture_10_Finite_Certificates_Dim3/verify_ahs_c10_package.py
```

On Windows, some file paths in package 03 are long. Clone with `git clone -c core.longpaths=true …` (or run `git config --global core.longpaths true` first).

To check the seals only:

```bash
cd 04_AHS_Question_19_NP_Hardness && sha256sum -c SHA256SUMS.txt
```

### External-checker counts in Paper 4

The declaration counts printed in Paper 4 (`nanoda_bin`: 15,203; `con-leche` and `con-ron`: 14,133) come from exporting the following twelve root theorems of module `Bridge` with `lean4export`:

```
AHSQ19.Tiles.universal_constant_bound
AHSQ19.Tiles.all_seven_tiles_certified
AHSQ19.band_subset_face
AHSQ19.rc_lower_bound_faceCover_sep
AHSQ19.rcQ_upper_bound_faceCover
AHSQ19.global_tile_assembly_gap
AHSQ19.pigeonhole_sat_iff_faceCover
AHSQ19.prism_lift_lower_sep
AHSQ19.rc_lower_bound_all_dims
AHSQ19.rcQ_upper_bound_all_dims
AHSQ19.Bridge.triangulation_covers_square
AHSQ19.Bridge.assembled_tiles_rc_exact_all_dims
```

Exporting all 23 declarations audited in the three modules gives 15,213 and 14,143 instead. Both exports pass all three checkers.

## Repository layout

```
papers/                                          PDFs of the seven papers
01_MICP_Questions_1_and_3_Full_Lean/             Papers 1A and 1B
03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/     Papers 3A and 3B
04_AHS_Question_19_NP_Hardness/                  Paper 4
05_AHS_Question_21_Hiding_Set_Gap/               Paper 5
06_AHS_Conjecture_10_Finite_Certificates_Dim3/   Paper 6
```

## Use of AI tools

Large language model systems (Anthropic Claude and Google Gemini) were used for mathematical exploration, proof drafting, Lean formalization, verification scripting, adversarial auditing and typesetting, as disclosed in each manuscript. The author takes full responsibility for the content.

## License

- Manuscripts (`*.pdf`, `*.tex`): [CC BY 4.0](LICENSE-CC-BY-4.0.txt)
- Everything else (Lean sources, scripts, audit receipts): [Apache License 2.0](LICENSE)

See [NOTICE](NOTICE).

## Citation

Please cite the individual paper you use, with its DOI (see [DOIs](#dois)). Citation metadata for this repository is in [CITATION.cff](CITATION.cff).
