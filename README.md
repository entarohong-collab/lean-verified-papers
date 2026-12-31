# Lean-Verified Papers

**Jae-Hwa Hong** · Independent Researcher, Republic of Korea · [ORCID](https://orcid.org/0009-0000-2426-2695)

Eight revised preprints with Lean 4 proofs. The manuscripts carry the revision date 21 December 2026. Each paper folder includes the PDF, LaTeX source, proof archive and any additional checks. Follow a declaration link to inspect the theorem in its source file.

[All 82 indexed declarations](v2/DECLARATIONS.md) · [SHA-256 for the 30 distribution files](v2/SHA256SUMS.txt) · [First edition on GitHub](https://github.com/entarohong-collab/lean-verified-papers/tree/d0ba69cad6394344eaae8cd43bb612ff33fc7e91)

## Second edition

| Paper | Revised manuscript | Proof files | Example declaration | Zenodo (version 2) | Zenodo (all versions) |
|---|---|---|---|---|---|
| 1A | [The Midpoint Condition, Exact Chromatic Thresholds, and Residue Tests in Mixed-Integer Convex Representability](v2/1A/Paper1A_LVZ_Question1_Midpoint_and_Residue_Tests.pdf) | [Files](v2/1A) | [`question_one_negative`](01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/PellMidpoint.lean#L302) | [10.5281/zenodo.25688356](https://doi.org/10.5281/zenodo.25688356) | [10.5281/zenodo.25443144](https://doi.org/10.5281/zenodo.25443144) |
| 1B | [An Exact Diameter-Growth Criterion for Periodic Decomposition in Rational Mixed-Integer Convex Representability](v2/1B/Paper1B_LVZ_Question3_Sublinear_Diameter_Criterion.pdf) | [Files](v2/1B) | [`theorem_1_3`](01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L162) | [10.5281/zenodo.25688804](https://doi.org/10.5281/zenodo.25688804) | [10.5281/zenodo.25443368](https://doi.org/10.5281/zenodo.25443368) |
| 2 | [Unified Exact-Rational Positivity Verification with Kernel-Checked Lean 4 Certificates](v2/2/Paper2.pdf) | [Files](v2/2) | [`file_to_stdout`](v2/2/lean/VerifiedCore.lean#L2226) | [10.5281/zenodo.25688843](https://doi.org/10.5281/zenodo.25688843) | [10.5281/zenodo.25444150](https://doi.org/10.5281/zenodo.25444150) |
| 3A | [Positive Powers of Nongenuine Spin Characters of SL₂(F₅)](v2/3A/Paper3A_SL2F5_Nongenuine_Spin_Positive_Powers.pdf) | [Files](v2/3A) | [`paper3A_theorem1_local`](03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L23) | [10.5281/zenodo.25688849](https://doi.org/10.5281/zenodo.25688849) | [10.5281/zenodo.25443507](https://doi.org/10.5281/zenodo.25443507) |
| 3B | [Maximum Stride Amplitude in Double Cumulative Sums of the Legendre Symbol](v2/3B/Paper3B_Legendre_Double_Sum_Maximum_Stride.pdf) | [Files](v2/3B) | [`theorem1`](03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideTheorem1.lean#L98) | [10.5281/zenodo.25688844](https://doi.org/10.5281/zenodo.25688844) | [10.5281/zenodo.25443642](https://doi.org/10.5281/zenodo.25443642) |
| 4 | [Computing the Relaxation Complexity is Strongly NP-Hard in Every Fixed Dimension d ≥ 3](v2/4/Paper4.pdf) | [Files](v2/4) | [`journal_hardness`](v2/4/lean/SingleTape.lean#L2109) | [10.5281/zenodo.25688845](https://doi.org/10.5281/zenodo.25688845) | [10.5281/zenodo.25443852](https://doi.org/10.5281/zenodo.25443852) |
| 5 | [Relaxation Complexity Is Not Within an Additive Constant of the Hiding Set Bound in Dimension Three](v2/5/Paper5_AHS_Question21_Relaxation_Complexity_Hiding_Set_Gap.pdf) | [Files](v2/5) | [`question21_negative_v2`](05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L214) | [10.5281/zenodo.25688846](https://doi.org/10.5281/zenodo.25688846) | [10.5281/zenodo.25443956](https://doi.org/10.5281/zenodo.25443956) |
| 6 | [Finite Certificates for Relaxation Complexity in Dimension Three: Resolution of a Conjecture of Averkov, Hojny, and Schymura](v2/6/Paper6.pdf) | [Files](v2/6) | [`conjecture10`](v2/6/lean/AHS10.lean#L1737) | [10.5281/zenodo.25688847](https://doi.org/10.5281/zenodo.25688847) | [10.5281/zenodo.25444062](https://doi.org/10.5281/zenodo.25444062) |

## Related preprint

[Deciding Whether a Lattice-Convex Set Has Finitely Many Observers](https://doi.org/10.5281/zenodo.25690916) answers Question 22 in the journal version of the article by Averkov, Hojny and Schymura. Its Lean 4 proof, statement checks and verification records are in the separate repository [observer-finiteness](https://github.com/entarohong-collab/observer-finiteness).

## Reading the proofs

Start with the standalone PDF and LaTeX files in the numbered folders under [v2](v2). Papers 1A and 1B share a proof library, as do Papers 3A and 3B. Their original archives and that of Paper 5 retain earlier manuscript sources. Use the accompanying revision supplements for the additional checks.

- **Paper 2.** The [Lean verifier](v2/2/lean) checks certificates against the problem bytes. A verdict of `UNKNOWN` leaves the question open. The separate Python tool is [unified_verifier 1.2.4](https://doi.org/10.5281/zenodo.25689442) ([repository](https://github.com/entarohong-collab/unified-verifier)). It corrects three problems in [release 1.2.3](https://doi.org/10.5281/zenodo.25444313), the version described in the paper and in the [correction notes](v2/2/supplement).
- **Paper 4.** The [single-tape reduction](v2/4/lean) treats the NP-hardness question in every fixed dimension at least three. The source paper numbers this Question 19 in the preprint and Question 20 in the journal.
- **Paper 5.** The hiding-set question is Question 21 in the preprint and Question 24 in the journal.
- **Paper 6.** The [three-dimensional proof](v2/6/lean) establishes the finite-witness result under full dimension and lattice convexity. The revised proof supplies the geometric steps used by the earlier conditional result.

## Reproducing the checks

For a file integrity check, run the following from the repository root on systems with GNU coreutils.

```sh
cd v2
sha256sum -c SHA256SUMS.txt
```

For the archived build results of Papers 2, 4 and 6, run `python -I -B replay.py --verify-only` from the corresponding `v2/<paper>/lean` directory. For a new Lean build, follow that directory’s README using Lean 4.35.0 and the indicated Mathlib setup. Integrity checks alone do not run the kernel.

The verification scripts in the unpacked proof folders locate Mathlib through `LEAN_PATH`, `LEAN_PATH_FILE` or `lake env`. The ZIP files under `v2` are the files published on Zenodo and contain the earlier copies of these scripts.

The proof packages for [1A and 1B](01_MICP_Questions_1_and_3_Full_Lean), [3A and 3B](03_SL2F5_Spin_and_Legendre_Stride_Full_Lean) and [5](05_AHS_Question_21_Hiding_Set_Gap) contain their own verification instructions. Build packages separately. On Windows, a short checkout path is recommended.

Only results for the exact sources tested are attributed to earlier external checkers. Each manuscript describes its mathematical scope, formalization and use of AI tools. The revisions include assistance from OpenAI Codex in addition to the earlier Claude and Gemini work. These are preprints.

## Palomar submission layout

This branch, `palomar-submission`, prepares the eight papers for the [Palomar registry](https://palomar-registry.org/). The `main` branch keeps the sources that accompany the Zenodo records.

| Paper | Project path | Comparator configuration (in the project) | Metadata |
|---|---|---|---|
| 1A | `01_MICP_Questions_1_and_3_Full_Lean` | `Palomar/comparator-1A.json` | [`v2/1A/formalization.yaml`](v2/1A/formalization.yaml) |
| 1B | `01_MICP_Questions_1_and_3_Full_Lean` | `Palomar/comparator-1B.json` | [`v2/1B/formalization.yaml`](v2/1B/formalization.yaml) |
| 2 | `v2/2/lean` | `Palomar/comparator-2.json` | [`v2/2/formalization.yaml`](v2/2/formalization.yaml) |
| 3A | `03_SL2F5_Spin_and_Legendre_Stride_Full_Lean` | `Palomar/comparator-3A.json` | [`v2/3A/formalization.yaml`](v2/3A/formalization.yaml) |
| 3B | `03_SL2F5_Spin_and_Legendre_Stride_Full_Lean` | `Palomar/comparator-3B.json` | [`v2/3B/formalization.yaml`](v2/3B/formalization.yaml) |
| 4 | `v2/4/lean` | `Palomar/comparator-4.json` | [`v2/4/formalization.yaml`](v2/4/formalization.yaml) |
| 5 | `05_AHS_Question_21_Hiding_Set_Gap` | `Palomar/comparator-5.json` | [`v2/5/formalization.yaml`](v2/5/formalization.yaml) |
| 6 | `v2/6/lean` | `Palomar/comparator-6.json` | [`v2/6/formalization.yaml`](v2/6/formalization.yaml) |

In each project, `Palomar/Challenge<paper>.lean` contains the definitions and the compared statements with `sorry` in place of proofs, and `Palomar/Solution<paper>.lean` imports the proofs. From a project directory, with Lean 4.35.0,

```sh
lake exe cache get
lake build
lake comparator --config Palomar/comparator-<paper>.json
```

builds the proofs, the Challenge and the Solution (the Challenge produces `sorry` warnings) and then compares them. The registry runs the comparison in a sandbox on Linux with additional kernels. Papers 3A and 3B need about 16 GB of memory in the second kernel with two workers.

Differences from `main`:

- Every Lean file uses Lean's module system: a `module` header, `public import`, and `@[expose] public section`. Line numbers in the links above and in the declaration index refer to this branch.
- Eight private declarations are public because public definitions refer to them: `liftPick` and `emptyCells` in `ProofExtensions.lean` of Papers 4 and 6, and six in the character-table files of Paper 3A.
- Paper 1A: `SlowColors.lean` uses the scale and the cap of the Question 1 files instead of repeating the same definitions. The Question 1 files take the invertibility of 2, needed for `midpoint`, from Mathlib instead of local instances. The definition `ForbiddenSizes` stands next to `MidpointBound`.
- Paper 2: `VerifiedCore.lean` also holds the contents of `VerifiedProgram.lean`, which now only imports it. One proof inside the definition `pdProof` is a separate lemma, `pd_sound`.
- Paper 3A: `SpinCompute.lean` also holds the two companion files on conjugacy classes and on the character table, which now only import it. The lemma `ZPhi.ext` is written out, `LocallyGenuine` is defined earlier in its file, and `sl2F5ClassRep` is defined at the end of the module on the group order. `RepData.lean` has a higher heartbeat limit.
- Paper 3B: the certificate evaluator in `StrideSwar.lean` uses a bit mask instead of reduction modulo a power of 2, and `powMod` for powers modulo `p`. The lemmas `shift_land` and `powMod_eq` show that the values are the same. The certificates did not change. The second kernel of the registry (con-ron) is slow on the original form.
- Papers 3A and 3B: imports between the certificate files make Lake compile them one after another to limit memory use.

The mergers and moves are needed because Lean numbers auxiliary definitions per module, while the Challenge is a single module and must match the Solution name by name.

The `SHA256SUMS.txt` files, archived logs and `replay.py` scripts of Papers 2, 4 and 6 describe the sources on `main` and in the Zenodo archives. For that reason they do not match the Lean files changed on this branch.

## Citation and licensing

For a version-specific citation use the DOI for the edition you consulted. The table lists the DOI of version 2 and the DOI for all versions, which always resolves to the latest one. Each paper folder also links to the first edition.

Manuscripts are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Lean sources, scripts and verification records are licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE).
