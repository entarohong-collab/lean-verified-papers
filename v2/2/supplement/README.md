# Paper 2 | Revision supplement

Unified Exact-Rational Positivity Verification with Kernel-Checked Lean 4 Certificates

The paper analyzes exact-rational certificates for positivity, safety and invariance. It describes the published unified-verifier 1.2.3 and distinguishes the mathematical implications proved in Lean from parsing, search and certificate replay.

We give the chronological reading of a row witness, distinguish a proof of eventual failure from an explicit negative word, and give a computable negative index. We correct the domain of affine sharpness and discuss zero outputs and zero quadratic forms. The supplement contains a separate reproducible correction to the affected routines. The cited software record stays at 1.2.3.

## Proof scope

ReviewConstant.affine_depth_zero, ReviewConstant.outside_slice, ReviewAffine.sharp, ReviewZero.result, NegativeIndexAudit.energy and NegativeIndexAudit.negative_at.

Source question or software record — https://zenodo.org/records/25444313

RevisionChecks.lean is a shared, standalone addendum for Papers 1A, 1B, 2, 3A, 3B and 5. Section comments identify the paper for each namespace. The listed results are local checks of the revised arguments. The original proofs remain in the cited archives. Use Lean 4.35.0 and matching Mathlib.

The Paths declarations through exact_test reproduce the corresponding part of FiniteCriteriaV2.lean from the software archive at https://zenodo.org/records/25444313. The three small examples use the generated bodies with their import replaced by these same Paths declarations.

The archived software ZIP is unified-verifier-1.2.3.zip at https://zenodo.org/records/25444313. Its SHA-256 is c773dbfcb8b7d18d625fffb3b9727e2f97dd636b6f84b9f82a9c11c1dbbd9ae4. Place it in the current directory. The two Python checks run code from this hash-pinned release. Use a fresh working directory and Python 3.12 with assertions enabled.

words.py checks the unmodified replayer. check_fix.py creates a new directory, writes an isolated source tree, generates the accompanying unified diff and exercises the proposed corrections. The tested changes concern affine normalization, zero rows and nontriviality of the symmetric part. The patch is a supplement to the paper, with no change to the published software version or to the historical audit results.

## Reproduce

~~~text
lean -j 1 -DwarningAsError=true RevisionChecks.lean
python -I -B words.py unified-verifier-1.2.3.zip
python -I -B check_fix.py unified-verifier-1.2.3.zip new-check
~~~

Every declaration listed in the accompanying Lean logs printed only propext, Classical.choice and Quot.sound. Historical third-party checker results cover the archived release. These logs report the supplementary compilation only.

OpenAI Codex assisted with the corrections, proof code and verification tests. The supplement includes source material adapted from work by Jae-Hwa Hong. The original proof source is archived at https://zenodo.org/records/25444151. See NOTICE for attribution.
