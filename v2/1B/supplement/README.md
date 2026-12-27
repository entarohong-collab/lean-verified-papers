# Paper 1B | Revision supplement

An Exact Diameter-Growth Criterion for Periodic Decomposition in Rational Mixed-Integer Convex Representability

Question 3 of Lubin, Vielma and Zadik admits a relaxation. A fixed nonnegative envelope g forces a finite periodic decomposition for every set in the stated class exactly when liminf g(R)/R is zero at infinity.

The revision distinguishes an envelope guaranteeing decomposition throughout a class from a criterion on one set. It specifies the image before taking closure, the role of positive radii, and the rational cone encoding used in the example.

## Proof scope

DiameterAudit.two_cones and DiameterAudit.forced_zero.

Source question or software record — https://arxiv.org/pdf/1706.05135v3#page=33

RevisionChecks.lean is a shared, standalone addendum for Papers 1A, 1B, 2, 3A, 3B and 5. Section comments identify the paper for each namespace. The listed results are local checks of the revised arguments. The original proofs remain in the cited archives. Use Lean 4.35.0 and matching Mathlib.

The Paths declarations through exact_test reproduce the corresponding part of FiniteCriteriaV2.lean from the software archive at https://zenodo.org/records/25444313. The three small examples use the generated bodies with their import replaced by these same Paths declarations.

## Reproduce

~~~text
lean -j 1 -DwarningAsError=true RevisionChecks.lean
~~~

Every declaration listed in the accompanying Lean logs printed only propext, Classical.choice and Quot.sound. Historical third-party checker results cover the archived release. These logs report the supplementary compilation only.

OpenAI Codex assisted with the corrections, proof code and verification tests. The supplement includes source material adapted from work by Jae-Hwa Hong. The original proof source is archived at https://zenodo.org/records/25443369. See NOTICE for attribution.
