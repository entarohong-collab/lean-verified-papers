# Paper 1A | Revision supplement

The Midpoint Condition, Exact Chromatic Thresholds, and Residue Tests in Mixed-Integer Convex Representability

The midpoint obstruction in Question 1 of Lubin, Vielma and Zadik is insufficient. In one closed set every pairwise midpoint-forbidden subset has at most two members, yet no finite number of auxiliary continuous and integer variables gives a mixed-integer convex representation.

We clarify the pairwise quantifier and separate pairs in one rectangular step from pairs at different heights. Falling below the parabola alone does not rule out membership. The sharp pair has midpoint (3/4, 7/16), outside both the parabolic piece and the steps.

## Proof scope

StaircaseAudit.step_segment and StaircaseAudit.midpoint_gap.

Source question or software record — https://arxiv.org/pdf/1706.05135v3#page=33

RevisionChecks.lean is a shared, standalone addendum for Papers 1A, 1B, 2, 3A, 3B and 5. Section comments identify the paper for each namespace. The listed results are local checks of the revised arguments. The original proofs remain in the cited archives. Use Lean 4.35.0 and matching Mathlib.

The Paths declarations through exact_test reproduce the corresponding part of FiniteCriteriaV2.lean from the software archive at https://zenodo.org/records/25444313. The three small examples use the generated bodies with their import replaced by these same Paths declarations.

## Reproduce

~~~text
lean -j 1 -DwarningAsError=true RevisionChecks.lean
~~~

Every declaration listed in the accompanying Lean logs printed only propext, Classical.choice and Quot.sound. Historical third-party checker results cover the archived release. These logs report the supplementary compilation only.

OpenAI Codex assisted with the corrections, proof code and verification tests. The supplement includes source material adapted from work by Jae-Hwa Hong. The original proof source is archived at https://zenodo.org/records/25443145. See NOTICE for attribution.
