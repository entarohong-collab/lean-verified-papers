# Paper 3A | Revision supplement

Positive Powers of Nongenuine Spin Characters of SL₂(F₅)

This study concerns positive-degree spin virtual characters of SL(2,5), genuineness on proper subgroups and the detection power of tensor, symmetric and exterior operations.

The revision states the range of each power test and the quotient convention, distinguishes the two labelled spin directions, and corrects the description of the degree-one characters on the dicyclic normalizer. Both scalar characters kill the subgroup of order five.

## Proof scope

SpinAudit.scalar_spin.

RevisionChecks.lean is a shared, standalone addendum for Papers 1A, 1B, 2, 3A, 3B and 5. Section comments identify the paper for each namespace. The listed results are local checks of the revised arguments. The original proofs remain in the cited archives. Use Lean 4.35.0 and matching Mathlib.

The Paths declarations through exact_test reproduce the corresponding part of FiniteCriteriaV2.lean from the software archive at https://zenodo.org/records/25444313. The three small examples use the generated bodies with their import replaced by these same Paths declarations.

## Reproduce

~~~text
lean -j 1 -DwarningAsError=true RevisionChecks.lean
~~~

Every declaration listed in the accompanying Lean logs printed only propext, Classical.choice and Quot.sound. Historical third-party checker results cover the archived release. These logs report the supplementary compilation only.

OpenAI Codex assisted with the corrections, proof code and verification tests. The supplement includes source material adapted from work by Jae-Hwa Hong. The original proof source is archived at https://zenodo.org/records/25443508. See NOTICE for attribution.
