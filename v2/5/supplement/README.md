# Paper 5 | Revision supplement

Relaxation Complexity Is Not Within an Additive Constant of the Hiding Set Bound in Dimension Three

The gap between relaxation complexity and the hiding-set bound is unbounded in every fixed dimension at least three. The construction also separates relaxation complexity from the chromatic number of the observer graph. This answers journal Question 24 and preprint Question 21 of Averkov, Hojny and Schymura.

We separate the ambient domain of a hiding set from the vertex set of the observer graph. A color class is independent in the observer graph and a clique in its complement. Pairwise separation does not imply separation of a whole color class by one inequality.

## Proof scope

HidingAudit.incompatible and HidingAudit.gap.

Source question or software record — https://pure.tue.nl/ws/portalfiles/portal/277790121/s10107_021_01754_8.pdf#page=20

RevisionChecks.lean is a shared, standalone addendum for Papers 1A, 1B, 2, 3A, 3B and 5. Section comments identify the paper for each namespace. The listed results are local checks of the revised arguments. The original proofs remain in the cited archives. Use Lean 4.35.0 and matching Mathlib.

The Paths declarations through exact_test reproduce the corresponding part of FiniteCriteriaV2.lean from the software archive at https://zenodo.org/records/25444313. The three small examples use the generated bodies with their import replaced by these same Paths declarations.

## Reproduce

~~~text
lean -j 1 -DwarningAsError=true RevisionChecks.lean
~~~

Every declaration listed in the accompanying Lean logs printed only propext, Classical.choice and Quot.sound. Historical third-party checker results cover the archived release. These logs report the supplementary compilation only.

OpenAI Codex assisted with the corrections, proof code and verification tests. The supplement includes source material adapted from work by Jae-Hwa Hong. The original proof source is archived at https://zenodo.org/records/25443957. See NOTICE for attribution.
