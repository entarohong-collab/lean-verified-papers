# Paper 3B | Revision supplement

Maximum Stride Amplitude in Double Cumulative Sums of the Legendre Symbol

For primes p congruent to 1 modulo 4 and p at least 13, the amplitude of the iterated Legendre sum is largest precisely at the two unit steps +1 and -1. All nonzero steps tie at p = 5. For a fixed step h, the optimal weight constant is K(p,h)/2.

We distinguish maximizing amplitude from minimizing it or optimizing a weight-dependent expression. The lower bound for every positive partial sum in the convolution argument and the separate large-index estimate are made explicit.

## Proof scope

StrideAudit.prefix_bound and StrideAudit.tail_step.

RevisionChecks.lean is a shared, standalone addendum for Papers 1A, 1B, 2, 3A, 3B and 5. Section comments identify the paper for each namespace. The listed results are local checks of the revised arguments. The original proofs remain in the cited archives. Use Lean 4.35.0 and matching Mathlib.

The Paths declarations through exact_test reproduce the corresponding part of FiniteCriteriaV2.lean from the software archive at https://zenodo.org/records/25444313. The three small examples use the generated bodies with their import replaced by these same Paths declarations.

## Reproduce

~~~text
lean -j 1 -DwarningAsError=true RevisionChecks.lean
~~~

Every declaration listed in the accompanying Lean logs printed only propext, Classical.choice and Quot.sound. Historical third-party checker results cover the archived release. These logs report the supplementary compilation only.

OpenAI Codex assisted with the corrections, proof code and verification tests. The supplement includes source material adapted from work by Jae-Hwa Hong. The original proof source is archived at https://zenodo.org/records/25443643. See NOTICE for attribution.
