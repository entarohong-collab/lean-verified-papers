# Lean declaration index for the second edition

The links point to 63 theorems and 19 definitions. Each line number refers to the exact source in the accompanying main proof archive. The additional checks in the supplements are separate.

## Paper 1A

The Midpoint Condition, Exact Chromatic Thresholds, and Residue Tests in Mixed-Integer Convex Representability

| Declaration | Source |
|---|---|
| `question_one_negative` | [PellMidpoint.lean line 293](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/PellMidpoint.lean#L293) |
| `S_bound_exactly_two` | [Paper1AQ1Bridge.lean line 162](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/Paper1AQ1Bridge.lean#L162) |
| `max_forbidden_family_eq_two` | [Paper1AClaims.lean line 114](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/Paper1AClaims.lean#L114) |
| `reversed_quantifier_false` | [Paper1AClaims.lean line 149](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/Paper1AClaims.lean#L149) |
| `theorem_5_1_wide` | [Paper1AClaims.lean line 295](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/Paper1AClaims.lean#L295) |
| `two_color_counterexample` | [TwoColor.lean line 133](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/TwoColor.lean#L133) |
| `all_bands_negative` | [PellBands.lean line 373](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/PellBands.lean#L373) |
| `theorem_6_2_i` | [Paper1AStair.lean line 91](../01_MICP_Questions_1_and_3_Full_Lean/sources/Paper1AStair.lean#L91) |
| `chi_whole_eq` | [Paper1AStair.lean line 146](../01_MICP_Questions_1_and_3_Full_Lean/sources/Paper1AStair.lean#L146) |
| `residue_test_insufficient_all_d` | [SlowAllD.lean line 123](../01_MICP_Questions_1_and_3_Full_Lean/sources/SlowColors/SlowAllD.lean#L123) |
| `lemmaL_weights` | [MICPLemmaL.lean line 596](../01_MICP_Questions_1_and_3_Full_Lean/sources/SlowColors/MICPLemmaL.lean#L596) |
| `theorem_7_1_ii_log` | [Paper1ASlow.lean line 71](../01_MICP_Questions_1_and_3_Full_Lean/sources/SlowColors/Paper1ASlow.lean#L71) |

## Paper 1B

An Exact Diameter-Growth Criterion for Periodic Decomposition in Rational Mixed-Integer Convex Representability

| Declaration | Source |
|---|---|
| `condition_three_iff` | [Paper1BClaims.lean line 149](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L149) |
| `theorem_1_3` | [Paper1BClaims.lean line 157](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L157) |
| `tex_decomposition` | [Paper1BClaims.lean line 459](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L459) |
| `corollary_1_4` | [Paper1BClaims.lean line 195](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L195) |
| `proposition_3_1_iii` | [Paper1BClaims.lean line 249](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L249) |
| `lemma_2_1` | [Paper1BClaims.lean line 331](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L331) |
| `tex_scale` | [Paper1BClaims.lean line 350](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L350) |

## Paper 2

Unified Exact-Rational Positivity Verification with Kernel-Checked Lean 4 Certificates

| Declaration | Source |
|---|---|
| `Criterion.depth_iff` | [VerifiedCore.lean line 944](../v2/2/lean/VerifiedCore.lean#L944) |
| `Criterion.minimal_depth` | [VerifiedCore.lean line 948](../v2/2/lean/VerifiedCore.lean#L948) |
| `decode` | [VerifiedProgram.lean line 641](../v2/2/lean/VerifiedProgram.lean#L641) |
| `toAffine` | [VerifiedProgram.lean line 695](../v2/2/lean/VerifiedProgram.lean#L695) |
| `Meaning` | [VerifiedProgram.lean line 745](../v2/2/lean/VerifiedProgram.lean#L745) |
| `checkODE` | [VerifiedProgram.lean line 772](../v2/2/lean/VerifiedProgram.lean#L772) |
| `replay` | [VerifiedProgram.lean line 861](../v2/2/lean/VerifiedProgram.lean#L861) |
| `input_to_decision` | [VerifiedProgram.lean line 875](../v2/2/lean/VerifiedProgram.lean#L875) |
| `UTF` | [VerifiedProgram.lean line 882](../v2/2/lean/VerifiedProgram.lean#L882) |
| `decideBytes` | [VerifiedProgram.lean line 885](../v2/2/lean/VerifiedProgram.lean#L885) |
| `output` | [VerifiedProgram.lean line 898](../v2/2/lean/VerifiedProgram.lean#L898) |
| `bytes_sound` | [VerifiedProgram.lean line 901](../v2/2/lean/VerifiedProgram.lean#L901) |
| `file_to_stdout` | [VerifiedProgram.lean line 909](../v2/2/lean/VerifiedProgram.lean#L909) |
| `AllSafe` | [VerifiedProgram.lean line 919](../v2/2/lean/VerifiedProgram.lean#L919) |
| `Failure` | [VerifiedProgram.lean line 926](../v2/2/lean/VerifiedProgram.lean#L926) |
| `printed_positive` | [VerifiedProgram.lean line 954](../v2/2/lean/VerifiedProgram.lean#L954) |
| `printed_negative` | [VerifiedProgram.lean line 963](../v2/2/lean/VerifiedProgram.lean#L963) |
| `ode_lie_output` | [VerifiedProgram.lean line 975](../v2/2/lean/VerifiedProgram.lean#L975) |
| `ode_pd_output` | [VerifiedProgram.lean line 994](../v2/2/lean/VerifiedProgram.lean#L994) |
| `proposal_sound` | [Solve.lean line 11](../v2/2/lean/Solve.lean#L11) |
| `solver_end_to_end` | [Solve.lean line 23](../v2/2/lean/Solve.lean#L23) |
| `main` | [Solve.lean line 40](../v2/2/lean/Solve.lean#L40) |
| `dispatch` | [Main.lean line 5](../v2/2/lean/Main.lean#L5) |
| `main` | [Main.lean line 16](../v2/2/lean/Main.lean#L16) |

## Paper 3A

Positive Powers of Nongenuine Spin Characters of SL₂(F₅)

| Declaration | Source |
|---|---|
| `paper3A_theorem1_local` | [MainLocal.lean line 18](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L18) |
| `paper3A_theorem1_example_local` | [MainLocal.lean line 26](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L26) |
| `paper3A_theorem2_local` | [MainLocal.lean line 36](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L36) |
| `paper3A_theorem2_exactly_six_local` | [MainLocal.lean line 43](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L43) |
| `paper3A_theorem3_local` | [MainLocal.lean line 50](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L50) |
| `locallyGenuine_iff_cone` | [LocalGenuine.lean line 586](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/LocalGenuine.lean#L586) |

## Paper 3B

Maximum Stride Amplitude in Double Cumulative Sums of the Legendre Symbol

| Declaration | Source |
|---|---|
| `theorem1` | [StrideTheorem1.lean line 93](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideTheorem1.lean#L93) |
| `theorem1_five` | [StrideTheorem1.lean line 105](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideTheorem1.lean#L105) |
| `theorem2_bound` | [StrideDefs.lean line 297](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideDefs.lean#L297) |
| `theorem2_sharp_int` | [StrideDefs.lean line 359](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideDefs.lean#L359) |
| `theorem2_sharp` | [StrideDefs.lean line 413](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideDefs.lean#L413) |

## Paper 4

Computing the Relaxation Complexity is Strongly NP-Hard in Every Fixed Dimension d ≥ 3

| Declaration | Source |
|---|---|
| `binary_roundtrip` | [SingleTape.lean line 1277](../v2/4/lean/SingleTape.lean#L1277) |
| `accepted_encoding` | [SingleTape.lean line 1280](../v2/4/lean/SingleTape.lean#L1280) |
| `packet_unique` | [SingleTape.lean line 1326](../v2/4/lean/SingleTape.lean#L1326) |
| `tick` | [SingleTape.lean line 1642](../v2/4/lean/SingleTape.lean#L1642) |
| `PolynomialTime` | [SingleTape.lean line 1678](../v2/4/lean/SingleTape.lean#L1678) |
| `real_time` | [SingleTape.lean line 1949](../v2/4/lean/SingleTape.lean#L1949) |
| `validInput` | [SingleTape.lean line 1983](../v2/4/lean/SingleTape.lean#L1983) |
| `target` | [SingleTape.lean line 2007](../v2/4/lean/SingleTape.lean#L2007) |
| `target_iff` | [SingleTape.lean line 2029](../v2/4/lean/SingleTape.lean#L2029) |
| `StandardStrong` | [SingleTape.lean line 2059](../v2/4/lean/SingleTape.lean#L2059) |
| `all_binary_reductions` | [SingleTape.lean line 2069](../v2/4/lean/SingleTape.lean#L2069) |
| `NPHard` | [SingleTape.lean line 2093](../v2/4/lean/SingleTape.lean#L2093) |
| `hard_each` | [SingleTape.lean line 2097](../v2/4/lean/SingleTape.lean#L2097) |
| `journal_standard` | [SingleTape.lean line 2102](../v2/4/lean/SingleTape.lean#L2102) |
| `journal_hardness` | [SingleTape.lean line 2104](../v2/4/lean/SingleTape.lean#L2104) |
| `InTapeNP` | [TapeNP.lean line 516](../v2/4/lean/TapeNP.lean#L516) |

## Paper 5

Relaxation Complexity Is Not Within an Additive Constant of the Hiding Set Bound in Dimension Three

| Declaration | Source |
|---|---|
| `theorem1_v2` | [Q21Thm2.lean line 38](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L38) |
| `theorem1_gap` | [Q21Thm2.lean line 49](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L49) |
| `theorem1_ratio` | [Q21Thm2.lean line 74](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L74) |
| `theorem1_k11` | [Q21Thm2.lean line 56](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L56) |
| `corollary2_bounds` | [Q21Thm2.lean line 167](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L167) |
| `corollary2_unbounded` | [Q21Thm2.lean line 193](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L193) |
| `question21_negative_v2` | [Q21Thm2.lean line 209](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L209) |
| `hiding_le_relax` | [Q21Ext.lean line 87](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Ext.lean#L87) |
| `Xk_has_relaxation` | [Q21Ext.lean line 125](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Ext.lean#L125) |
| `q21_negative_values` | [Q21Ext.lean line 569](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Ext.lean#L569) |

## Paper 6

Finite Certificates for Relaxation Complexity in Dimension Three: Resolution of a Conjecture of Averkov, Hojny, and Schymura

| Declaration | Source |
|---|---|
| `conjecture10` | [AHS10.lean line 1732](../v2/6/lean/AHS10.lean#L1732) |
| `conjecture10_local` | [AHS10.lean line 1739](../v2/6/lean/AHS10.lean#L1739) |
