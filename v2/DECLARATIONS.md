# Lean declaration index for the second edition

The links point to 63 theorems and 19 definitions. Each line number refers to the source file on this branch (`palomar-submission`), where the module header shifts the lines of the Zenodo archives. The additional checks in the supplements are separate.

## Paper 1A

The Midpoint Condition, Exact Chromatic Thresholds, and Residue Tests in Mixed-Integer Convex Representability

| Declaration | Source |
|---|---|
| `question_one_negative` | [PellMidpoint.lean line 302](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/PellMidpoint.lean#L302) |
| `S_bound_exactly_two` | [Paper1AQ1Bridge.lean line 164](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/Paper1AQ1Bridge.lean#L164) |
| `max_forbidden_family_eq_two` | [Paper1AClaims.lean line 111](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/Paper1AClaims.lean#L111) |
| `reversed_quantifier_false` | [Paper1AClaims.lean line 146](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/Paper1AClaims.lean#L146) |
| `theorem_5_1_wide` | [Paper1AClaims.lean line 292](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/Paper1AClaims.lean#L292) |
| `two_color_counterexample` | [TwoColor.lean line 138](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/TwoColor.lean#L138) |
| `all_bands_negative` | [PellBands.lean line 376](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q1/PellBands.lean#L376) |
| `theorem_6_2_i` | [Paper1AStair.lean line 96](../01_MICP_Questions_1_and_3_Full_Lean/sources/Paper1AStair.lean#L96) |
| `chi_whole_eq` | [Paper1AStair.lean line 151](../01_MICP_Questions_1_and_3_Full_Lean/sources/Paper1AStair.lean#L151) |
| `residue_test_insufficient_all_d` | [SlowAllD.lean line 128](../01_MICP_Questions_1_and_3_Full_Lean/sources/SlowColors/SlowAllD.lean#L128) |
| `lemmaL_weights` | [MICPLemmaL.lean line 601](../01_MICP_Questions_1_and_3_Full_Lean/sources/SlowColors/MICPLemmaL.lean#L601) |
| `theorem_7_1_ii_log` | [Paper1ASlow.lean line 74](../01_MICP_Questions_1_and_3_Full_Lean/sources/SlowColors/Paper1ASlow.lean#L74) |

## Paper 1B

An Exact Diameter-Growth Criterion for Periodic Decomposition in Rational Mixed-Integer Convex Representability

| Declaration | Source |
|---|---|
| `condition_three_iff` | [Paper1BClaims.lean line 154](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L154) |
| `theorem_1_3` | [Paper1BClaims.lean line 162](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L162) |
| `tex_decomposition` | [Paper1BClaims.lean line 464](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L464) |
| `corollary_1_4` | [Paper1BClaims.lean line 200](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L200) |
| `proposition_3_1_iii` | [Paper1BClaims.lean line 254](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L254) |
| `lemma_2_1` | [Paper1BClaims.lean line 336](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L336) |
| `tex_scale` | [Paper1BClaims.lean line 355](../01_MICP_Questions_1_and_3_Full_Lean/sources/Q3/Paper1BClaims.lean#L355) |

## Paper 2

Unified Exact-Rational Positivity Verification with Kernel-Checked Lean 4 Certificates

| Declaration | Source |
|---|---|
| `Criterion.depth_iff` | [VerifiedCore.lean line 949](../v2/2/lean/VerifiedCore.lean#L949) |
| `Criterion.minimal_depth` | [VerifiedCore.lean line 953](../v2/2/lean/VerifiedCore.lean#L953) |
| `decode` | [VerifiedCore.lean line 1958](../v2/2/lean/VerifiedCore.lean#L1958) |
| `toAffine` | [VerifiedCore.lean line 2012](../v2/2/lean/VerifiedCore.lean#L2012) |
| `Meaning` | [VerifiedCore.lean line 2062](../v2/2/lean/VerifiedCore.lean#L2062) |
| `checkODE` | [VerifiedCore.lean line 2089](../v2/2/lean/VerifiedCore.lean#L2089) |
| `replay` | [VerifiedCore.lean line 2178](../v2/2/lean/VerifiedCore.lean#L2178) |
| `input_to_decision` | [VerifiedCore.lean line 2192](../v2/2/lean/VerifiedCore.lean#L2192) |
| `UTF` | [VerifiedCore.lean line 2199](../v2/2/lean/VerifiedCore.lean#L2199) |
| `decideBytes` | [VerifiedCore.lean line 2202](../v2/2/lean/VerifiedCore.lean#L2202) |
| `output` | [VerifiedCore.lean line 2215](../v2/2/lean/VerifiedCore.lean#L2215) |
| `bytes_sound` | [VerifiedCore.lean line 2218](../v2/2/lean/VerifiedCore.lean#L2218) |
| `file_to_stdout` | [VerifiedCore.lean line 2226](../v2/2/lean/VerifiedCore.lean#L2226) |
| `AllSafe` | [VerifiedCore.lean line 2236](../v2/2/lean/VerifiedCore.lean#L2236) |
| `Failure` | [VerifiedCore.lean line 2243](../v2/2/lean/VerifiedCore.lean#L2243) |
| `printed_positive` | [VerifiedCore.lean line 2271](../v2/2/lean/VerifiedCore.lean#L2271) |
| `printed_negative` | [VerifiedCore.lean line 2280](../v2/2/lean/VerifiedCore.lean#L2280) |
| `ode_lie_output` | [VerifiedCore.lean line 2292](../v2/2/lean/VerifiedCore.lean#L2292) |
| `ode_pd_output` | [VerifiedCore.lean line 2311](../v2/2/lean/VerifiedCore.lean#L2311) |
| `proposal_sound` | [Solve.lean line 16](../v2/2/lean/Solve.lean#L16) |
| `solver_end_to_end` | [Solve.lean line 28](../v2/2/lean/Solve.lean#L28) |
| `main` | [Solve.lean line 45](../v2/2/lean/Solve.lean#L45) |
| `dispatch` | [Main.lean line 10](../v2/2/lean/Main.lean#L10) |
| `main` | [Main.lean line 21](../v2/2/lean/Main.lean#L21) |

## Paper 3A

Positive Powers of Nongenuine Spin Characters of SL₂(F₅)

| Declaration | Source |
|---|---|
| `paper3A_theorem1_local` | [MainLocal.lean line 23](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L23) |
| `paper3A_theorem1_example_local` | [MainLocal.lean line 31](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L31) |
| `paper3A_theorem2_local` | [MainLocal.lean line 41](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L41) |
| `paper3A_theorem2_exactly_six_local` | [MainLocal.lean line 48](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L48) |
| `paper3A_theorem3_local` | [MainLocal.lean line 55](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/MainLocal.lean#L55) |
| `locallyGenuine_iff_cone` | [LocalGenuine.lean line 591](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3a/Paper3A/LocalGenuine.lean#L591) |

## Paper 3B

Maximum Stride Amplitude in Double Cumulative Sums of the Legendre Symbol

| Declaration | Source |
|---|---|
| `theorem1` | [StrideTheorem1.lean line 98](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideTheorem1.lean#L98) |
| `theorem1_five` | [StrideTheorem1.lean line 110](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideTheorem1.lean#L110) |
| `theorem2_bound` | [StrideDefs.lean line 302](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideDefs.lean#L302) |
| `theorem2_sharp_int` | [StrideDefs.lean line 364](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideDefs.lean#L364) |
| `theorem2_sharp` | [StrideDefs.lean line 418](../03_SL2F5_Spin_and_Legendre_Stride_Full_Lean/sources/paper3b/StrideDefs.lean#L418) |

## Paper 4

Computing the Relaxation Complexity is Strongly NP-Hard in Every Fixed Dimension d ≥ 3

| Declaration | Source |
|---|---|
| `binary_roundtrip` | [SingleTape.lean line 1282](../v2/4/lean/SingleTape.lean#L1282) |
| `accepted_encoding` | [SingleTape.lean line 1285](../v2/4/lean/SingleTape.lean#L1285) |
| `packet_unique` | [SingleTape.lean line 1331](../v2/4/lean/SingleTape.lean#L1331) |
| `tick` | [SingleTape.lean line 1647](../v2/4/lean/SingleTape.lean#L1647) |
| `PolynomialTime` | [SingleTape.lean line 1683](../v2/4/lean/SingleTape.lean#L1683) |
| `real_time` | [SingleTape.lean line 1954](../v2/4/lean/SingleTape.lean#L1954) |
| `validInput` | [SingleTape.lean line 1988](../v2/4/lean/SingleTape.lean#L1988) |
| `target` | [SingleTape.lean line 2012](../v2/4/lean/SingleTape.lean#L2012) |
| `target_iff` | [SingleTape.lean line 2034](../v2/4/lean/SingleTape.lean#L2034) |
| `StandardStrong` | [SingleTape.lean line 2064](../v2/4/lean/SingleTape.lean#L2064) |
| `all_binary_reductions` | [SingleTape.lean line 2074](../v2/4/lean/SingleTape.lean#L2074) |
| `NPHard` | [SingleTape.lean line 2098](../v2/4/lean/SingleTape.lean#L2098) |
| `hard_each` | [SingleTape.lean line 2102](../v2/4/lean/SingleTape.lean#L2102) |
| `journal_standard` | [SingleTape.lean line 2107](../v2/4/lean/SingleTape.lean#L2107) |
| `journal_hardness` | [SingleTape.lean line 2109](../v2/4/lean/SingleTape.lean#L2109) |
| `InTapeNP` | [TapeNP.lean line 521](../v2/4/lean/TapeNP.lean#L521) |

## Paper 5

Relaxation Complexity Is Not Within an Additive Constant of the Hiding Set Bound in Dimension Three

| Declaration | Source |
|---|---|
| `theorem1_v2` | [Q21Thm2.lean line 43](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L43) |
| `theorem1_gap` | [Q21Thm2.lean line 54](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L54) |
| `theorem1_ratio` | [Q21Thm2.lean line 79](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L79) |
| `theorem1_k11` | [Q21Thm2.lean line 61](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L61) |
| `corollary2_bounds` | [Q21Thm2.lean line 172](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L172) |
| `corollary2_unbounded` | [Q21Thm2.lean line 198](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L198) |
| `question21_negative_v2` | [Q21Thm2.lean line 214](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Thm2.lean#L214) |
| `hiding_le_relax` | [Q21Ext.lean line 92](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Ext.lean#L92) |
| `Xk_has_relaxation` | [Q21Ext.lean line 130](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Ext.lean#L130) |
| `q21_negative_values` | [Q21Ext.lean line 574](../05_AHS_Question_21_Hiding_Set_Gap/sources/lean/Q21Ext.lean#L574) |

## Paper 6

Finite Certificates for Relaxation Complexity in Dimension Three: Resolution of a Conjecture of Averkov, Hojny, and Schymura

| Declaration | Source |
|---|---|
| `conjecture10` | [AHS10.lean line 1737](../v2/6/lean/AHS10.lean#L1737) |
| `conjecture10_local` | [AHS10.lean line 1744](../v2/6/lean/AHS10.lean#L1744) |
