# Strong NP-hardness of relaxation complexity

This revision answers the dimension-three question of Averkov, Hojny and Schymura, journal Question 20, and the fixed-dimension question in their [preprint](https://arxiv.org/abs/2105.12509), Question 19. Read [Paper4.pdf](Paper4.pdf), [SingleTape.lean](SingleTape.lean), [TapeNP.lean](TapeNP.lean) and [AHS20.lean](AHS20.lean). The numbers in the older module names refer to the preprint.

## Final results on bit strings

The new module [SingleTape.lean](SingleTape.lean) uses the namespace `AuditQ20.Bit`. The final theorems require no simulator, clock certificate, routing data or oracle from the reader.

* `all_binary_reductions (k : ℕ) : StandardStrong k` at line 2069 gives one family of instances in dimension 3 + k. It proves correctness and polynomial output length and time for the point, vertex and irredundant inequality encodings. In each format the same bit function works for the real and rational decisions. The existential witnesses include the machines themselves.
* `hard_each (k : ℕ) (e : Format) (j : FieldChoice) : NPHard (target k e j)` at line 2097 is the bit-language many-one theorem. See the actual quantifiers at lines 2059 and 2093. The dimension-three specializations are `journal_standard` (2102) and `journal_hardness (e : Format) : NPHard (target 0 e .rational)` (2104).
* `target` (2007) asks for a valid description whose set admits a relaxation with at most the prescribed number of inequalities. Malformed strings have no valid description. `same_hull` (2010) and `target_iff` (2029) show that choosing another witness cannot alter the decision. The promise of equal optima holds on the image of the reduction.
* `PolynomialTime` (1678) uses a deterministic machine with a finite control, a finite tape alphabet, a two-way infinite tape and a single head. Each transition reads one cell, writes one cell and moves by at most one position. Only binary input and output symbols appear on the initial and final tapes, besides blank cells. The head starts and finishes at position zero. The machine has no outgoing transition from its halt state.

## How to audit the simulation

1. The four tokens for zero, positive sign, negative sign and pairing have codes 00, 01, 10 and 11. The signed unary code has exactly twice the charged word size in bits. See `put_unique` (1166), `bit_length` (1224), `binary_roundtrip` (1277), `accepted_encoding` (1280) and `packet_unique` (1326).
2. `PF.op` (881) covers the 15 primitives. This includes signed Euclidean quotient and remainder with zero divisor handled explicitly. `traverse` (1013) treats recursive calls with zero, one or two children by a stack of return markers. `sim_all` (1067) quantifies over every word program and execution. The program and polynomial are fixed before the input is supplied. `to_bits` (1434) includes both bit conversions.
3. `places` (1468) enumerates finite control locations. `E.trace` (1504) and `E.driver` (1540) give a bounded transition trace. Read `tick` (1642), `onTape_injective` (1685) and `unique_halt` (1718) for the exact single-tape semantics. `machine` (1740) implements five tracks within one finite cell alphabet. `driver_step` (1921) includes the return sweep. `Trace.simulation` (1937) and `real_time` (1949) bound actual transitions by `T*(4*(m+5*T)+2)` for input length m and stack time bound T. `standard_of_fast` (1965) composes the bounds into a polynomial. Section 8 of the paper explains the construction.

## Earlier stages of the proof

* In [TapeNP.lean](TapeNP.lean), `AuditQ20.Tape.strong_from_tapes (k : ℕ) : TapeStrong k` at line 796 and `journal_from_tapes : TapeStrong 0` at line 799 take arbitrary languages of polynomially clocked, two-way, binary-branching nondeterministic single-tape machines. See `InTapeNP` (516) and `TapeStrong` (787). The machine, clock and quantifiers are part of the definitions. The reductions have no advice or external computation hypotheses.
* In [AHS20.lean](AHS20.lean), `AuditQ20.Representation.strong_all (k : ℕ) : Strong k` at line 5257, and `journal_question20 : Strong 0` at line 5272.
* `Strong` at line 5248 quantifies over all languages in `Ports.InNP` (4176). This is polynomial-time uniform Boolean verification with an existential string of prescribed length. `Family.uniform` requires one fixed polynomial-time program constructing both that length and the verifier from the unary input length.
* `Machine.Fast` (2384) requires a fixed program, a polynomial with natural coefficients, and a bounded execution on every input. The machine is defined at lines 2208–2367, with deterministic semantics. Lean proves the passage from the above tape machines to uniform verifiers, and the program bounds for all outputs. The final module implements this program model by the ordinary single-tape definition above. The paper also discusses familiar alternative conventions for defining NP. The formal theorem fixes one explicit standard convention.
* `Ports.Solves` (4206) includes the original promises, an interior lattice point, equality of the two optima on the reduction's images, and both threshold equivalences. `Instance.proper` (2089) ranges over actual real relaxations. See `IsRelaxation` and `IsRatRelaxation` in [Core.lean](sources/Core.lean).
* `CorrectV` and `CorrectH` (5167–5174) refer to the real convex hull. They certify duplicate-free output, exact vertices and a strict witness for irredundancy of each halfspace. Three polynomial-time programs include the same threshold.

## From the nondeterministic clock to a polytope

For the tape machine, `TM.verify_iff` (628) proves acceptance in both directions. A certificate includes choices and a table of state-symbol flags. The transition implications force the true entry on a shrinking interval at every time. Extra flags cannot hide a rejecting run. `Test.range` (328) and `byTests` (408) give a polynomial-time uniform compiler for the tests, including their offsets and unary gate references. The result is `uniform_of_tape` (770).

The earlier occurrence theorem accepts routing data. This proof builds the drawing itself. Read `exact_menu`, `network_iff`, `Plan.complete` and `Plan.sound` first. The exact actions on complementary bit pairs implement NAND and adjacent exchange. `Gates.close_iff` and `cells_iff` transfer an arbitrary masked NAND circuit to the padded grid. A mismatch maps to a valid negative instance. `compile_spec` and `writeInstance` establish correctness and the running-time bound. `bounded_separate`, `corners_exact`, `walls_exact`, `irredundant`, `describe` and `all_times` supply the vertex and halfspace conversions.

The seven earlier original sources are preserved under [sources](sources) to build the shared supplement, including four from the finite-witness problem. No conclusion of Paper 6 is assumed. [Proof index](checks/proof-index.json) gives line numbers for 192 public proofs in SingleTape, 406 in AHS20, 58 in TapeNP and 82 in the reused supplements. [Changes](checks/Paper4.diff) compares the manuscript to the first release.

## Verification

Use Python 3.10+, Lean 4.35.0 and a built Mathlib package tree matching [package-revisions.json](checks/package-revisions.json). From this directory run

```
python -I -B replay.py --verify-only
python -I -B replay.py --bin PATH_TO_LEAN_BIN --packages PATH_TO_BUILT_LAKE_PACKAGES
```

The first command checks file hashes, declaration indices, dependency fingerprints and logs. The second also rebuilds twelve modules from source in a fresh temporary directory and checks the five supplements with stock leanchecker. For this revision we checked the source and object fingerprints of all eleven prior modules and reused their compiled objects. We compiled SingleTape with warnings treated as errors and checked it with stock leanchecker. The archive includes the prior module logs. An empty checker log is normal on success. Exit codes are in [q-verification.json](checks/q-verification.json), [tape-verification.json](checks/tape-verification.json) and [single-verification.json](checks/single-verification.json). The axiom reports for all 738 indexed proofs contain at most `propext`, `Classical.choice` and `Quot.sound`. No binaries or external solver outputs are needed from this package.
