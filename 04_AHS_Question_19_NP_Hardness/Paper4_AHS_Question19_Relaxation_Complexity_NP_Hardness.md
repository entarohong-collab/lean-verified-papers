# Computing the Relaxation Complexity is Strongly NP-Hard in Every Fixed Dimension $d \ge 3$

**Complete Manuscript (Averkov–Hojny–Schymura Question 20 / arXiv Question 19) · 20 December 2026**  
*Status: Ready for independent mathematical review. Priority remains subject to external literature review. Evidence grades follow our research constitution: `[Lean 4 verified]` = kernel-checked in Lean 4.35.0 (`leanchecker`, standard axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorry`, zero `native_decide`); `[Written proof]` = written proof invoking cited literature outside Lean; `[Exact computation]` = exact finite rational / integer-programming verification.*

---

## Abstract

The *relaxation complexity* $\mathrm{rc}(X)$ (respectively, *rational relaxation complexity* $\mathrm{rc}_{\mathbb{Q}}(X)$) of a finite full-dimensional lattice-convex set $X \subseteq \mathbb{Z}^d$ is the minimum number of facets of a real (respectively, rational) polyhedron $Q \subseteq \mathbb{R}^d$ satisfying $Q \cap \mathbb{Z}^d = X$. Averkov, Hojny, and Schymura (*Mathematical Programming* **197**(2), 1173–1200, 2023) proved that $\mathrm{rc}(X) = \mathrm{rc}_{\mathbb{Q}}(X)$ is computable for $d = 2$, in polynomial time when the input points are encoded in unary, and asked whether computing $\mathrm{rc}_{\mathbb{Q}}(X)$ is NP-hard (**Question 20** of the published journal version, for $d = 3$; **Question 19** of `arXiv:2105.12509`, for every fixed $d \ge 3$).

We answer this question affirmatively in the strongest possible sense: for every fixed integer $d \ge 3$, computing $\mathrm{rc}(X)$ and computing $\mathrm{rc}_{\mathbb{Q}}(X)$ are **strongly NP-hard**, even when restricted to finite full-dimensional lattice-convex sets $X \subseteq \mathbb{Z}^d$ containing interior integer points (where $\mathrm{rc}(X) = \mathrm{rc}_{\mathbb{Q}}(X)$ and the observer set $\mathrm{obs}(X)$ is finite and polynomially bounded), and under every standard input representation—whether $X$ is given explicitly as a list of all its integer points, or $\mathrm{conv}(X)$ is specified by its vertices ($V$-representation) or facet inequalities ($H$-representation).

Our proof introduces a modular regular-subdivision tile architecture on a uniform $12 \times 12$ integer grid:
1. **Elementary Height-1 Band Lemma and Exact 3D Decomposition (`[Lean 4 verified]`)**: An elementary 4-point centroid height-1 band lemma (requiring no Minkowski–Weyl or Carathéodory machinery) yielding $\mathrm{rc}(X_\varphi) = \mathrm{rc}_{\mathbb{Q}}(X_\varphi) = 5 + \mathrm{FaceCover}(\mathcal{P}, D^\circ)$.
2. **Constant-Crease Tile Assembly (`[Lean 4 verified]`)**: A size-independent constant-crease assembly theorem ($C = 128{,}280$) over a finite library of seven explicit $12 \times 12$ integer tiles (395 faces total, uniform strict-convexity gap $g = 240$) together with continuous $[0,12]^2$ triangulation covering via algebraic directed-edge winding cancellation.
3. **Exact Disjoint-Pigeonhole Reduction from Simple Planar $2P1N$-SAT (`[Lean 4 verified]` for the pigeonhole equivalence; `[Written proof]` for Simple Planar $2P1N$-SAT preprocessing and orthogonal grid drawing)**: Embedding any orthogonal grid drawing of a Simple Planar $2P1N$-SAT instance onto our 7-tile library with $|X_\varphi| = O((n+m)^4)$.
4. **Exact Iterated Prism Dimension Lift (`[Lean 4 verified]`)**: $\mathrm{rc}(X \times \{0,\dots,2S\}) = \mathrm{rc}_{\mathbb{Q}}(X \times \{0,\dots,2S\}) = \mathrm{rc}(X) + 2$, preserving polynomial point-list size $|X^{(d)}| = O((n+m)^{2d-2})$ for every fixed $d \ge 3$.

---

## 1. Introduction and Main Result

Let $X \subseteq \mathbb{Z}^d$ be finite. We say that $X$ is *lattice-convex* if $X = \mathrm{conv}(X) \cap \mathbb{Z}^d$, and *full-dimensional* if $\dim(\mathrm{conv}(X)) = d$. Following Kaibel and Weltge [8] and Averkov, Hojny, and Schymura [2], the *relaxation complexity* $\mathrm{rc}(X)$ (respectively, *rational relaxation complexity* $\mathrm{rc}_{\mathbb{Q}}(X)$) is the minimum number of linear inequalities defining a real (respectively, rational) polyhedron $Q \subseteq \mathbb{R}^d$ with $Q \cap \mathbb{Z}^d = X$.

- For $d \le 4$, $\mathrm{rc}(X) = \mathrm{rc}_{\mathbb{Q}}(X)$ always holds [4], whereas for $d \ge 5$, irrational relaxations can be strictly smaller [1], with the standard simplex $\Delta_d$ achieving $\mathrm{rc}(\Delta_d) = \Theta(\log d)$ [3] versus $\mathrm{rc}_{\mathbb{Q}}(\Delta_d) = d + 1$.
- For $d = 2$, $\mathrm{rc}(X) = \mathrm{rc}_{\mathbb{Q}}(X)$ is computable ([2], Theorem 18); by [2], Remark 19, the algorithm runs in polynomial time when the input points are encoded in unary, whereas the number of observers it inspects can be exponential in the binary encoding size.
- For $d = 3$, $\mathrm{rc}(X) = \mathrm{rc}_{\mathbb{Q}}(X)$ is algorithmically computable ([4], Section 6), while computability for fixed $d \ge 4$ remains open ([2], Question 21). The computational complexity was left explicitly open ([2], Question 20, for $d = 3$; `arXiv:2105.12509`, Question 19, for every fixed $d \ge 3$).

Related but different hardness results concern separating two arbitrary finite point sets by few hyperplanes: Megiddo [12] showed that this $k$-separation problem is NP-complete when $d$ is arbitrary (already for $k = 2$) and when $d = 2$ with $k$ arbitrary, and polynomial when $d$ and $k$ are both fixed; see [13] for a recent three-dimensional variant on the unit sphere. In contrast, a relaxation must separate a lattice-convex set $X$ from all of $\mathbb{Z}^d \setminus X$, and for $d = 2$ the relaxation complexity is polynomial for unary-encoded inputs; so these results do not imply ours.

**Theorem 1.1 (Main Result).** *For every fixed integer $d \ge 3$, deciding whether $\mathrm{rc}(X) \le \tau$ (equivalently, whether $\mathrm{rc}_{\mathbb{Q}}(X) \le \tau$) for a finite full-dimensional lattice-convex set $X \subseteq \mathbb{Z}^d$ containing an interior integer point is **strongly NP-hard** under all three standard input representations: (a) explicit enumeration of all integer points of $X$, (b) vertex representation of $\mathrm{conv}(X)$, and (c) facet inequality representation of $\mathrm{conv}(X)$.*

**Remark 1.2 (Formal Verification Scope).** Every mathematical theorem in Sections 2, 3, and 5, the combinatorial `TiledSATModel` pigeonhole equivalence (Theorem 4.3), all seven concrete $12 \times 12$ integer tiles (395 faces across 169 grid points each), their continuous $[0,12]^2$ covering certificates, and the complete arbitrary-dimension `TileGrid` assembly bridge ($d = 3 + k \ge 3$) are machine-verified in Lean 4.35.0 and three independent external proof checkers (`[Lean 4 verified]`). The outer complexity-theoretic reduction in Section 4—reducing Planar 3-SAT [9] to Simple Planar $2P1N$-SAT [6, 7] via fixed-point preprocessing, degree-splitting cycles, polarity flips, and outerplanar pendant gadgets (Lemma 4.1), embedding $G_\Phi$ via linear-time orthogonal grid drawing [11, 5] onto a boundary-matching `TileGrid` and identifying its non-moat uncovered graph with `TiledSATModel` (Proposition 4.2), and proving polynomial encoding bounds across explicit point lists, $V$-representations, and exact facet $H$-representations $Q_{\mathrm{all}} = \mathrm{conv}(X_\varphi)$—is proved on paper (`[Written proof]`).

---

## 2. Elementary Height-1 Band Lemma and Exact 3D Decomposition `[Lean 4 verified]`

For integers $L_1, L_2 \ge 2$, set $D := \{0,\dots,L_1\} \times \{0,\dots,L_2\} \subseteq \mathbb{Z}^2$ and $D^\circ := \{1,\dots,L_1-1\} \times \{1,\dots,L_2-1\}$. Given $\varphi : D \to \mathbb{Z}$ with $\varphi_{\min} = \min_D \varphi$ and $\varphi_{\max} = \max_D \varphi$, fix $N \ge 2\varphi_{\max} - \varphi_{\min} + 4$ and define
$$X_\varphi := \{(x,y,z) \in \mathbb{Z}^3 : (x,y) \in D,\ \varphi(x,y) \le z \le N\}.$$

A finite nonempty collection $\mathcal{P}$ of pairs $(F, \ell_F)$ ($F \subseteq D$, $\ell_F$ rational affine) is a *regular subdivision of $(D, \varphi)$ with strict gap $g > 0$* if:
- **(R1)** For every $F \in \mathcal{P}$ and $w \in D$, $\ell_F(w) = \varphi(w)$ if $w \in F$, and $\ell_F(w) + g \le \varphi(w)$ if $w \in D \setminus F$.
- **(R2)** For every nonempty $S' \subseteq D$, the centroid $\bar{w} = |S'|^{-1}\sum_{w \in S'} w \in \mathbb{R}^2$ lies in $\mathrm{conv}(F)$ for some $F \in \mathcal{P}$.

**Lemma 2.2 (Elementary Height-1 Band Lemma, `band_subset_face`, `[Lean 4 verified]`).** *If $\mathcal{P}$ has strict gap $g \ge 4$ and $\ell(x,y) = s_1 x + s_2 y + c$ satisfies $\ell(w) \le \varphi(w)$ on $D$, then $S := \{w \in D : \varphi(w) - \ell(w) < 1\}$ is contained in a single face $F \in \mathcal{P}$.*

Define the finite observer set $Y_3 := \{p_1, p_2, p_3, p_4, p_5\} \cup \{y_w : w \in D^\circ\} \subseteq \mathbb{Z}^3 \setminus X_\varphi$, where $y_w := (w_1, w_2, \varphi(w)-1)$ and
$$p_1 = (-1, 1, N-1),\ p_2 = (L_1+1, 1, N-1),\ p_3 = (1, -1, N-1),\ p_4 = (1, L_2+1, N-1),\ p_5 = (1, 1, N+1).$$

**Theorem 2.3 (Exact 3D Face-Cover Decomposition, `rc_lower_bound_faceCover_sep` & `rcQ_upper_bound_faceCover`, `[Lean 4 verified]`).** *Let $\mathcal{P}$ have strict gap $g \ge 4$ and $N \ge 2\varphi_{\max} - \varphi_{\min} + 4$.*
1. *Every list $H$ of real halfspaces separating $(X_\varphi, Y_3)$ induces a face cover $\mathcal{C} \subseteq \mathcal{P}$ of $D^\circ$ with $5 + |\mathcal{C}| \le |H|$.* (In particular, for every pair $(p_i, p_j)$, $(1-t)p_i + t p_j \in B := [0, L_1] \times [0, L_2] \times [\varphi_{\max}, N]$ via $t = \frac{1}{L_1+2}$ for $(p_1,p_2)$; $t = \frac{1}{L_2+2}$ for $(p_3,p_4)$; $t = \frac{1}{2}$ for $(p_1,p_3), (p_1,p_4), (p_2,p_3), (p_1,p_5), (p_3,p_5)$; $t = \frac{1}{L_1}$ for $(p_2,p_4), (p_2,p_5)$; and $t = \frac{1}{L_2}$ for $(p_4,p_5)$.)
2. *Every face cover $\mathcal{C} \subseteq \mathcal{P}$ of $D$ yields an explicit rational relaxation of $X_\varphi$ of size $5 + |\mathcal{C}|$.*

*Consequently, whenever every face cover of $D^\circ$ automatically covers $\partial D$, $\mathrm{rc}(X_\varphi) = \mathrm{rc}_{\mathbb{Q}}(X_\varphi) = 5 + \mathrm{FaceCover}(\mathcal{P}, D^\circ)$.*

---

## 3. Constant-Crease Tile Assembly and the 7 Universal $12 \times 12$ Tiles `[Lean 4 verified]`

For $K = 12$, let $f_{12}(t) := 6\, i(i-1) + i\, r$ where $i = \lfloor t/12 \rfloor$ and $r = t - 12i$.

**Theorem 3.1 (Global Constant-Crease Assembly, `global_tile_assembly_gap`, `[Lean 4 verified]`).** *For any boundary-matching $W \times H$ grid of $12 \times 12$ tiles with range span $\Delta_{\max}$, local $L_1$ slope bound $S_{\max}$, and local strict gap $g > 0$, any constant $C \ge \Delta_{\max} + S_{\max} + g$ (independent of $W, H$) ensures that $\varphi(x,y) := C(f_{12}(x) + f_{12}(y)) + \delta(x,y)$ lifts every local tile face $F$ to a global face exact on $F$ with strict gap $\ge g$ on all of $D \setminus F$.*

At common scale $S_{\mathrm{all}} = 240$, closed sides have constant height $48{,}000$ and open wire sides (port at $t = 6$) have symmetric height profile $[48000, 38400, 28800, 19200, 9600, 0, -240, 0, 9600, 19200, 28800, 38400, 48000]$:

| Tile | Open Ports | Faces | Forced Moats | $\delta$-Range | Max $\|s_x\|+\|s_y\|$ | Min Gap $g$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `BLANK` | none | 1 | 1 | $[48000, 48000]$ | $0$ | — |
| `STRAIGHT` | L, R | 50 | 14 | $[-14520, 48000]$ | $13200$ | $240$ |
| `TURN` (`= CLAUSE_2_ADJ`) | L, T | 50 | 13 | $[-58200, 48000]$ | $21840$ | $240$ |
| `CLAUSE_3` | L, B, R | 62 | 13 | $[-56520, 48000]$ | $21360$ | $240$ |
| `CLAUSE_2_OPP` | L, R | 44 | 10 | $[-7560, 48000]$ | $11520$ | $240$ |
| `VARIABLE_A` (wing neg.) | L(`+`), T(`+`), B(`-`) | 94 | 20 | $[-43680, 48000]$ | $21120$ | $240$ |
| `VARIABLE_B` (middle neg.) | L(`-`), T(`+`), B(`+`) | 94 | 20 | $[-43680, 48000]$ | $21120$ | $240$ |

Across all 395 faces, $\Delta_{\max} = 106{,}200$, $S_{\max} = 21{,}840$, and $g = 240$, giving **$C = 128{,}280$** (`all_seven_tiles_certified`, `universal_constant_bound`, `[Lean 4 verified]`). *(Origin of $S_{\mathrm{all}} = 240$ and $C = 128{,}280$: in the unscaled rational design of the seven $12 \times 12$ tiles, supporting-plane slopes have triangle-determinant denominators dividing $240$; multiplying all heights uniformly by $240$ clears every denominator into exact integers $\delta \in [-58{,}200, 48{,}000]$ with uniform gap $g = 240 \ge 4$, and Theorem 3.1 then gives $C = \Delta_{\max} + S_{\max} + g = 128{,}280$.)* Continuous $[0,12]^2$ covering under all 8 dihedral symmetries (`Sym8`) is verified in `Bridge.lean` via algebraic directed-edge winding cancellation (`triangulation_covers_square`, `tile_*_tri_ok`, `[Lean 4 verified]`).

---

## 4. Reduction from Simple Planar $2P1N$-SAT

- **Lemma 4.1 (NP-Completeness of Simple Planar $2P1N$-SAT, `[Written proof]`):** Starting from Planar 3-SAT [9], iterating tautology deletion, duplicate-literal deduplication, unit propagation, and pure-literal/isolated-variable elimination to a fixed point (outputting fixed constant-size base instances $\Phi_{\mathrm{SAT}} / \Phi_{\mathrm{UNSAT}}$ if solved during preprocessing) leaves clauses of size 2 or 3 over distinct variables (avoiding Tovey's all-3-clause phenomenon [10]) with a simple planar bipartite graph $G_\Phi$ where every variable has $\ge 1P$ and $\ge 1N$. Degree-$k$ ($k \ge 4$) alternating variable-cycle splitting [6, 7], $(1P,2N)$ polarity flipping, and an outerplanar 3-variable 5-clause pendant gadget $(x \vee a), (a \vee b), (\neg a \vee c), (b \vee c), (\neg b \vee \neg c)$ on $(1P,1N)$ variables convert every variable to exact $(2P, 1N)$ occurrences while preserving simplicity, planarity, and satisfiability.
- **Proposition 4.2 (Orthogonal Grid Embedding, Exact Arm Parity, and `TiledSATModel` Identification, `[Written proof]`):** Applying Valiant [11] and Biedl–Kant [5] to each connected component of $G_\Phi$ ($\Delta \le 3$, $|V_c| \ge 5$), separating components by `BLANK` columns, and framing with a 1-tile `BLANK` border produces a boundary-matching $W \times H$ tile grid ($W, H = O(n+m)$). Non-incident shared walls are Closed (`48,000`) on both sides with zero uncovered boundary vertices; `{VARIABLE_A, VARIABLE_B} × Sym8` and `{CLAUSE_3, CLAUSE_2_OPP, TURN} × Sym8` realize all $12$ variable `(port, polarity)` configurations and all $10$ clause port subsets; every edge $r$ routed through $k_r \ge 0$ wire tiles forms an uncovered arm of exact even vertex count $|A_r| = (5 + 13 k_r + 6) - (k_r + 1) = 10 + 12 k_r = 2 L_r$ ($L_r = 5 + 6 k_r \ge 5$); every forced moat witness (including outer `BLANK` border tiles covering $\partial D$) lies strictly in $D^\circ$; the remaining uncovered vertices coincide exactly with the uncovered vertex set of the `TiledSATModel` encoding $\Phi$; every non-moat face of $\mathcal{P}$ meets these vertices either not at all or in an admissible pattern of `AdmFace`, and all cycle edges, the three literal triples of each variable, all consecutive arm pairs, and all clause-tip pairs occur among the non-moat faces. Moreover, `triangulation_covers_square` implies $Q_{\mathrm{all}} = \mathrm{conv}(X_\varphi)$ over $\mathbb{R}^3$ with zero fractional vertices, bounding point-list, $V$-representation, and exact facet $H$-representation sizes polynomially.
- **Theorem 4.3 (Exact Disjoint-Pigeonhole Equivalence, `pigeonhole_sat_iff_faceCover`, `[Lean 4 verified]`):**
  $$\Phi \text{ is satisfiable} \iff \mathrm{FaceCover}(\mathcal{P}, D^\circ) \le B + 4n + \sum_{r=1}^{3n} L_r.$$

---

## 5. Exact Iterated Prism Dimension Lift for Every Fixed $d \ge 4$ `[Lean 4 verified]`

For $X \subseteq \mathbb{Z}^d$ and $S \ge 1$, define $\mathrm{Prism}(X, S) := X \times \{0,\dots,2S\} \subseteq \mathbb{Z}^{d+1}$ and $\mathrm{ObsLift}(Y, x_0, S) := \{(x_0, -1), (x_0, 2S+1)\} \cup \{(y, S) : y \in Y\}$.

**Theorem 5.1 (Exact Prism Lift, `prism_lift_lower_sep` & `prism_lift_upper_rat`, `[Lean 4 verified]`).** *If $x_0 \in X$ satisfies $x_0 + [-1,1]^d \subseteq \mathrm{conv}(X)$ and $\|y - x_0\|_\infty \le S$ on $Y \subseteq \mathbb{Z}^d \setminus X$, then every real separator of $(\mathrm{Prism}(X, S), \mathrm{ObsLift}(Y, x_0, S))$ has size at least $2$ plus a real separator of $(X, Y)$, every rational relaxation of $X$ lifts to a rational relaxation of $\mathrm{Prism}(X, S)$ of size $+2$, and $x_0' = (x_0, S)$ preserves the unit $L_\infty$-box invariant with radius $S + 1$.*

**Corollary 5.2 (`assembled_tiles_rc_exact_all_dims`, `[Lean 4 verified]`).** *Iterating Theorem 5.1 $k = d - 3$ times yields $\mathrm{rc}(X^{(d)}) = \mathrm{rc}_{\mathbb{Q}}(X^{(d)}) = 5 + 2(d-3) + \mathrm{FaceCover}(\mathcal{P}, D^\circ)$ with $|X^{(d)}| = O((n+m)^{2d-2})$, establishing Theorem 1.1 for every fixed $d \ge 3$.*

---

## 6. Machine-Checked Lean 4.35.0 Formalization and Independent Benchmarks

With the sole exception of the outer complexity-theoretic reduction in Section 4 (Lemma 4.1, Proposition 4.2 including the `TileGrid` $\leftrightarrow$ `TiledSATModel` identification, and the polynomial encoding size bounds), every mathematical theorem, lemma, corollary, and concrete tile constant in this paper is formally verified in Lean 4.35.0 (`-DwarningAsError=true`, `leanchecker`, external independent kernels `nanoda_bin` `15,203` decls / `con-leche --verified` `14,133` decls / `con-ron --verified` `14,133` decls), with zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only:

| Paper Result | Lean Module | Certified Declaration |
| :--- | :--- | :--- |
| Lemma 2.2 (Height-1 band) | `Core.lean` | `band_subset_face` |
| Theorem 2.3 (3D lower/upper) | `Core.lean` | `rc_lower_bound_faceCover_sep`, `rcQ_upper_bound_faceCover` |
| Theorem 3.1 (Global crease) | `Core.lean` | `global_tile_assembly_gap` |
| Theorem 4.3 (Pigeonhole) | `Core.lean` | `pigeonhole_sat_iff_faceCover` |
| Theorem 5.1 & Cor. 5.2 ($d \ge 3$) | `Core.lean` | `prism_lift_lower_sep`, `rc_lower_bound_all_dims`, `rcQ_upper_bound_all_dims` |
| All 7 tiles, 395 faces, $C = 128{,}280$ | `Tiles.lean` | `all_seven_tiles_certified`, `universal_constant_bound`, `tile_*_comb_ok` |
| Continuous $[0,12]^2$ cover | `Bridge.lean` | `triangulation_covers_square`, `tileKind_tri_ok` |
| End-to-end 7-tile $\times$ all $d \ge 3$ | `Bridge.lean` | `assembled_tiles_rc_exact_all_dims` |

### End-to-End Exact Integer Convexity and MILP / Exact Branch-and-Bound Benchmarks `[Exact computation]`

| Benchmark Instance | Tiles Used | Grid | Moats $B$ | Target | Exact Opt | Exact $\mathrm{rc} = \mathrm{rc}_{\mathbb{Q}}$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 2-Var UNSAT (`VARIABLE_A`) | 5 types | $7 \times 5$ | $178$ | $74$ | **$75 > 74$** | $258$ |
| 2-Var SAT (`VARIABLE_A`) | 5 types | $7 \times 5$ | $178$ | $74$ | **$74 = 74$** | $257$ |
| 1-Var SAT (`CLAUSE_3`) | 5 types | $5 \times 6$ | $173$ | $73$ | **$73 = 73$** | $251$ |
| 2-Var UNSAT (`VARIABLE_B`) | 5 types | $8 \times 5$ | $238$ | $104$ | **$105 > 104$** | $348$ |
| 2-Var SAT (`VARIABLE_B`) | 6 types | $8 \times 5$ | $238$ | $104$ | **$104 = 104$** | $347$ |
| 3-Var UNSAT (3-cl. + 2-cl.) | 6 types | $11 \times 6$ | $421$ | $183$ | **$184 > 183$** | $610$ |
| 3-Var SAT (all 7 tiles) | **all 7 types** | $11 \times 6$ | $421$ | $183$ | **$183 = 183$** | $609$ |

---

## Declarations

### Data and code availability
All three Lean 4.35.0 modules (`Tiles.lean`, `Core.lean`, and `Bridge.lean`), the certified tile specification (`verified_tiles_k12.json`), the standalone exact-rational and MILP verification scripts, the package audit script, and the SHA-256 manifest are archived in the companion artifact package (`04_AHS_Question_19_NP_Hardness`).

### Competing interests
The author declares no competing financial or non-financial interests.

### AI usage disclosure
During the preparation of this research and manuscript, large language model systems (Anthropic Claude and Google Gemini) were used for mathematical exploration, synthesis of the $12 \times 12$ tile library, proof drafting, Lean 4 formalization, automated verification and MILP benchmark scripting, adversarial internal auditing, and LaTeX typesetting. Every Lean 4 declaration in Section 6 was independently compiled from scratch and verified by the Lean 4.35.0 kernel, `leanchecker`, `nanoda_bin`, `con-leche`, and `con-ron` using standard axioms only, and all seven end-to-end 3D benchmarks were verified by deterministic exact integer and MILP scripts. The written exposition (including the outer complexity-theoretic reduction in Section 4), definition alignment with [2], literature comparisons, and priority statements remain the responsibility of the human author and are submitted for standard independent peer review.

---

## References

1. M. Aprile, G. Averkov, M. Di Summa, and C. Hojny, *The role of rationality in integer-programming relaxations*, Math. Program. **205**(1–2) (2024), 745–771 (`arXiv:2206.12253`).
2. G. Averkov, C. Hojny, and M. Schymura, *Computational aspects of relaxation complexity: possibilities and limitations*, Math. Program. **197**(2) (2023), 1173–1200 (`arXiv:2105.12509`).
3. G. Averkov, S. Keil, and S. Weltge, *The relaxation complexity of the standard simplex is logarithmic*, Math. Program. (2026), `doi:10.1007/s10107-026-02440-3`; `arXiv:2606.11852`.
4. G. Averkov and M. Schymura, *Complexity of linear relaxations in integer programming*, Math. Program. **194**(1–2) (2022), 191–227.
5. T. C. Biedl and G. Kant, *A better heuristic for orthogonal graph drawings*, Comput. Geom. **9**(3) (1998), 159–180.
6. E. Dahlhaus, D. S. Johnson, C. H. Papadimitriou, P. D. Seymour, and M. Yannakakis, *The complexity of multiterminal cuts*, SIAM J. Comput. **23**(4) (1994), 864–894.
7. M. R. Fellows, J. Kratochvíl, M. Middendorf, and F. Pfeiffer, *The complexity of induced minors and related problems*, Algorithmica **13**(3) (1995), 266–282.
8. V. Kaibel and S. Weltge, *Lower bounds on the sizes of integer programs without additional variables*, Math. Program. **154**(1–2) (2015), 407–425.
9. D. Lichtenstein, *Planar formulae and their uses*, SIAM J. Comput. **11**(2) (1982), 329–343.
10. C. A. Tovey, *A simplified NP-complete satisfiability problem*, Discrete Appl. Math. **8**(1) (1984), 85–89.
11. L. G. Valiant, *Universality considerations in VLSI circuits*, IEEE Trans. Comput. **C-30**(2) (1981), 135–140.
12. N. Megiddo, *On the complexity of polyhedral separability*, Discrete Comput. Geom. **3**(4) (1988), 325–337.
13. G. Guo, *Three-dimensional polyhedral separation on the unit sphere is NP-complete*, `arXiv:2612.20401` (2026).
