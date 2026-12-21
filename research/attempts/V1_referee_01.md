# V1 · Independent referee report for the mixture manuscript

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V1_referee_01, V1 for W1 |
| Agent and date claimed | referee, 2026-12-21 |
| Starting revision | Manuscript and proof at `e18b6d59978db9ee8fa4401c63476e5dab3f3292e72b13401ec4eb537428e828` |
| Exact question and method | Does [the mixture manuscript](../manuscripts/mixture.md) state and justify exactly its claimed results? Reconstruct the argument, test boundary cases, check the formal correspondence and compare primary sources. |
| Dependencies and their verification status | F1 previously verified per the [board](../BOARD.md). Coordinator to repeat the kernel checks independently at the proof revision `9b2858b` recorded in the manuscript. |

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| W1-F | [The entire frozen proposition](../../Statement.lean#L122-L129), for every universe, arbitrary measurable space, $n\ge1$, $M\ge2$ and family of probability laws. Attainment of the dual minimum for every dominating probability, and $r\ge B\ge 1-\sqrt{1-r}\ge r/2$. | proved | [F1](F1_formal_01.md#formal-verification) and [replay](../logs/f1-a0bfb55.log) | F1, unchanged proof sources |

V1 reviews the presentation of this previously verified result. The checks below are independent derivations of its components. There is no additional theorem or numerical result.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `e18b6d5` after publication at `7503e83` | Reconstructed the argument, compared the source map and read both cited papers. | No mathematical objection to the theorem. | The abstract referred to the true law when labels can coincide in law. Its description of the minimum could also imply a rule attaining the infimum. | The displayed definition and theorem were precise. |
| 2026-12-21, `1ea29c1` | Read the amended abstract and reviewed the diff. Checked the revision of the recorded replay against the planned validation revision. | Both wording issues resolved. The only manuscript change is the abstract. | The first replay log refers to `a0bfb55`. The coordinator confirmed the separate clean validation at `9b2858b` was underway. | The source files coincide. No correction to the proof or its correspondence is needed. |

## Independent audit

**Decision and duality.** At every sample the rule coordinates are nonnegative and sum to one. They are integrable against each probability law. Thus the sum of all off-diagonal selection probabilities for truth $i$ is $1-P_iK_i$, with the truth index held fixed. For an independent check, let $A$ be the set of success vectors $(P_iK_i)_i$. Constant decisions show nonemptiness, mixing rules gives convexity and $A\subset[0,1]^M$. By [Sion, p. 174, corollary following Theorem 3.4](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf#page=5), applied to the continuous bilinear pairing with the compact simplex,

$$1-r=\sup_{x\in A}\min_i x_i=\inf_{w\in\Delta}\sup_{x\in A}w\cdot x.$$

The last objective is $1$-Lipschitz in the $\ell^1$ norm, so a minimum exists. The manuscript's separation proof reaches the same conclusion without closing $A$. Its open lower orthant is disjoint from the error set even at $r=0$. A negative coefficient would violate the upper bound along a negative coordinate ray. After normalization the supremum on the orthant is exactly $r$. The opposite inequality follows by taking the supremum of the minimum success coordinate.

For every dominating probability, replace each infinite one-coordinate density by zero on its measurable null set. The resulting product has the correct integrals on rectangles by factorization, including total mass one. Finite-measure uniqueness applies on the product sigma algebra. The weighted maximum is bounded by the integrable weighted sum. Dividing each indicator of equality to the maximum by the sum of these indicators gives a measurable maximizer everywhere, including all-zero ties. These arguments require neither a standard Borel space nor a minimax rule attaining the infimum.

**Binary tests and optimization.** Write $a'=a/(a-1)$. Hölder and $f^{a'}\le f$ give $(Pf)^{a'}\le (Qf)\exp D_a(P\Vert Q)$ in the finite forward case. This implies $F_a\le Qf$ without dividing by $Qf$. Interchanging the measures on $1-f$ yields $Q(1-f)\le [P(1-f)]^{1/a'}\exp(D_a(Q\Vert P)/a')$ in the finite reverse case. In either direction a missing absolute continuity relation or divergent moment drops that term by the prescribed convention. In particular $\varepsilon>0$ prevents an indeterminate reverse product. Each maximum is nonnegative and remains bounded by $Q_wK_i$ for every order given a feasible rule. The summation uses exactly one $w$, so its upper bound is one. A fixed rule establishes admissibility at $1$. Any rule with error less than $B$ would make a strictly intermediate positive tolerance admissible. This argument uses no attainment of any supremum or of the tolerance infimum.

**Accuracy.** Independently of the scalar square argument, set $I=\{i:w_i>0\}$ for a dual minimizer and put $h_i=dP_i/dQ_w$ on $I$. Domination $w_iP_i\le Q_w$ gives $1\le Q_wh_i^2\le 1/w_i$ by Cauchy–Schwarz and $Q_wh_i=1$. Write $b_i=1/(Q_wh_i^2)$ there. The posterior rule has $u_i=w_i/b_i$ on $I$. Its normalization follows by uniqueness of densities of $Q_w$ with respect to itself. Correcting a measurable exceptional set changes no $u_i$ on $I$, even though a zero-weight law may charge the entire exceptional set. Cauchy–Schwarz gives

$$1=\left(\sum_{i\in I}w_i\right)^2
\le \left(\sum_{i\in I} b_i\right)\left(\sum_{i\in I}w_i u_i\right)
\le \left(\sum_{i\in I} b_i\right)(1-r).$$

The admissible order-two forward constraint implies $(1-\varepsilon)^2\sum_{i\in I}b_i\le1$ because all omitted contributions are nonnegative. Combining gives $(1-\varepsilon)^2\le1-r$, also at $\varepsilon=1$. The manuscript's termwise square expands to its stated inequality, and the zero-weight case only needs $b_i\ge0$. Finally $2(1-\sqrt{1-r})-r=(1-\sqrt{1-r})^2$. No division by a vanishing tolerance or a zero weight occurs.

**Attempts to falsify.** With coincident laws, each binary supremum is $1-\varepsilon$ by taking $a$ arbitrarily large. Uniform randomization and the sum of decision probabilities give $r=B=1-1/M$. This tests both label semantics and a possible unattained order supremum. With disjoint measurable supports one rule has zero error, hence every positive tolerance is admissible. A simplex vertex may then fail to dominate all other laws. The forward terms for those labels vanish and the proof never changes measure for them. Neither extreme gives a counterexample.

**Sources and attribution.** [Polyanskiy and Verdú, proof of Theorem 1, (34)–(35)](https://arxiv.org/pdf/1309.0141#page=5) compare each decoding region to a binary test against a common auxiliary measure and average the costs in the deterministic-code setting. [Bruno, Vandenbroucque and Esposito, Theorem 1, (5)](https://arxiv.org/pdf/2601.09550#page=3) give the two binary expressions under mutual absolute continuity for an interior tolerance. Regard the full sample as a single observation for this comparison. The manuscript proves each direction directly for randomization and handles the endpoint and singular cases. The duality also follows from Sion as above. The full claim and accuracy target already appear in the [supplied problem and sketch](../reference/mixture_proof.tex). The posterior square is an alternative proof at order two. Neither cited binary argument alone gives the full frozen theorem. The text makes no priority claim and I recommend none.

## Formal verification

I compared every row in the [source map](../manuscripts/mixture.md#formal-correspondence) with the corresponding declaration and checked the assembly of all four conjuncts. The scope of $\mu$ is confined to the first conjunct. The frozen mixture retains the closed simplex and separate order and direction choices inside each summand. The declarations in the table are dependencies of the single theorem. The transitive axiom list in the original log is `propext`, `Classical.choice`, `Quot.sound`. Lean accepted the solution and Lean4Lean checked 34,981 declarations.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| W1-F | `MinimaxTesting.MixtureTheorem.{u}` | `39492f2`, [Statement.Formal](../../Statement/Formal.lean#L13-L15), `MinimaxTesting.mixtureProof` | `bash scripts/verify.sh f1 Statement.Formal MinimaxTesting.mixtureProof`, Lean 4.37.0-rc1, [pinned dependencies](../../lake-manifest.json) | [Original run at a0bfb55](../logs/f1-a0bfb55.log), exit 0 | referee, manuscript and source review |

The following comparisons were empty. The coordinator owns the independent clean rerun and its log in [W1](W1_coord_01.md). I did not rerun Lean.

```sh
git diff 39492f2 e18b6d5 -- Statement.lean 'Statement/Formal*.lean'
git diff a0bfb55 e18b6d5 -- Statement.lean 'Statement/Formal*.lean' scripts lean-toolchain lakefile.toml lake-manifest.json
git diff 9b2858b 1ea29c1 -- Statement.lean 'Statement/Formal*.lean' scripts lean-toolchain lakefile.toml lake-manifest.json
```

## Outcome

**Accept the corrected manuscript at `1ea29c15f4cebdc1cdb277db6e63b9b36237e6df4f8f81d90be835310b0b2cf7` on mathematical and attribution grounds.** No unresolved referee objections. Final validation additionally requires the coordinator's clean repeat. W1-F is the finite-sample benchmark. It retains product integrals and makes no tensorization, cost, asymptotic, sample-size or impossibility claim.
