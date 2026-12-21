# V2 • Independent review of the moments manuscript

[Shared board](../BOARD.md) · [Manuscript](../manuscripts/moments.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V2_referee_02, V2 |
| Agent and date claimed | second_referee, 2026-12-21 |
| Starting revision | Manuscript at `9c33f75398d056d0f53fb64f0bd28ad811b2b29cfaf0402b369c1858c8ca7038`, working branch at `a9c60fd` |
| Exact question and method | Independently reconstruct and challenge the moment and grid results. Compare the manuscript with the frozen problem, exact declarations, permitted evidence, primary literature, and the scope of the research brief. |
| Dependencies and their verification status | Logs identified for realization at `c815492` and comparison at `9b2858b`. Source checks were pending at claim time and are recorded below. The coordinator owns the independent clean replays. |

## Claims reviewed

The labels refer to [W2](W2_coord_02.md) and its existing verification evidence. V2 is a referee report.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| W2-M | [Theorem 1](../manuscripts/moments.md#theorem-1-finite-and-asymptotic-comparisons) for every legal experiment and every dominating probability, both scores, all tolerances in $[0,1]$, and all eventually legal sequences. | proved | [Exact type](../../Statement/Exponents.lean#L134-L146), review below | [X1](X1_coord_01.md), including F1 and the two moment limits |
| W2-R | [Theorem 2](../manuscripts/moments.md#theorem-2-joint-realization-along-the-two-growth-grids) for every unit-interval table, one family on the naturals, every positive rate and real limit, both grids. | proved | [Exact type](../../Statement/Realization.lean#L175-L180), review below | [E1](E1_coord_01.md), [L1](L1_coord_01.md) |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, claim published at `01d1a31`, manuscript at `9c33f75` | Reconstructed both proofs and checked sources and logs. | Minor revision requested. | Line 29 omitted the domain of the tolerance. On lines 45 and 55 I requested clarity on the law used for the expectation and the precise pair of success probabilities. | Both proof arguments and the displayed comparisons. |
| 2026-12-21, `64169cb` | Compared the diff, reread the whole manuscript and checked affected steps against the declarations. | All three points resolved. | No outstanding mathematical objection. | Accept the revised manuscript within the scope below. |

## Independent audit

### W2-M

Under $\mu^{\otimes n}$ put $u_i=w_i\prod_s v_i(X_s)$. Then $0\le u_i^p\le w_i$, so $Z=\sum_i u_i^p$ belongs to $[0,1]$. In each ordered word of length $j$, the weights occur once per letter. The product of capped density powers factors over the independent sample coordinates, giving precisely the $n$th power of a single integral. This remains true for repeated labels and the empty word. Raising the weights to the sample size would be incorrect. [PowerMoments](../../Statement/PowerMoments.lean#L18-L29) uses the correct powers.

For $y=z^{1/p}$ and $x\in[0,y]$, the increment of the iteration is $(y-x)\sum_{h=0}^{p-1}y^{p-1-h}x^h/p$, between zero and $y-x$. Thus even at $z=0,1$ the iterates converge to the nonnegative fixed point $y$. Their evaluations are bounded by one despite signed coefficients. This justifies the first limit in [letterRoot_eq](../../Statement/PowerMoments.lean#L111-L133). For the second, multiplying by $l^n$ cancels exactly the normalization. The capped product is eventually the uncapped product at each sample under the finite-valued density convention. The sum $q$ of uncapped weighted products integrates to one. The manuscript uses the bound by $q$ from the norm inequality, and [transformedPower_eq](../../Statement/PowerTransform.lean#L40-L119) uses the equally valid $M^{1/p}q$. Lean takes $l=b+1$. Both limits precede the infimum, so no uniform convergence in the weights is required.

Let $m$ be the maximum of the weighted products. The pointwise norm is at least $m$. Under the probability $q\,d\mu^{\otimes n}$ the normalized coordinates sum to one almost surely. Jensen's inequality for $(m/q)^{1-1/p}$ gives the integrated upper bound $(\int m)^{1-1/p}$, with zero contribution from $q=0$. Bounding every coordinate by $m$ gives the other upper bound $M^{1/p}\int m$. These are the manuscript's Hölder argument and the [formal interpolation](../../Statement/PowerScalar.lean#L109-L181) in equivalent forms. Only the maximum objective needs an attained minimizer. The norm infimum is bounded above by its value at that minimizer. The dimension bound follows from $M\le2^{M+2}$. Coincident laws give equality in both norm upper bounds for uniform weights. Disjoint supports give $T=r=0$. Zero coordinates require no division by a weight.

For $C=B,T$ the finite comparison yields $C\le r\le1-(1-C)^2$. Monotonicity gives the four implications, including equality at the cutoffs and both tolerance endpoints. Using $B\le r$ in the lower bound on $T$ and $T\le r$ in the upper bound on $r$ gives the two comparisons with $B$. The linked mixture definition keeps one common mixture and both independently optimized directions for each label. No ordering of $T$ and $B$ is assumed.

[Row](../../Statement/Exponents.lean#L60-L63) can be witnessed directly by the given experiment, dominating law, and definitional equalities. This matters because the first existential clause of `comparison` alone only matches scalar risk and mixture values. Its universal clauses apply to the actual witnessed score. The error inequalities $r/2\le C\le r$ and success inequalities $1-r\le1-T\le2(1-r)$ imply simultaneous zeros in each compared pair. Else the log gap is bounded by $\log(2)/n$. The proof compares extended values by addition, avoiding subtraction of infinities even on alternating zero and positive rows. The endpoint squeezes follow separately from the finite inequalities. The eventual hypothesis permits all invalid initial indices to be dropped.

### W2-R

The one-draw blank mass $u^{1/n}$ is legal at both endpoints. Conditional on an all-blank sample, every randomized rule gives at least one label success at most $1/M$. Hence the largest unconditional error is at least $u(1-1/M)$. Uniform guessing on blanks and decoding any revealed label attains equality. The discrete, countable sample space permits a measurable normalized choice even on inconsistent off-support samples. See [reveal_risk](../../Statement/Realization.lean#L75-L112). The discrepancy from the table is at most $1/M$, which vanishes under both grids. Shared cells always use the same experiment. The witnesses in [realize_paths](../../Statement/Realization.lean#L142-L172) use exact range and choice before fixing a path. The theorem transfers convergence to any real value. It gives no transfer of exponents from a table with entries near one.

### Primary literature

For fixed weights, normalizing the weighted densities by $q$ gives the posterior on the mixture support. [Sason and Verdú, (15), (21)](https://arxiv.org/pdf/1701.01974#page=5) and [(76), (81)](https://arxiv.org/pdf/1701.01974#page=11) identify its expected norm and maximum. Their [(165)](https://arxiv.org/pdf/1701.01974#page=21) gives the fixed-weight interpolation upper bound after exponentiation. Their [Theorem 7, (135)](https://arxiv.org/pdf/1701.01974#page=17) gives the other side under the strict positivity assumption [(129)](https://arxiv.org/pdf/1701.01974#page=16). The manuscript derives its pointwise comparisons directly, including zeros. The optimized bound follows using the attained minimax dual. These references do not state the two-limit one-observation formula or all the sequence tests.

For [Lemes and Firer, (6)–(7)](https://arxiv.org/pdf/1407.4518#page=6), specializing their linear-code average error to a repetition code in their setting leaves only the all-erased pattern. This explains the same finite error factor in that setting. The proof here handles arbitrary label counts and randomized worst-case risk directly. Simultaneous realization follows from choosing the blank probabilities cell by cell. No priority claim is needed for either theorem.

## Tightness and cost

| Test | Full mixture | Moment score | Scope |
| --- | --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B\le r$ | Same with $T$, plus the displayed two-sided comparison with $B$ | Every legal cell |
| Error exponent | Both limits match $r$ | Both limits match $r$ | Exponential and linear, separately |
| Success exponent | No matching claim here for $1-B$ under either law | Both limits match $1-r$ | Exponential and linear, separately |
| Both endpoint sets | Both match those of $r$ | Both match those of $r$ | Every positive rate under each law, including any positive boundary point |

The formula assumes access to joint moments of the capped likelihood vector on one observation. The expansion is unbounded even at fixed $M$. The closed simplex has $M$ coordinates, growing exponentially or linearly on the respective grids. The manuscript makes no claim about efficient truncation, precision or memory. See [T3](T3_construct_02.md#tightness-and-cost) for the distinct cost investigation. Neither theorem uses numerical evidence, so there is no computational experiment to replicate.

## Impossibility and recovery

Neither result establishes a computational lower bound or excludes other summaries. The realization theorem preserves the limits of one table on both paths. It does not assign arbitrary independent values to different paths at common cells.

## Formal verification

I reviewed the existing logs and source. I did not run Lean on the shared host. The recorded toolchain is Lean 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`, with Lean4Lean from the [same distribution](../ENVIRONMENT.md). Both logs report precisely `propext`, `Classical.choice`, `Quot.sound`, default-kernel acceptance and independent replay. The earlier worktrees contained unrelated edits. The coordinator handles clean validation separately.

| Claim | Exact Lean type | Source and command | Evidence inspected | Reviewer |
| --- | --- | --- | --- | --- |
| W2-M | [Transfer.comparison](../../Statement/Exponents.lean#L134-L146) | `9b2858b` · `bash scripts/verify.sh theorem Statement.Exponents MinimaxTesting.Transfer.comparison` | [35,402 declarations, exit 0](../logs/comparison-9b2858b.log) | second_referee |
| W2-R | [Realization.realize_rates](../../Statement/Realization.lean#L175-L180) | `c815492` · `bash scripts/verify.sh theorem Statement.Realization MinimaxTesting.Realization.realize_rates` | [27,196 declarations, exit 0](../logs/rates-c815492.log) | second_referee |

I compared `Statement.lean`, `Statement/FormalRules.lean`, `Statement/Realization.lean` and the verification scripts between `c815492` and `9b2858b`. They were unchanged. The declarations reviewed at `9b2858b` are unchanged in the corrected manuscript revision.

## Outcome

**Accept the mathematics, sources and proof map of [moments.md](../manuscripts/moments.md) at `64169cb`.** No outstanding referee objections. The coordinator should attach the clean replay evidence at `9b2858b` before final validation. Bounded analytical size and practical evaluation remain open in this paper. See the [research avenues](../BOARD.md#research-avenues) for continuing work.
