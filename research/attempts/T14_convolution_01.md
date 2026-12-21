# Attempt record

[Board](../BOARD.md) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T14_convolution_01 / T14 |
| Agent and date claimed | convolution, 2026-12-21 |
| Starting revision | 807b689f6c8cc4ad679c4363a1c5176f6e0156ea9a7ed0bf413310e540818617 |
| Exact question and method | Prove efficient forward and backward sampling identities for finite exponent bins tilted by a pair minimum using polynomial two-coordinate sum states. |
| Dependencies and their verification status | T12 scalar grid, T13 prefix probabilities, T15 level codes and T16 finite proposal. Source through `2908eb5` compiled. Joint verification pending. |

## Claims

The claim was published at `4059be8`. All labels below remain **sketch** pending independent review, axiom audit and both kernel replays. The [joint type](../../Statement/ConvolutionResult.lean) and [finite proposal definition](../../Statement/PairEstimate.lean) specify the quantifiers exactly.

| ID | Label | Scope |
| --- | --- | --- |
| T14-F | sketch | For $d,n\ge0$, a finite alphabet $\mathrm{Fin}\ C$, $w$ any probability vector and any map to a discard code or $k\in\{0,\ldots,d\}^2$, the non-discarded sum table vanishes off $[0,nd]^2$. There are $(d+1)^2$ increments and $(n+1)(nd+1)^2$ slots in the padded table. Each positive state at a step after zero has a probability law on increments, and each positive increment has a conditional probability law on letters. |
| T14-B | sketch | For every state $s$ and real function $f$ on length-$n$ words, multiplying the backward conditional mean by the table entry gives the product-law mean of $f$ restricted to words ending at $s$ with no discarded letters. This includes zero table entries. |
| T14-T | sketch | For $t,β\ge0$ and nonnegative letter coordinates $u,v$, discarded letters must have $u=0$ or $v=0$, and a retained letter of code $(a,b)$ must have $u=tβ^a, v=tβ^b$. The terminal tilt $t^n\min(β^{s_1},β^{s_2})$ gives exactly the product-law mean of $\min(\prod u,\prod v)$ as total weight. At positive total the resulting expectation of every $f$ is the normalized tilted product-law mean. At zero total each unnormalized contribution vanishes. |
| T14-C | sketch | Every ordered pair of distinct labels has an explicit ordering of the $C=(d+2)^M$ joint letters with one contiguous interval of length $(d+2)^{M-2}$ per retained pair code. For a T13 law, two corrected cumulative endpoints give that bin's mass and one intermediate endpoint suffices for a conditional cumulative query. |
| T14-P | sketch | For every T16 finite proposal with $β\in[0,1]$ whose decoded vectors are products of the corresponding T15 levels, the pooled sampler recovers the exact proposal mass and the evaluation of every real function of the vector. The letter law and ordering may vary with the ordered pair. The normalized law is used only when the proposal mass is positive. |
| T14-W | sketch | The operation and bit estimates below assume consistent, random-access cumulative queries. This cost analysis is outside the joint Lean statement. |

## Derivation and history

2026-12-21. [T2](T2_coord_01.md) used signed log-ratio sums. [T12](T12_coord_09.md) replaces the ratios by a common grid of densities. Both pair coordinates now matter. Use the two exponents separately. A retained pair can have a zero value if $t=0$ or $β=0$. Such a path gets its exact terminal weight, including the convention $0^0=1$ for zero exponents. No division by an input density occurs.

Let $p_k$ be the sum of letter masses with code $k$. Start with $D_0(0,0)=1$ and zero elsewhere. At step $m+1$ put
$$D_{m+1}(s)=\sum_k p_k D_m(s-k),$$
where a negative coordinate means zero. The Lean definition checks that subtracting and re-adding the code returns $s$, so natural subtraction cannot turn an underflow into a spurious contribution. Induction gives the square support bound. Given $D_{m+1}(s)>0$, choose increment $k$ with probability $p_kD_m(s-k)/D_{m+1}(s)$, then a letter $i$ of that code with probability $w_i/p_k$. The first probability can be positive only for a valid predecessor with positive mass and $p_k>0$. The final insertion becomes the first letter of the returned word at each step, matching the head-tail decomposition of `Prefix.pathMean`. The arithmetic order of the exponent sums is immaterial. The proof covers arbitrary test functions, including those depending on position.

For any finite nonnegative vector, total mass times a normalized part is the original part, even at total zero because every part is then zero. This cancellation applied twice gives T14-B by induction, followed by summation over the terminal square to obtain T14-T. In T14-P omit diagonal pairs and weight each off-diagonal orientation by half its terminal mass. Summing recovers `Proposal.evaluate` and `Proposal.mass`, with the factor $1/2$ as in `Prefix.tilt`. No matching of the two orientations' approximate laws is required. To generate a sample draw a pair, a terminal state, then the successive increment and letter choices. The finite sums defining expectations in Lean specify this law. Expanding all test-function branches is unnecessary for sampling.

For T14-C move the two selected digits ahead of the others in base $B=d+2$. For a retained code $(a,b)$, the most significant digit is $a+1$, the next digit is $b+1$, and the remaining $M-2$ digits give a rank from $0$ through $L-1$, where $L=B^{M-2}$. The half-open interval starts at $l=L(B(a+1)+b+1)$ and ends at $r=l+L$. With corrected cumulative function $e$, the mass is $e(r)-e(l)$ and the conditional cumulative probability at $l\le j\le r$ is $(e(j)-e(l))/(e(r)-e(l))$. Endpoints are queried under the same ordering as the letter law, even if another pair uses a different order.

## Tightness and scope

This is an exact sampling identity for a finite approximation. It introduces no further error relative to that finite proposal. Statistical estimation, approximation relative to the original experiment, optimization and numerical error remain separate. The probabilities in T14 are ideal conditional laws. T14 supplies no deterministic estimator of the optimized score.

| Test | Full mixture and original risk | T14 consequence or gap |
| --- | --- | --- |
| Finite sample | F1 gives the square-root lower bound. | No output bound on its own. See T9 and T16 for the needed comparison and error hypotheses. |
| Error exponents | F1 preserves both lower and upper limits including exact zeros on the exponential and linear grids. | Exact sampling adds no bias for the finite input. Both grids still require control of the estimate. |
| Success exponents | I3 allows a gap on the exponential grid. Both limits are zero on the linear grid by the $1/M$ success floor. | Neither lower nor upper limits follow from a single finite draw. Both are addressed by the approval criterion. |
| Rates | F1 preserves both endpoint sets under either growth law, including all boundary rates. | T14 alone gives no pathwise control of estimates or simultaneous rate conclusion. |

## Computational model and costs

Fix $n\ge1,M\ge2$, $D=d+1$, $S=nd+1$, $H=1+\lceil\log_2 C\rceil$. Charge each external query for a cumulative bin predicate on **one observation** at its requested accuracy. Answers are fixed deterministic functions of the query, independent of all random draws. Caching alone could allow adaptive answers to previously unseen queries. Internal computation of individual densities, certified integrals, discretization levels and the positive overlap scale is accounted for separately by T12–13. The finite input need never be listed. For arbitrary unstructured $w,c$ without this access, building marginals by enumeration can require $C$ entries per pair.

* Two corrected endpoint evaluations per retained code and orientation give at most $2M(M-1)D^2$ scalar cumulative calls in preparation. Cache these endpoints. An inverse cumulative search for a letter in a selected positive interval then takes at most $\lceil\log_2 L\rceil$ further queries with a uniform integer threshold and strict upper cumulative test. There are at most $nH$ such calls per sampled word. A zero-width probability interval is never selected.
* Tabulate each preceding row once. All pair tables cost $O(M^2(n+1)S^2D^2)$ arithmetic operations and $O(M^2((n+1)S^2+D^2))$ stored numbers. Precompute $O(S)$ powers for the terminal weights. Direct scans to draw the pair, endpoint and increments plus radix decoding and exponent accumulation use $O(M^2+S^2+n(D^2+H+M))$ arithmetic operations per draw. Store either the word or just $M$ sums with a zero flag per coordinate for product-vector evaluation. No additional optimization variables or constraints arise. As an expanded algebraic formula the tables grow with $n$ even at fixed $M$.
* For T13 inputs $δ=2^{-P}$, $a_j=A_j2^{-P}$, $0\le A_j\le2^P$, the corrected endpoints equal $(A_j+2j)/Q$ with $Q=2^P+2C$. Row $m$ uses denominator $Q^m$, since the increment probabilities sum to at most one. For $β=J/(J+1)$ and $t=M$, the ordered-pair terminal weights including the factor $1/2$ share denominator $2Q^n(J+1)^{nd}$. Subtotals have magnitude at most $M^{n+2}$. It suffices to use $W=O(1+n(P+H+\log M+d\log(J+1)))$ bits per number, maintaining these common denominators and using the integer numerators directly for selection. Schoolbook operations multiply the arithmetic bound by $O(W^2)$, storage by $O(W)$ bits. This excludes the evaluation of test functions.
* For exact random integers in $[0,N)$, use $\lceil\log_2 N\rceil$ independent bits and repeat when the result exceeds or equals $N$. Each trial succeeds with probability at least $1/2$. There are at most $2n+2$ such choices per draw, with fewer than two trials in expectation per choice. Capping at $q$ trials per choice adds a failure probability at most $(2n+2)2^{-q}$ per draw and $O((2n+2)qW)$ work for bits and comparisons. This simulation and cap are sketches outside the replay.
* To make the T16 radius $M^2 n\cdot 6 C δ M^n$ at most a prescribed $\rho>0$, it suffices that $P\ge\log_2(6M^{n+2}n C/\rho)$. The needed $\rho$ may depend on a positive lower bound for the proposal scale. Zero testing, the number of draws and optimization precision do not follow from T14.

With $1/η=O(M^3)$ in T12, use $d_E=O(ne^{3nγ}(nb+n^2))$ on the exponential path and $d_L=O(n^4(nb+n\log n))$ on the linear path for fixed $γ>0$ and scale parameter $b$. The following bounds use $D_*=1+d_*$, $S_*=1+nd_*$ and $H_*=1+\lceil\log_2((d_*+2)^M)\rceil$ with the indicated growth law.

| Quantity | $M=\lceil e^{nγ}\rceil$ | $M=\lceil nγ\rceil$ |
| --- | --- | --- |
| Initial cumulative queries and further calls per word | $O(e^{2nγ}D_E^2)$ and $O(nH_E)$ | $O(n^2D_L^2)$ and $O(nH_L)$ |
| Table work and stored numbers | $O(e^{2nγ}n S_E^2 D_E^2)$ and $O(e^{2nγ}(n S_E^2+D_E^2))$ | $O(n^3 S_L^2 D_L^2)$ and $O(n^2(n S_L^2+D_L^2))$ |
| Arithmetic per word before random-bit costs | $O(e^{2nγ}+S_E^2+n(D_E^2+H_E+e^{nγ}))$ | $O(n^2+S_L^2+n(D_L^2+H_L+n))$ |
| Optimization dimension added | 0 | 0 |

For each column use $W$ above with the corresponding $d,H,M$. No uniform bound on the scale bits in terms of $n,M$ is assumed. This does not exclude other evaluation methods.

## Independent audit

[A12](A12_sampling_01.md) requested an explicit assumption that cumulative replies are fixed before random sampling, included above. Its final verdict is pending. No numerical computation is used as proof.

## Formal verification and handover

All declarations are under `MinimaxTesting.Convolution`. The toolchain and environment are recorded [here](../ENVIRONMENT.md). Local compilation uses the coordinator's shared lock via `bash .lake/obj ModuleName`. The joint replay command is `bash scripts/verify.sh theorem Statement.ConvolutionResult MinimaxTesting.Convolution.convolution`.

| Claim | Exact type and declaration | Revision and local check |
| --- | --- | --- |
| T14-F | [sizes](../../Statement/Convolution.lean#L23), [outside](../../Statement/Convolution.lean#L54), [transition_law](../../Statement/Convolution.lean#L107), [within_law](../../Statement/Convolution.lean#L157) | `3cad975`, compiled |
| T14-B | [backward_mass](../../Statement/ConvolutionBackward.lean#L91) | `35ffa88`, compiled |
| T14-T | [choose_law](../../Statement/ConvolutionTilt.lean#L83), [total_eq](../../Statement/ConvolutionTilt.lean#L123), [sample_eq](../../Statement/ConvolutionTilt.lean#L133) | `a12a031`, compiled |
| T14-C | [interval_queries](../../Statement/ConvolutionPrefix.lean#L51) | `a12a031`, compiled |
| T14-C | [represents, ordered and exists_ordered](../../Statement/ConvolutionPair.lean) | `2908eb5`, compiled |
| T14-P | [restore, pooled, pooled_mass and pooled_law](../../Statement/ConvolutionProposal.lean) | `2908eb5`, compiled |
| Joint | [convolution](../../Statement/ConvolutionResult.lean#L10) | `2908eb5`, compiled |

2026-12-21. All seven modules compiled with status 0 and no diagnostics on the final direct checks. The initial checks needed local repairs to a division-positivity lemma, a dependent conditional rewrite and finite-index equalities. No change to the mathematical claims resulted. Axiom audit, both replays and independent verdict are pending. No claims about executable time complexity enter the joint declaration. The next step is the coordinator's joint verification of `2908eb5` or a subsequent revision containing these sources, alongside [T16](T16_coord_11.md).

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
