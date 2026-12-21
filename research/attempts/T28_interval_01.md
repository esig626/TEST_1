# Attempt record

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [Joint type](../../Statement/IntervalPair.lean#L48)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T28_interval_01 / T28 |
| Agent and date claimed | interval, 2026-12-21 |
| Starting revision | 07789c29d086d0836aa07a657621268edc1caee1d8ad9a9327c2df3282c9e808 |
| Exact question and method | Exhibit and verify a full-code prefix lookup using only two cached endpoints plus logarithmically many CDF calls for each retained letter row, with exactly the desired law. |
| Dependencies and their verification status | T14, T18, T20–21, T25–26 compile, joint replay pending. |

## Claims and derivation

All claims are **sketch** pending independent review, axiom audit and both kernel replays. T28 concerns exact execution of one part of the finite approximation. It uses the same one-letter law, correction and rejection cap as [T14](T14_convolution_01.md), [T20](T20_counts_01.md) and [T21](T21_coord_14.md). It makes no new regularity assumptions on the frozen experiment.

### T28-Q · sketch · integer CDF calls

A query program either returns a value or requests one integer answer at one natural index, then chooses the continuation from that answer. Evaluation on a fixed function $A$ records the ordered list of all requested indices, including repeats. Sequential composition concatenates these lists. The oracle is fixed before the tapes are drawn.

Let $0\le l\le r\le C$, $N_j=A(j)+2j$ and $T=N_r-N_l$ with truncated natural subtraction. Preparation requests exactly $[l,r]$ in that order and stores $N_l,N_r$. Suppose $q(j)=N_{\min(r,\max(l,j))}-N_l$ is an integer prefix for some weights on $\mathrm{Fin}\ C$, allowing zero weights. For arbitrary natural trial width $b$ and retry cap $R$, the algorithm draws a threshold using [T18](T18_random_01.md) and total $T$. If no trial succeeds it returns failure without an interior query. Otherwise bisect $[l,r)$ using $t<N_m-N_l$ at the midpoint $m$. The absolute code and number of trials agree with `Random.sample C q b R` for every tape. Every additional request is strictly inside $(l,r)$ and there are at most $\lceil\log_2(r-l)\rceil$ for positive length. The Lean bound uses `Nat.clog` including length zero. A singleton requires none.

The bisection stops with $q(i)\le t<q(i+1)$. At all points between the cached endpoints the clipped and interior expressions coincide. Uniqueness by T18's prefix lemma gives the equality with the full search, even across plateaus. This proof uses a dense vector only to state the target. The search itself takes two stored numbers, two indices, the tape and the oracle replies.

### T28-R · sketch · one positive letter row

Let $w$ be a probability vector on $C$ ordered letters. Suppose $s\ge0$ is integral, $z_j=A(j)/2^s$ with $0\le A(j)\le2^s$ for $0\le j\le C$, the two endpoint probabilities are exact, and $|z_j-\sum_{i<j} w_i|\le2^{-s}$. Set $D=2^s+2C$, $v_i=(N_{i+1}-N_i)/D$ and fix a code map $c$ for which exactly $[l,r)$ has code $k$. Write $g_k=\sum_{c(i)=k}v_i$.

By T20, $q$ has integer increments $u_i=Dv_i$ inside the block and zero elsewhere, with $q(C)=T=Dg_k\le D$. This includes $g_k=0$. For $g_k>0$ and $D\le2^B$ take $b=\lceil\log_2 T\rceil$ and use the first $b$ bits of each $B$-bit trial. T28-Q gives pointwise agreement with a natural-order [T25](T25_tapes_01.md) row on $\mathrm{Fin}\ C$. All $R\ge0$ are allowed. Give rejection reward zero. For every $f:\mathrm{Fin}\ C\to\mathbb R$ the exact mean is
$$
\operatorname{retain}(R,D,g_k)\sum_i \operatorname{within}(v,c,k,i) f(i),
\qquad
\operatorname{retain}(R,D,g_k)=1-\left(\frac{2^b-T}{2^b}\right)^R.
$$
The equality follows from the padded tape mean and T21's retained-weight identity. Testing a constant recovers the success probability. The formula keeps the survival factor at every selected row.

### T28-B · sketch · complete backward walk

Fix $n>0$, natural $d,s,J$, two labels and a [T14 ordered code](../../Statement/ConvolutionPair.lean#L50) for them, with $C=(d+2)^M$. T14 supplies such a code for any distinct labels. Take any input law satisfying T28-R under this order. The $K=(d+1)^2$ retained increments occupy blocks of equal length $L=(d+2)^{M-2}$. Write $l_k$ for the left boundary, $h=\lceil\log_2 L\rceil$ and $B=\operatorname{bitBound}(s,J,M,n,d)$ of T20. For $p_k=g_k$ let $P_m$ be the T14 table. Supply any integer table $U_m(t)=D^m P_m(t)$ for $0\le m<n$ and all states, zero outside the padded square. Existence follows from T20. [T29](T29_table_01.md) provides a separate table construction and [access lemmas](../../Statement/TableAccess.lean).

From a positive state $P_{m+1}(t)>0$, choose $k$ on the short row with weights
$$
(N_{l_k+L}-N_{l_k})U_m(t-k),
$$
using zero if subtraction would underflow. This row sums to $D^{m+1}P_{m+1}(t)\le2^B$. Each successful choice has positive $g_k$ and positive predecessor. Apply T28-R for its letter, then recurse from that predecessor. Failure ends the run immediately. The short-row sampler uses mixed-radix indexing and the sum of preceding weights for each prefix. It makes no external CDF calls.

The input tape is $\mathrm{Fin}\ n\to (\mathrm{Tape}(B,R)\times\mathrm{Tape}(B,R))$, uniformly distributed. Starting at any $t$ with $P_n(t)>0$, for every such tape there are at most $nh$ interior queries after $2K$ initial requests. We also have $h\le (M-2)(1+\lfloor\log_2(d+2)\rfloor)$. Each step uses separate increment and letter blocks. For any real test on the resulting word the unconditional mean with zero reward for rejection equals [`Cap.back R D v c n t f`](../../Statement/CapSteps.lean#L44) exactly. Split the tape into its first two blocks and the independent suffix. For each successful increment and letter, use the induction hypothesis at the positive predecessor. Taking both block means gives the two distinct retention factors in that recursion. No conditioning on the success of the complete path is used.

## Tightness and limits

The new result compares two executions of the **same finite law**, including the failure atom. No changes to mixtures, orders, directions or priors enter. No model restrictions across cells are used. [F1](F1_formal_01.md), [X1](X1_coord_01.md) and [I3](I3_formal_02.md) give the comparisons in the middle column.

| Test | Mixture versus frozen risk | T28 consequence or remaining work |
| --- | --- | --- |
| Finite sample | The full square-root comparison holds. | T28-B gives no bound on the risk by itself. The backward stage adds no further error to the capped estimator. |
| Error exponent | Both lower and upper limits agree on each grid, including exact zeros. | No new limit claim for either grid without an estimator guarantee. |
| Success exponent | The exponential grid permits the I3 gap. On the linear grid both limits vanish by the success floor. | Recovering either limiting exponent for computed outputs on either grid requires the success comparison and pathwise probability control. |
| Rates for error tending to zero or one | Both endpoint sets, including boundaries, agree on each grid. | No claim on either endpoint set or its boundary for outputs follows from a single backward walk on either grid. |

No sample-size decision or impossibility claim is made. The exact Fourier criterion, precision obstructions, deterministic evaluation question and simultaneous confidence arguments are separate.

## T28-W · sketch · evaluation cost

Charge one oracle request at the given precision for a one-observation ordered CDF value. A known global endpoint can be answered locally, so counting such requests is conservative. Supplying $A$ and any positive overlap scale is external. [T20-R](T20_counts_01.md) discusses obtaining $A$ by rounding a sufficiently accurate rational answer. Neither all $C$ answers nor a $C$-term prefix sum is needed. Caching a pair's endpoints once suffices for repeated walks. The T28-B count is the sum of the initialization traces over bins and a bound on each walk trace. It does not charge separately for retrieving stored endpoints. Neither preparing the table nor obtaining individual integrals is hidden inside the walk. The table work is accounted for separately by T29.

Let $S=nd+1$, $u=B+1$, $q=1+\lceil\log_2 K\rceil$ and $U=u+\lceil\log_2(2+n+R+S+K+C)\rceil$. With binary schoolbook arithmetic, the short sampler recomputes a prefix of at most $K$ terms at each of at most $q$ probes including the right endpoint. A term consists of indexed reads, a guarded subtraction and a product. Each trial requires at most $B$ fair bits. For the two rows per step an upper estimate in bit operations per word is
$$
W_m=O\big(n(Kq+R+1+h)U^2\big),
$$
where $m$ denotes the label count used to evaluate parameters. This estimates a sequential loop that appends one code per successful step, with array indexing and ordinary binary parsing of the trial bits. It does not bound the runtime of Lean reduction or of a literal implementation that repeatedly rebuilds query continuations. It excludes oracle generation, table construction, terminal and pair selection, and optimizer updates. It is outside the Lean proof. The stored table and endpoints for one pair use $O(((n+1)S^2+K)U)$ bits. A literal tape uses $2nBR$ bits and a stored transcript takes $O(nhU)$ additional bits. Reusing working storage for the two samplers costs $O((n+q+h+1)U)$ bits beyond the arrays, tape and transcript. A literal average would enumerate $2^{2nBR}$ tapes. No such enumeration is charged for running one path.

For T19's choices at $m$ labels put $Q=440m^3$, $J=nQ$, $a=\ell(Q)+(n+2)\ell(m)+bn$, $d=Ja$, $s=\ell(6n)+m\ell(d+2)+a$, with $\ell(x)=1+\lfloor\log_2 x\rfloor$ and overlap scale $2^{-b}$. Subscripts below mean substitution at the indicated label count. For fixed $\gamma>0$ let $E=\lceil e^{n\gamma}\rceil$ and $F=\lceil n\gamma\rceil$, on cells with at least two labels.

| Quantity | $m=M$ | $m=E$ | $m=F$ |
| --- | --- | --- | --- |
| Endpoint requests preparing all off-diagonal orders | $2M(M-1)K_M$ | $2E(E-1)K_E$ | $2F(F-1)K_F$ |
| Further CDF calls per word | $\le nh_M$ | $\le nh_E$ | $\le nh_F$ |
| Dyadic accuracy | $2^{-s_M}$ | $2^{-s_E}$ | $2^{-s_F}$ |
| Added parameters, constraints and optimization dimensions | 0 | 0 | 0 |
| Arithmetic per word after setup | $W_M$ | $W_E$ | $W_F$ |
| Tape and transcript bits | $O(n(B_MR+h_MU_M))$ | $O(n(B_ER+h_EU_E))$ | $O(n(B_FR+h_FU_F))$ |

These evaluation bounds are polynomial in $n,M,b,R$. At fixed $\gamma$ the linear regime is polynomial in $n,b,R$, and even the endpoint preparation on the exponential grid has exponential growth in $n$ for fixed $b$. No bound on $b$ uniform over experiments is assumed. The expanded tables and tape law grow with $n$ at fixed $M$. The exact analytical representation remains a separate question from the size of this evaluation procedure.

## Attempt history and formal verification

2026-12-21. T20 already supplied the dense clipped prefix. A dense `Random.accumulated` on this index set can require $C$ terms. Applying the full-index binary search with a clipped oracle would bound comparisons by $\lceil\log_2 C\rceil$. Starting directly inside the retained block gives the smaller bound in T28-Q. The first check of `IntervalRow` needed a pair type annotation on a projection. The first check of `IntervalPick` had a redundant tactic after a completed rewrite. Both were corrected before publication. The final seven development checks exited zero with empty diagnostics.

All theorem names below use `MinimaxTesting.Interval`. Links give the exact Lean types. Reproduce in the [pinned environment](../ENVIRONMENT.md) with Lean 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Development used `bash .lake/obj ModuleName` under the shared lock, in dependency order. The local diagnostics are in `.lake/ModuleName.err`.

| Claim | Module and exact statement | Source | Development |
| --- | --- | --- | --- |
| T28-Q | [Interval · prepare_spec](../../Statement/Interval.lean#L35) | `3ee70cd` | exit 0 |
| T28-Q | [Interval · draw_spec](../../Statement/Interval.lean#L115) | `3ee70cd` | exit 0 |
| T28-R | [IntervalRow · implements](../../Statement/IntervalRow.lean#L62) and [Implements](../../Statement/IntervalRow.lean#L31) | `3ee70cd` | exit 0 |
| T28-Q | [IntervalQuery · Query.run_bind](../../Statement/IntervalQuery.lean#L18) | `5abece2` | exit 0 |
| T28-Q | [IntervalQuery · Query.run_map](../../Statement/IntervalQuery.lean#L27) | `5abece2` | exit 0 |
| T28-B | [IntervalPick · pick_spec](../../Statement/IntervalPick.lean#L22) | `5abece2` | exit 0 |
| T28-B | [IntervalPick · select_spec](../../Statement/IntervalPick.lean#L58) | `5abece2` | exit 0 |
| T28-B | [IntervalStep · increment_spec](../../Statement/IntervalStep.lean#L56) | `5abece2` | exit 0 |
| T28-B | [IntervalStep · step_trace](../../Statement/IntervalStep.lean#L85) | `5abece2` | exit 0 |
| T28-B | [IntervalStep · step_mean](../../Statement/IntervalStep.lean#L102) | `5abece2` | exit 0 |
| T28-B | [IntervalBack · walk_trace](../../Statement/IntervalBack.lean#L28) | `ce64478` | exit 0 |
| T28-B | [IntervalBack · walk_mean](../../Statement/IntervalBack.lean#L45) | `ce64478` | exit 0 |
| Joint ordered-pair scope | [IntervalPair · pair_law](../../Statement/IntervalPair.lean#L69) and [PairLaw](../../Statement/IntervalPair.lean#L48) | `725964b` | exit 0 |

At `725964b`, the primary replay target is

```bash
bash scripts/verify.sh theorem Statement.IntervalPair MinimaxTesting.Interval.pair_law
```

For the general versions of helper theorems cited separately, use the corresponding module and declaration in the same command. Record the transitive axioms, both kernel verdicts, log and exit status after the checks. The arithmetic estimates in T28-W are outside the replay.

## Independent audit and handover

Independent review and replays are pending. No numerical results are used. Audit plateaus, blocks of length one, zero-mass blocks, trial widths zero, retry cap zero, positivity of every recursive predecessor and the separation of initialization and path costs. Check that probes count adaptive requests with repetitions and that the absolute order matches the dyadic input.

Resume from `725964b`. Combine [T29](T29_table_01.md)'s `Table.Forward.correct` and `Table.cached_eq` with `pair_law`, then use `select_spec` for [T32](T32_table_02.md)'s terminal and ordered-pair integer rows. Compose these product tapes with the optimizer tapes, permitting different fixed CDF orders for different pairs. The end-to-end execution and cost, estimation guarantees, independent review and both kernel replays remain open for that combined procedure.

## Classification replay on 2026-12-21

**Proved within the scope of `Interval.PairClaims` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
