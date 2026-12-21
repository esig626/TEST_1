# Attempt record

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [Joint theorem](../../Statement/RandomResult.lean)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T18_random_01 / T18 |
| Agent and date claimed | random, 2026-12-21 |
| Starting revision | 4a84721263a64c3c3e40622bd91d85394f8382f512e0c706e228e6612280545a |
| Exact question and method | Prove a bounded-cost uniform integer sampler with a failure flag and an inverse cumulative lookup with a logarithmic comparison budget for arbitrary finite rational masses. |
| Dependencies and their verification status | Independent arithmetic subroutine for T13, T14, T16. Work with finite integer weights, including zeros. |

## Claims and history

The coordinator published T18 at `0580164`. The declarations through `e5f3b06` compile on the pinned toolchain. Each claim below is a **sketch** pending independent review, axiom audit and both replays. The [joint type](../../Statement/RandomResult.lean#L10) gives the exact quantifiers. T18 uses only the frozen statement and its own modules. The integration estimates below also use [T12](T12_coord_09.md), [T13](T13_coord_10.md) and [T14](T14_convolution_01.md).

### T18-L · sketch · cumulative lookup

Fix $C$ ordered letters $0,\ldots,C-1$ with integer weights $w_i\ge0$. Assume exact random access to a fixed prefix function $p$ satisfying $p(0)=0$ and $p(i+1)=p(i)+w_i$ for $i<C$. No strict increase is required. Put $T=p(C)=\sum_iw_i$. For every integer $0\le t<T$, the lookup returns the unique $i$ with $p(i)\le t<p(i+1)$. Hence $w_i>0$. The recorded queries are strictly interior and number at most $k=\lceil\log_2 C\rceil$. Existence of such a threshold implies $C>0$.

Start with $[l,r)=[0,C)$. If the interval is a singleton, return $l$. Otherwise query $p(m)$ for $m=\lfloor(l+r)/2\rfloor$ and keep $[l,m)$ if $t<p(m)$, else $[m,r)$. Both the bracket $p(l)\le t<p(r)$ and the bound $r-l\le2^j$ for $j$ remaining rounds are invariant. Prefix monotonicity gives uniqueness. For any $f:\mathbb N\to\mathbb N$, telescope the partial sums of $f(\operatorname{lookup}(t))$ over the thresholds below $p(i)$. Each difference is exactly $w_i f(i)$, also when $w_i=0$.

### T18-B · sketch · fair bits and capped rejection

Take $T>0$, $T\le 2^b\le 2T$ and a cap of $R\ge0$ trials **in total**. Taking $b=\lceil\log_2 T\rceil$ gives the strict upper bound $2^b<2T$. There are $2^{Rb}$ equiprobable tapes in $\mathrm{Fin}\ R\to\mathrm{Fin}\ b\to\mathrm{Fin}\ 2$. Decode each block by the radix equivalence `finFunctionFinEquiv`. Accept the first integer below $T$. If all fail, return a flag.

Write $A=2^b-T$. The number of tapes giving failure is $A^R$. Each $t<T$ has the same count $m_R$, where $m_0=0$ and $m_{R+1}=2^{Rb}+A m_R$. The first term allows every suffix after immediate acceptance. The second sums over the rejected first blocks. Thus $2^{Rb}=A^R+T m_R$, $m_R>0$ for $R>0$, and $2^R A^R\le 2^{Rb}$. Conditional on acceptance the integer is exactly uniform. At $R=0$ failure is certain and no conditional distribution is asserted. At $T=1$ one can take $b=0$, giving a deterministic first trial with zero bits.

### T18-S · sketch · combined draw

For one capped draw the successful output $i$ occurs on exactly $w_i m_R$ tapes. The failure probability is $(A/2^b)^R\le2^{-R}$. For $R>0$ the conditional probability is $w_i/T$. The actual trace has at most $R$ block tests, $Rb$ bits used, $k$ interior prefix probes and $R+k$ comparisons of mass values. Read $p(C)$ once if the total is not already cached. Failure uses exactly $R$ trials and no interior queries. The combined count identity holds for arbitrary nonnegative integer test functions on outputs including the flag.

### T18-A · sketch · adaptive choices

2026-12-21. Applying the one-step conditional law to a full path can fail. If two equiprobable branches lead respectively to totals $1$ and $3$ with minimal block widths, the second step always succeeds on the first branch and succeeds with probability $1-4^{-R}$ on the second. Conditioning on two successes changes the first branch probability to $1/(2-4^{-R})$ for $R>0$. The single-step identity survives.

Use unnormalized successful probabilities instead. At each node fix any ideal probability vector $u$ and subweights $0\le v_i\le u_i$ with $1-\sum_i v_i\le\delta$, $\delta\ge0$. For T18-S take $u_i=w_i/T$ and $v_i=w_i m_R/2^{Rb}$, so $\delta=2^{-R}$ suffices. Each new draw uses fresh fair bits conditional on the prior history. Alphabet sizes, totals and widths may vary by node. The tree can stop early.

For a test in $[0,1]$ at every leaf, let $I$ be its ideal mean and $V$ its unnormalized mean when any failure scores zero. For depth at most $H$,
$$0\le V\le I\le1,\qquad I-V\le H\delta.$$
Indeed, with child values $I_i,V_i$ the difference is $\sum_i (u_i-v_i)V_i+\sum_i u_i(I_i-V_i)$. The first sum is at most $\delta$ and the second at most $(H-1)\delta$ by induction. Applying this to a good-event indicator bounds the probability of a bad result or any flag by the ideal bad probability plus $H2^{-R}$. There is no dependence on the number of branches. The tree theorem does not assert a particular T14 or optimizer implementation has this tree representation.

### T18-Q · sketch · rational reduction

For nonnegative rational masses $a_i$ of positive sum and any positive common denominator $D$, put $w_i=\operatorname{num}(a_i)\cdot(D/\operatorname{den}(a_i))$. Then $w_i=D a_i$ exactly. The accumulated sums form a valid prefix function with positive total, and $w_i/T=a_i/\sum_j a_j$. The product of denominators is always a valid $D$. This existential choice can cost an enumeration.

## Tightness and scope

The sampling claim concerns a finite input under a fixed ordering with fixed answers at all admissible prefix indices. It makes no structural assumptions on the experiment family. It applies separately at each $n,M$, including both grids for any fixed $\gamma>0$, with $M\ge2$. It introduces no estimator or new tensorised lower bound. In the table, [F1](F1_formal_01.md), [X1](X1_coord_01.md) and [I3](I3_formal_02.md) concern the original mixture.

| Test | Full mixture | T18 contribution and remaining work |
| --- | --- | --- |
| Finite sample | F1 gives $1-\sqrt{1-e_n^\star}\le B\le e_n^\star$. | The ideal finite sampler's good-event guarantee loses at most $H2^{-R}$ in probability. A finite bound and its sample-size implications need a good-output theorem such as the target of [T16](T16_coord_11.md). |
| Error exponent | On the exponential and linear grids F1 preserves both lower and upper limits including exact zeros. | On either grid the sampling flag is a separate failure probability. T18 alone gives neither exponent for estimates. |
| Success exponent | On the exponential grid I3 gives a gap. On the linear grid both lower and upper limits vanish by the $1/M$ success floor. | On both grids the proof transfers a good-event probability only. Both lower and upper limits for estimates need control on good paths. |
| Endpoint rate sets | F1 preserves both sets including boundaries, separately for exponential and linear growth. | T18 alone establishes neither endpoint set on either grid. Simultaneous path guarantees require managing the total probability of bad outcomes, even at boundary rates. |

No impossibility claim follows. The adaptive example only rules out inferring exact joint conditional sampling from the individual conditional laws.

## T18-W · sketch · precision, access and work

The Lean results count fair bits, block tests and interior prefix comparisons. The bit-complexity estimates here are separate. For one draw with the minimal width let $W=1+b$, $K=1+k$. Fixed integer prefix answers have at most $W$ bits by monotonicity. Generate blocks directly in binary. The integers $b,k$ are the binary lengths of $T-1,C-1$, taking length zero at zero. With scans for comparison, addition and shifts, the draw takes $O(RW+K(W+K))$ bit operations excluding the prefix oracle, plus loop counters, which can be maintained in amortized constant time per increment. Width checks cost at most $k$ extra index comparisons in the bisection. Counter termination and tests on flags are separate from the data comparison count. A streaming implementation needs $O(W+K+\log(R+1))$ working bits plus the external input and the oracle. Retaining the full returned query log costs $O(K^2)$ additional bits and a literal tape adds $Rb$ bits. No runtime bound for Lean evaluation is claimed.

For explicit rationals with numerators and denominators of at most $B\ge1$ bits, the product denominator and integer prefixes need $O(CB+\log(C+1))$ bits each. Exact preparation with schoolbook arithmetic uses $O(C(CB+\log(C+1))^2)$ bit operations and stores $O(C(CB+\log(C+1)))$ bits for random access. For large alphabets the faster bound assumes an independently available prefix oracle. The accumulated sum in T18-Q certifies existence. The sampler accepts any function satisfying the same specification. The proof counts $2^{Rb}$ tapes and formally sums over $C$ outputs, while executing one draw only visits one path. No optimization dimensions, free parameters or constraints are added to the statistical problem.

### Application budget for T14

Use $D=d+1$, $S=nd+1$ and $L=(d+2)^{M-2}$. A word uses at most $H=2n+2$ choices, with alphabet sizes bounded by $M^2,S^2,D^2,L$ for the pair, terminal state, increment and within-bin letter. For $N\ge1$ words and a total flag budget $0<\xi<1$, take
$$R=\left\lceil\log_2\frac{N(2n+2)}{\xi}\right\rceil.$$
The adaptive bound then adds at most $\xi$ to the ideal bad-event probability. Cache the left and right endpoints for each positive bin. The integer prefix for a letter is the intermediate corrected numerator minus the left numerator. Thus one word needs at most $n\lceil\log_2 L\rceil$ additional single-observation cumulative integrals. This assumes consistent T13 replies independent of the coins. The cost of supplying certified integral answers is external. For the other draws build ordinary prefix tables on demand, allowing $O(M^2+S^2+nD^2)$ arithmetic operations per word in addition to the sampler and the T14 preparation.

Take T13 replies of precision $P$ bits and $\beta=J/(J+1)$ in T12. If $C_0=(d+2)^M$, the corrected prefixes have denominator $Q=2^P+2C_0$. The row at step $m$ uses denominator $Q^m$ and the pooled terminal masses share $2Q^n(J+1)^{nd}$. The table denominators and size bounds of T14 allow
$$K=O(1+M\log(d+2)+\log(n+1)),\qquad
 W=O(1+n(P+K+\log M+d\log(J+1))).$$
These upper bounds cover the largest choice in each word. The word needs at most $(2n+2)R W$ random bits and $O(n(RW+K(W+K)))$ bit operations for the sampling subroutines alone. Prefix additions in the explicit tables take $O((M^2+S^2+nD^2)W)$ further bit operations. One temporary array of $O((M^2+S^2+D^2)W)$ bits suffices. See [T14](T14_convolution_01.md) for convolution work, storage, radix decoding and exponent accumulation.

For a positive overlap at least $2^{-s}$ with $s$ a nonnegative integer, take $1/\eta=440M^3$, $J=\lceil n/\eta\rceil$, and the T12–13 choices $d=J\lceil ns+\log_2(M^{n+2}/\eta)\rceil$ and $P=ns+\lceil\log_2(6nC_0M^{n+2}/\eta)\rceil$. The following orders are for fixed $\gamma>0$, with $E=e^{n\gamma}$, $D_*=1+d_*$ and with $W_*$ as above using the indicated parameters. They allow arbitrary $s$.

| Quantity | $M=\lceil e^{n\gamma}\rceil$ | $M=\lceil n\gamma\rceil$ |
| --- | --- | --- |
| $J$ and level count $d$ | $O(nE^3)$ and $d_E=O(nE^3(ns+n^2))$ | $O(n^4)$ and $d_L=O(n^4(ns+n\log n))$ |
| Index width and query precision | $K_E=O(1+E\log(d_E+2))$, $P_E=O(ns+n^2+K_E)$ | $K_L=O(1+n\log(d_L+2))$, $P_L=O(ns+n\log n+K_L)$ |
| Preparation calls and further calls per word | $O(E^2D_E^2)$ and $O(nK_E)$ | $O(n^2D_L^2)$ and $O(nK_L)$ |
| Sampling work per word, excluding tables | $O(n(RW_E+K_E(W_E+K_E)))$ | $O(n(RW_L+K_L(W_L+K_L)))$ |
| Streaming sampler memory | $O(W_E+K_E+\log(R+1))$ | $O(W_L+K_L+\log(R+1))$ |
| Added optimization dimension | 0 | 0 |

The preparation and expanded tables grow with $n$ even for fixed $M$. Exponential growth can make a polynomial in $M$ exponential in $n$. There is no uniform upper bound on $s$ from this argument. The binary sampling budget gives no bound on optimization time, the required $N$, or the cost of zero detection.

## Independent audit, verification and handover

No independent review or replay verdict yet. No empirical evidence is used for a mathematical claim. The adaptive example above is an exact two-step calculation. Check that subweights stay unnormalized in downstream uses, especially when the total varies by branch.

All declarations are under `MinimaxTesting.Random`. Use the [pinned environment](../ENVIRONMENT.md) and `bash .lake/obj ModuleName` on the shared Pi for serialized development checks. The exact theorem types are linked below.

| Claim | Module and declarations | Source revision | Development check |
| --- | --- | --- | --- |
| T18-L | [RandomLookup](../../Statement/RandomLookup.lean#L38) · `IsPrefix.total`, `lookup_spec`, `lookup_sum` | `dba6e12` | exit 0 |
| T18-B | [RandomBlocks](../../Statement/RandomBlocks.lean#L10) · `tape_size`, `width`, `draw_spec`, `copies_pos`, `draw_sum`, `draw_partition`, `rejection_bound` | `48e7489` | exit 0 |
| T18-S | [RandomSampler](../../Statement/RandomSampler.lean#L27) · `sample_spec`, `sample_sum`, `hits_none`, `hits_some`, `accepted_eq`, `conditional`, `failure` | `f9f22e2` | exit 0 |
| T18-A | [RandomTree](../../Statement/RandomTree.lean#L29) · `subLaw_spec`, `tree_bound` | `8a48bab` | exit 0 |
| T18-Q | [RandomRational](../../Statement/RandomRational.lean#L23) · `common_scale`, `rational` | `1b69401` | exit 0 |
| Joint | [RandomResult](../../Statement/RandomResult.lean#L10) · `Guarantees`, `guarantees` | `e5f3b06` | exit 0 |

2026-12-21. Initial development checks required repairs to dependent index arguments, simplification of branch equations and arithmetic rewrites. The final checks for all six modules produced no diagnostics. Source `e5f3b06` is ready for independent review and joint verification with the following command.

```bash
bash scripts/verify.sh theorem Statement.RandomResult MinimaxTesting.Random.guarantees
```

The coordinator may also include the full proposition in a larger replay. Record the audit, transitive axioms, both kernel messages, log and exit code when available. T18-W remains outside the replay. The next integration step is to instantiate these subprobabilities along the T14 choices, account for the fresh adaptive draws in the optimizer and combine its good-event budget with the tree bound.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
