# Attempt record

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [Joint type](../../Statement/CountsResult.lean#L13) · [Rounding type](../../Statement/CountsRounding.lean#L84)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T20_counts_01 / T20 |
| Agent and date claimed | counts, 2026-12-21 |
| Starting revision | 7ad36acdf58b60906c8f509fcffddcb3cf7577806aa89c97a7d463d7f88079ae |
| Exact question and method | Show that the corrected dyadic replies and rational grid give a common integer denominator and finite numerator bounds for every choice in the two-coordinate sampler. |
| Dependencies and their verification status | [T13](T13_coord_10.md), [T14](T14_convolution_01.md), [T16](T16_coord_11.md), [T18](T18_random_01.md) and [T19](T19_coord_13.md) compiled locally. Their verification and T20 review are separate. |

## Claims

The coordinator published T20 at `3f8a40b`. Each claim below has label **sketch** pending independent audit, transitive axiom check and both kernel replays.

**T20-R, sketch.** Fix any finite probability law $w$ on $C$ ordered letters. Put $F_j=\sum_{i<j}w_i$, $s\ge0$ an integer, $\delta=2^{-s}$ and $t=2^s$. Set the endpoints to $0,1$. The exact values $F_j$ can be truncated to $\lfloor tF_j\rfloor/t$. Alternatively, for any interior answers $x_j$ with $|x_j-F_j|\le\delta/2$, put
$$A_j=\lfloor t\min(1,\max(0,x_j))+1/2\rfloor,\qquad a_j=A_j/t.$$
Either construction gives integers $0\le A_j\le t$ with $|a_j-F_j|\le\delta$. Clipping cannot increase the distance to the true value and nearest rounding adds at most $\delta/2$. The two unqueried endpoints are exact even if the supplied function has arbitrary endpoint values. The formal proof allows any shift $0\le e\le1/2$ in place of $1/2$ and absolute input error at most $e\delta$. It covers $s=0$ and decreasing replies.

**T20-P, sketch.** Under the resulting dyadic and T13 closeness conditions define $D=2^s+2C$ and $N_j=A_j+2j$. The corrected cumulative mass is $N_j/D$ and its successive increments are nonnegative. In particular $N_0=0$, $N_C=D$ and $N_j\le D$. The corrected probabilities can have non-dyadic denominators. For any bin $k$ occupying exactly the slots $[l,r)$, the integer prefix
$$q(j)=N_{\min(r,\max(l,j))}-N_l$$
satisfies T18's integer prefix specification for the letter masses of this bin, set to zero outside it. Its total is $D$ times the bin mass, including at total zero. Restricting to the $L=r-l$ slots with index shift $l$ preserves that total and gives the prefix $N_{l+j}-N_l$. Each interior query needs only the answer at $l+j$ once the left endpoint has been cached.

**T20-T, sketch.** The following bounds start from any law whose masses become natural numbers on multiplication by the common positive integer $D$. For a code mapping each letter to a pair in $\{0,\dots,d\}^2$ or a discard, let $g_k$ be the mass of bin $k$ and $H_m(z)$ be the T14 forward table. For $J>0$ put $\beta=J/(J+1)$ and
$$W=D^n(J+1)^{nd}.$$
Each row in the table below lists unnormalized masses. Every entry and the sum of the entries, multiplied by the given factor, are natural numbers. Normalizing the integer entries gives the same probabilities as normalizing the real row whenever its total is positive. At zero total the entries all vanish and no draw is required.

| Choice | Real masses | Factor | Maximum integer total |
| --- | --- | --- | --- |
| Letter in bin $k$ | corrected letter mass on $k$, zero elsewhere | $D$ | $D$ |
| Increment at state $z$ after $m+1$ letters | $g_k H_m(z-k)$, zero on coordinate underflow | $D^{m+1}$ | $D^{m+1}$ |
| Terminal state $z$ | $H_n(z)M^n\min(\beta^{z_1},\beta^{z_2})$ | $W$ | $WM^n$ |
| Ordered pair | half the corresponding terminal total off the diagonal, zero on it | $2W$ | $2WM^{n+2}$ |

Multiplying the scaled masses and adding them proves the forward recursion by induction, including $m=0$. Applying T14's terminal identity to coordinates both equal to the indicator of retention and parameters $t=\beta=1$ bounds the sum of each forward table by one. On the terminal square, $(J+1)^{nd}\beta^a=J^a(J+1)^{nd-a}$ for each exponent $a$ used by the minimum. Outside the square the forward mass vanishes. Summing the ordered pair masses gives the proposal mass by T14 for a decoder that multiplies the per-letter coordinates. The two orientations can have different corrected laws. No common scale assumption on diagonal letters is necessary.

**T20-B, sketch.** In the rounded proposal of any frozen experiment use $C=(d+2)^M$, $n\ge1$, $M\ge2$, $s,d\ge0$, $J>0$. For each pair use a fixed ordering and T13 closeness. Require dyadic replies at the off-diagonal pairs. With $h(q)=\lfloor\log_2 q\rfloor+1$ for $q>0$, put
$$B=1+n(s+2+M h(d+2))+nd\,h(J+1)+(n+2)h(M).$$
Then $D\le2^{s+2+M h(d+2)}$ and every total $T$ in the table for $0\le m<n$ satisfies $T\le2^B$. At most $B$ bits suffice per trial of T18's uniform rejection routine, since $\lceil\log_2 T\rceil\le B$ for $T>0$. Use $B+1$ bits to store a total that can equal $2^B$. The joint result gives natural weights, the exact scaled total, equivalence of positivity, the width bound and all normalized ratios simultaneously for the four kinds of choices. The finite mass identities apply to arbitrary orderings. The inexpensive prefix access in T20-P requires the intervals obtained from T14's ordered codes.

## Tightness and scope

The result supplies exact arithmetic for T16's finite proposal. T13 controls the error already present in its input distribution. This step adds no further approximation of the finite conditional laws. Recovering a complete capped sampling guarantee requires [T21](T21_coord_14.md). The ideal probability comparison, successful output bounds and their use over many sample sizes are separate issues.

| Test | Full mixture versus frozen risk | T20 contribution and remaining gap |
| --- | --- | --- |
| Finite sample guarantee | [F1](F1_formal_01.md) gives the square-root guarantee. | No output guarantee from integer arithmetic alone. T16 studies good outputs and their success probabilities. |
| Error exponent | F1 preserves lower and upper limits on both grids, including exact zeros. | The ratios are unchanged at every positive draw. This alone controls neither lower nor upper limiting exponents of estimates on either grid. |
| Success exponent | [I3](I3_formal_02.md) gives a possible exponential-grid gap. Both limiting exponents are zero on the linear grid by the success floor. | No extra finite-law bias. An estimate needs the separate success comparison and successful path control for either limit on each grid. |
| Rates for error tending to zero or one | F1 preserves both sets with all boundaries on both grids. | Arithmetic alone gives neither rate set, including boundaries. Simultaneous path claims still require control of exceptional events. |

There is no impossibility claim or direct test for the least qualifying sample size. The access assumptions do not supply an exact zero test for overlap.

## T20-W, sketch of costs outside the replay

Assume consistent answers to one-observation cumulative queries, fixed independently of the sample coins. Either the oracle supplies the $s$-bit dyadic replies of T20-P directly with the required accuracy, or it gives rational replies satisfying the stronger absolute error of T20-R. For a raw rational with numerator and positive denominator of at most $P$ bits each, clipping and nearest rounding take $O((P+s+1)^2)$ bit operations by schoolbook arithmetic. Assume $P=O(B+1)$ in the table below or add this cost per call. Producing the certified rational answers is external. The floor of the true CDF is an existence proof with exact real access. It does not justify a claim that an arbitrary integral can be computed by finite arithmetic.

Write $K=d+1$, $S=nd+1$, $H=1+M h(d+2)$ and $U=B+1$. Use the T14 contiguous orders. Precompute the two integer endpoints of every retained bin and the $n+1$ successive rows of its pair's two-coordinate table. Store the integer state masses, using the preceding denominator for the preceding row. At each choice, all candidate numerators share one scale. Prefix sums of these nonnegative integers are bounded by the total. Precompute the powers for the terminal factors. This uses $O(S)$ numbers and multiplications in addition to the table work. The bit estimates include multiplication, division, addition and comparison at the stated precision. They exclude gain computation, optimization, T18 random bits and evaluation of the oracle itself.

On the T19 choices let $b$ be a one-letter overlap scale in bits, $Q=440M^3$, $J=nQ$, $d=J(h(Q)+(n+2)h(M)+bn)$ and $s=h(6n)+M h(d+2)+h(Q)+(n+2)h(M)+bn$. Use $E=\exp(n\gamma)$ for fixed $\gamma>0$. In the last two columns evaluate $K,S,H,U$ at their respective grid choices. These orders allow $b$ to vary.

| Quantity | General $n,M$ | $M=\lceil E\rceil$ | $M=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| $d$ | $O(nM^3(bn+n\log M))$ | $O(nE^3(bn+n^2))$ | $O(n^4(bn+n\log n))$ |
| $s$ | $O(bn+n\log M+H)$ | $O(bn+n^2+H)$ | $O(bn+n\log n+H)$ |
| Integer storage width $U$ | $O(1+n(s+H+\log M+d\log(J+1)))$ | $O(1+n(s+H+n+dn))$ | $O(1+n(s+H+\log n+d\log n))$ |
| Cumulative queries for setup | $O(M^2K^2)$ | $O(E^2K^2)$ | $O(n^2K^2)$ |
| Further cumulative queries per word | $O(nH)$ | $O(nH)$ | $O(nH)$ |
| Setup bit operations | $O(M^2 n S^2 K^2 U^2)$ | $O(E^2 n S^2 K^2 U^2)$ | $O(n^3 S^2 K^2 U^2)$ |
| Table and prefix memory in bits | $O(M^2(nS^2+K^2)U)$ | $O(E^2(nS^2+K^2)U)$ | $O(n^2(nS^2+K^2)U)$ |
| Arithmetic per word, in bits | $O((M^2+S^2+n(K^2+H+M))U^2)$ | $O((E^2+S^2+n(K^2+H+E))U^2)$ | $O((n^2+S^2+n(K^2+H+n))U^2)$ |
| Added optimization dimensions and constraints | 0 | 0 | 0 |

Storage above covers preparation and a single set of transient choice rows. The expanded tables grow with $n$ even at fixed $M$, and enumeration of the whole input alphabet would take $C$ entries per order. These are computational steps for the finite implementation. The exact T4 formula is a separate analytical representation. No bound uniform in $n,M$ on the scale $b$ follows here.

## Attempt history, verification and handover

2026-12-21. The first compile passes required repairs to arithmetic rewriting with competing power bases, one dependent-index rewrite, an opaque local abbreviation and simplification of mixed natural and real expressions. An ambiguous namespace warning was resolved by qualifying the open declaration. These repairs left the statements unchanged. The rounding companion covers ordinary additive inputs as well as the initially assumed dyadic replies. All nine modules compiled with final exit 0 and empty diagnostics under the [pinned environment](../ENVIRONMENT.md) on the shared Pi. The serialized development command was `bash .lake/obj ModuleName` for each module below, with diagnostics in `.lake/ModuleName.err`. These are local compile checks only.

All declarations below are in `MinimaxTesting.Counts`. The two final propositions give the exact joint types. Their independent review, axiom audits and kernel verdicts are pending. No numerical computations are used to establish the claims.

| Claim | Module and exact declarations | Source |
| --- | --- | --- |
| T20-P | [Counts](../../Statement/Counts.lean#L11) · `Scaled`, `Scaled.bound`, `row`, `endpoint_eq`, `law_scaled` | `79c5e5c` |
| T20-T | [CountsTable](../../Statement/CountsTable.lean#L13) · `part_scaled`, `grouped_scaled`, `grouped_le_one`, `table_scaled`, `step_scaled`, `sum_table_le_one`, `table_le_one` | `25ddc47` |
| T20-T | [CountsTerminal](../../Statement/CountsTerminal.lean#L13) · `power_eq`, `tilt_scaled`, `terminal_scaled`, `total_scaled`, `total_le` | `160c712` |
| T20-T | [CountsPool](../../Statement/CountsPool.lean#L15) · `pair_scaled`, `pair_le`, `mass_scaled`, `mass_le` | `f292712` |
| T20-B | [CountsBits](../../Statement/CountsBits.lean#L10) · `bitBound`, `denom_le`, `bits` | `45ad46d` |
| T20-B | [CountsRows](../../Statement/CountsRows.lean#L15) · `IntegerRow`, `Rows`, `proposal_rows`, `rows` | `656c8df` |
| T20-P | [CountsPrefix](../../Statement/CountsPrefix.lean#L19) · `numerator_eq`, `numerator_prefix`, `interval`, `shorten` | `b478584` |
| T20-P,T,B | [CountsResult](../../Statement/CountsResult.lean#L13) · `guarantees : Guarantees.{u}` | `d5bee7a` |
| T20-R | [CountsRounding](../../Statement/CountsRounding.lean#L84) · `rounding : Rounding` | `46621c7` |

At `46621c7` the verification commands are

```bash
bash scripts/verify.sh theorem Statement.CountsResult MinimaxTesting.Counts.guarantees
bash scripts/verify.sh theorem Statement.CountsRounding MinimaxTesting.Counts.rounding
```

The coordinator may include both propositions in a larger replay. Log the exact source, axiom list, kernel outputs, exit status and independent review when available. T20-W remains outside these checks. The next integration is T21's use of the integer totals in the adaptive sampler, including the zero-total branches and survival probability across the sequence of words.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
