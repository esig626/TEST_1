# The optimized mixture bound can lose half the success exponent

## Abstract

Two arrays of experiments agree at **every** sample size and label count on the entire optimized Rényi mixture bound as a scalar. At every positive exponential growth rate γ, their minimax probabilities of correct identification have exponents γ and γ/2. The bound gives γ/2 for both. At linear growth every sequence of bounds $0\le v_n\le e_n^\star$ gives $-\log(1-v_n)/n\to0$. These statements isolate a loss of information that occurs before any numerical evaluation or tensorisation.

## Setting and results

For each integer pair $n\ge1,M\ge2$, take an [experiment](../../Statement.lean) with $M$ deterministic labels and $n$ independent observations under its selected label. Allow one measurable randomized decision rule. Write $S=1-e_n^\star$ for minimax success, $B$ for the [full optimized mixture converse](../../Statement.lean#L85-L118), and $U=1-B$. The same mixture serves every label. Orders and directions vary separately by label. The [verified starting theorem](mixture.md) yields $S\le U\le\sqrt S$.

**Theorem 1.** There exist two arrays A and D of experiments on the natural numbers such that at every admissible cell, with $k=\lceil\sqrt M\rceil$,

$$U_A=U_D=S_D=1/k,\qquad 1/M\le S_A\le 2/M.$$

Choose those arrays once. Along $M_n=\lceil\exp(n\gamma)\rceil$ for every $\gamma>0$, the limits of $-n^{-1}\log S_A$, $-n^{-1}\log S_D$ and $-n^{-1}\log U_A$ are respectively $\gamma$, $\gamma/2$ and $\gamma/2$. Along $M_n=\lceil n\gamma\rceil$ all three limits are zero. The linear path uses its admissible tail.

**Theorem 2.** Fix any $\gamma>0$. Every function of the entire scalar table $((B_{n,M}))$ with values in $[0,\infty]$ gives a wrong exponential-path success exponent on some array where the true exponent exists and is finite. The same holds for every function predicting a real sequence and required to have the correct limiting exponent, with eventual strict positivity.

**Theorem 3.** For any sequence with $\log M_n/n\to0$, take any eventually valid lower bounds $0\le v_n\le e_n^\star$. The success exponent of $1-v_n$ is zero. Experiments and observation spaces may vary across rows.

## Proofs

Partition the labels by their quotient on division by $k$, numbering from zero. There are at most $k$ groups, each with at most $k$ labels. The first contains exactly $k$. Under A a single observation is blank with probability $q=(1-1/k)^{1/n}$ and otherwise names the label's group. Under D it always names the group.

Concentrate the auxiliary mixture on any member of the first group. The forward divergences vanish for all $k$ members of this group. For every admissible candidate error $a$, the constraint at order $p/(p-1)$ implies $k(1-a)^p\le1$ for all $p>1$. All omitted contributions are nonnegative. Letting $p$ decrease to one and passing to the error infimum gives $U\le1/k$ for both arrays.

For A, test each label separately by asking whether its group was named at least once. Under the true label the test accepts with probability $1/k$. Under a mixture of weights $w_i$, the sum of acceptance probabilities is

$$\sum_i w_i\,|G(i)|/k\le1,$$

where $G(i)$ is the group containing $i$. The two Hölder bounds from the starting theorem apply separately to each binary test. Each optimized contribution at $a=1-1/k$ is bounded above by the corresponding acceptance probability under the mixture. This holds for every mixture, so $U_A\ge1/k$. The tests can all accept within a group. They need not be the outputs of a common decision rule.

For a common decision rule under A, sum the diagonal success probabilities over the labels. Within a group the observation law is identical. On the all-blank outcome, the total over all groups is at most one by normalization. Off this outcome, each group contributes at most $1/k$, because its decision weights sum to at most one there. Thus the total is at most two. The smallest diagonal success is at most $2/M$, and uniform guessing guarantees $1/M$. Under D, read the first observation and give each label in the reported group mass $1/k$, assigning any surplus to a fixed label. Use a fixed output on impossible samples. This gives $S_D\ge1/k$. The converse gives $S_D\le U_D\le1/k$.

For $\log M_n/n\to r$ and $M_n\to\infty$, the bounds on $S_A$ give exponent $r$ by squeezing. The inequalities $\sqrt M\le k\le2\sqrt M$ give exponent $r/2$ for $1/k$. The ceiling in either growth law changes the logarithm by at most $\log 2$ on its eventual tail. This proves Theorem 1.

Fill inadmissible cells of both scalar tables by zero. A predictor then sees exactly the same input for A and D, and cannot match the two distinct exponential-path limits. This proves Theorem 2 without a budget on computation or precision. It leaves methods using richer information from the sampling laws unrestricted.

Finally $1/M_n\le1-v_n\le1$ by uniform guessing. Taking scaled negative logarithms proves Theorem 3.

## Formal record

All declarations below have prefix `MinimaxTesting.Gap` at `722fa9d`. The proofs use the unchanged frozen formulation. The starting theorem has its own [verification record](../attempts/F1_formal_01.md).

| Result | Lean declarations |
| --- | --- |
| Theorem 1, finite | [matched](../../Statement/Gap.lean#L87) with [group_upper](../../Statement/GapEqual.lean#L80), [mixture_lower](../../Statement/GapTests.lean#L94), [low_success](../../Statement/GapGroups.lean#L114) and [high_success](../../Statement/Gap.lean#L53) |
| Theorem 1, simultaneous paths | [sharp_gap](../../Statement/GapRates.lean#L126), [path_limits](../../Statement/GapRates.lean#L75) |
| Theorem 2 | [scalar_obstruction](../../Statement/GapRecovery.lean#L27), [sequence_obstruction](../../Statement/GapRecovery.lean#L39) |
| Theorem 3 | [subexponential_success](../../Statement/GapRecovery.lean#L56), [linear_success](../../Statement/GapRecovery.lean#L77) |

[Joint declaration](../../Statement/GapRecovery.lean#L84) · [Kernel replay](../logs/gap-722fa9d.log) · [Attempt and independent audits](../attempts/I3_formal_02.md)
