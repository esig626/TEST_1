# I3 · Exact scalar mixtures and the success exponent

[Board](../BOARD.md) · [A2-G](A2_refcheck_01.md) · [Independent review](A3_cost_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I3_formal_02 / I3 |
| Agent and date claimed | formal, 2026-12-21 |
| Starting revision | `c948dc37d767f34b7e62ce3896db297e9dcf7003b22984c9faa73038286ad444`, published `9b2858b` |
| Exact question and method | For every n and M show 1/k ≤ 1−B ≤ √(2/M) versus minimax success between 1/M and 2/M with k=ceil√M using a common atom and binary tests. Investigate equality. |
| Dependencies and their verification status | A2-G supplied the mathematical construction. The [F1 replay](../logs/f1-a0bfb55.log) covers the full frozen theorem, including the directional decision bound and accuracy. I3 also uses `Realization.ceiling` and `Realization.reveal_risk`. Independent review and replay of the new claims remain pending. |

The new results in this record are labeled `sketch` until the project verification procedure is complete. Throughout, $S=1-e_n^\star$, $B$ denotes the entire optimized mixture bound and $U=1-B$. Experiments are indexed by all admissible integer pairs $(n,M)$ and fixed before choosing any rate.

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I3-F | For all $n\ge1,M\ge2$ there exist experiments A and B' on $\mathbb N$ with $k=\lceil\sqrt M\rceil$, $U_A=U_{B'}=S_{B'}=1/k$, $1/M\le S_A\le2/M$ and $U_A\le\sqrt{2/M}$. | sketch | `Gap.matched` and `Gap.Matched` | F1, Realization |
| I3-R | A single pair of arrays satisfies I3-F at every admissible cell. For every $\gamma>0$ the two true success exponents on the exponential path are $\gamma$ and $\gamma/2$, and the common scalar mixture success exponent is $\gamma/2$. On the linear path all four exponents are zero. | sketch | `Gap.sharp_gap` | I3-F |
| I3-O | For each $\gamma>0$ every map of the complete exact scalar table to an extended nonnegative exponent or to a sequence of real success estimates fails on some fixed array with a finite limiting true success exponent. | sketch | `Gap.scalar_obstruction`, `Gap.sequence_obstruction` | I3-R |
| I3-L | For every universe and integer sequence $M_n$ with $\log(M_n)/n\to0$, if eventually $0\le v_n\le e_n^\star$ for an arbitrary experiment of size $(n,M_n)$, the success exponent of $1-v_n$ is zero. Includes every linear path for every $\gamma>0$. | sketch | `Gap.subexponential_success`, `Gap.linear_success` | Realization.ceiling |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `9b2858b` | Claimed the grouped partial disclosure construction suggested in A2-G. | Chose group quotient and remainder for arbitrary M. | A cardinality proof using a dependent rewrite required replacing it by a direct injection. | Every block has at most k labels, the first has exactly k. |
| 2026-12-21, `9c4efa8` | Proved feasibility by label-specific binary tests. Concentrated the mixture on one repeated label and let the conjugate power tend down to one. | Direct Lean elaboration passed for I3-F, with exact equality of the two scalar bounds. | Initially only a two-sided interval for U was targeted. Taking the limit produced the exact upper bound. | The true error in every inequality is the frozen minimax risk. |
| 2026-12-21, `50eb0d3` | Chose both arrays before the rate and took the logarithmic limits. | Direct Lean elaboration passed for I3-R. | Each real logarithmic limit needs eventual strict positivity. | The definition `exponent` includes this premise as a proved conjunct. |
| 2026-12-21, `8e22b0a` | Quantified over arbitrary forecasts from all table entries. Proved the uniform success floor suffices for subexponential paths. | Direct Lean elaboration of the combined result passed. | The coordinator queued both replays and the transitive axiom audit. The extension needs independent review. | I3-O and I3-L remain sketches. |

## Derivation

**I3-F.** Give labels $0,\ldots,M-1$ their quotient by k. The remainder injects each group into $\{0,\ldots,k-1\}$. There are at most k groups and the first contains k labels. In A the single observation is blank with probability $q=(1-1/k)^{1/n}$ and otherwise names the true group. The sample is therefore informative with probability $1/k$. In B' the group is always named.

For A, give each label its own binary test for any disclosure of its group. Under the true law it succeeds with probability $1/k$. Under a common mixture indexed by $w$, the sum of the test probabilities equals $\sum_i w_i |G(i)|/k\le1$, where $G(i)$ is the group containing label $i$. The tests need not constitute a legal common decision rule. F1-H applies to each binary test separately and bounds both directions for every order. Thus $1-1/k$ is admissible for every common mixture, giving $U_A\ge1/k$.

For either experiment, concentrate the mixture on a label in the first group. All k corresponding product laws equal that mixture. Their forward divergences are zero, and all other optimized contributions are nonnegative. For any admissible $\varepsilon$ and $p>1$, the order $p/(p-1)$ gives $k(1-\varepsilon)^p\le1$. Continuity at $p=1$ gives $U\le1/k$ after taking the infimum.

For A, integrate the sum of decision weights of a group under its common product law. Away from the blank sample the sum is at most one, and at the blank sample it equals that group's share of the common rule. Summing over groups gives total diagonal success at most $1+k/k=2$. Uniform random choice gives the opposite bound $S_A\ge1/M$. For B', lift a decoder of the group by assigning each label one kth of the decoder's probability for that group. Any surplus goes to a fixed label so the rule is normalized everywhere. The group problem has zero risk. Taking the infimum gives $S_{B'}\ge1/k$. The frozen converse gives $S_{B'}\le U_{B'}$ and hence equality.

**I3-R and I3-O.** The exact scalar table is identical at every cell. For a path with $M_n\to\infty$ and $\log M_n/n\to r$, squeezing gives $-\log S_A/n\to r$, and $\log k/n\to r/2$ by $\sqrt M\le k\le2\sqrt M$. Rounding a quantity $x\ge1$ up to the next integer increases its logarithm by at most $\log2$. Thus $r=\gamma$ on the exponential path and $r=0$ on the linear path. An estimator given the identical table must give the same answer for A and B'. Uniqueness of limits makes this impossible for exponential success exponents.

**I3-L.** Uniform random choice bounds any valid lower bound's associated success by $1/M_n\le1-v_n\le1$. Its logarithmic rate is squeezed between zero and $\log M_n/n$.

## Tightness and cost

| Test | Full mixture compared with true error | Evidence or unresolved gap |
| --- | --- | --- |
| Finite sample accuracy | The two arrays both satisfy F1. They witness the bound $1/k$ on the associated success with different minimax success exponents. | I3-F |
| Error exponent | On both growth paths for each array the errors tend to one, giving lower and upper error exponents zero. | Consequence of I3-F and $M_n\to\infty$. No information obstruction for this test. |
| Success exponent | Exponential lower and upper limits equal $\gamma$ for A versus $\gamma/2$ for B' and their common mixture. Linear lower and upper limits are all zero. | I3-R, I3-O and I3-L |
| Rates giving either endpoint | In each array under each law every positive rate gives error tending to one, and none gives error tending to zero. No positive boundary rates. | Consequence of I3-F. No failure of the endpoint comparison. |

The information restriction gives an estimator all exact scalar mixture values for all legal $(n,M)$ simultaneously, with a fixed dummy value at invalid cells. It may know the growth rate and access this table with unlimited precision, memory and computation. This is strictly a test of information sufficiency. There is no computational lower-bound claim.

| Quantity | General n and M | Exponential path | Linear path |
| --- | --- | --- | --- |
| Individual laws of the witnesses | Two atoms per label in A, one in B'. No integration needed once the probabilities are given. | $O(e^{n\gamma})$ entries if materialized. | $O(n\gamma)$ entries if materialized. |
| Shape and parameters | One root q, integer block size k, group quotient. No optimization needed for the derived exact scalar value. | $k=\lceil\sqrt{M_n}\rceil$ | $k=\lceil\sqrt{M_n}\rceil$ |
| Work and precision allowed to the estimator | Unrestricted arbitrary function of exact table. | Insufficient for success rate by I3-O. | The constant exponent zero suffices by I3-L. |

## Impossibility and recovery

I3-O excludes every deterministic map from the entire optimized scalar table, including exact rewrites retaining only that table, for exponential success-rate preservation. These witnesses differ in the probability that the group becomes visible. An extension must distinguish this pair or fail on at least one. Supplying the disclosure probability separates this pair and is sufficient on the two-element class by I3-R. No minimal statistic is claimed for general experiments. Richer inputs such as the individual laws or their mixed moments remain available to constructions in T1 and T3. The binary-tradeoff variant in A2-G is outside these Lean declarations.

## Independent audit

The [A3 cost reviewer](A3_cost_01.md) is independent of the author of I3 and the proposer of A2-G. A3 reports no open mathematical objection to the finite witnesses through `9c4efa8` or the simultaneous limits at `50eb0d3`. The additional estimator and universal lower-bound results at `8e22b0a` still need independent review. The proof uses no numerical evidence.

## Formal verification

Complete source revision `8e22b0a7854705fd8cd542e67525a8d92e09392917c91cb6072c40b3b45743d1`. Lean 4.37.0-rc1 on aarch64, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Development used `LEAN_NUM_THREADS=1` with the pinned Lake search path. The coordinator runs the official checks. All names below live in `MinimaxTesting.Gap`, with `Family` and `risk` imported from `MinimaxTesting.Realization`. Source links give exact types and binders.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I3-F | `∀ {n M : ℕ}, 0 < n → 2 ≤ M → ∃ E F : Experiment ℕ n M, Matched E F` | `9c4efa8` [Statement.Gap.matched](../../Statement/Gap.lean#L87) | Combined dependency | Pending | A3 |
| I3-R | [Exact existential, both arrays before γ](../../Statement/GapRates.lean#L126-L133) | `50eb0d3` `Statement.GapRates` `sharp_gap` | Combined dependency | Pending | A3 |
| I3-O | [Exact extended-rate assertion](../../Statement/GapRecovery.lean#L27-L28) | `8e22b0a` `Statement.GapRecovery` `scalar_obstruction` | Combined dependency | Pending | Pending |
| I3-O | [Exact sequence assertion](../../Statement/GapRecovery.lean#L39-L40) | `8e22b0a` `Statement.GapRecovery` `sequence_obstruction` | Combined dependency | Pending | Pending |
| I3-L | [Exact subexponential assertion](../../Statement/GapRecovery.lean#L56-L59) | `8e22b0a` `Statement.GapRecovery` `subexponential_success` | Combined dependency | Pending | Pending |
| I3-L | [Exact linear assertion](../../Statement/GapRecovery.lean#L77-L79) | `8e22b0a` `Statement.GapRecovery` `linear_success` | Combined dependency | Pending | Pending |
| I3 | [Conjunction of the above results](../../Statement/GapRecovery.lean#L84-L101) | `8e22b0a` `Statement.GapRecovery` `MinimaxTesting.Gap.recovery` | `bash scripts/verify.sh theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | Queued | Pending |

## Outcome

All I3 Lean sources compiled directly with exit status zero. The coordinator owns the official script, logs and independent review of the final extension. Upon resuming, check the recorded revision and resolve any objection or failed verification before promoting a claim. The scope is exactly scalar-table information and success exponents. General algorithms using richer inputs, cost bounds and the other three tests remain separate [research avenues](../BOARD.md#research-avenues).
