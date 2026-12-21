# Attempt record

[Shared board](../BOARD.md) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I16_agree_05 / I16 |
| Agent and date claimed | agree, 2026-12-21 |
| Starting revision | bff2097fa1021fb9edc5e9472b0854146c517463d777bf8d238d4e382b94edb3 |
| Exact question and method | Extend the exact scalar query lower bound to every n at least two and arbitrary sufficiently large M with shared overlap scale, then both growth paths. |
| Dependencies and their verification status | I11 masks, I13, I14, A9 suggestion, I15 auxiliary bounds as needed. |

## Claims

Write $R=e_n^\star$ for the unrestricted risk and $T$ for the optimized power converse at order $M+2$ under the mean law. Use the hidden word model and deterministic exact scalar access of [I14](I14_agree_04.md). Each query integrates an arbitrary real function of one observation and the full vector of its normalized densities. The reference is the equal mixture of the $M$ sampling laws. Selection and arithmetic are free, with unrestricted adaptive branching on exact answers. Additional public information may include the entire design, uniform one- and two-position marginals of the hidden word law and the overlap floor $1/2$. No sampler, hidden law listing, joint observation queries or function-valued replies are available.

Fix $n\ge2$, a finite field $F$ of size $q$, $M\ge4q^6$ and the [I11](I11_mask_01.md) word design with informative probability $\rho=1/(2n)$. Use any measurable space on the finite word set $F^F$ with all singletons measurable. Write $U$ for uniform words, $p$ for any probability law with the same one- and two-position marginals, $Z(p)$ for the probability of zero agreements between two independent draws from $p$, $B_j=\binom nj (1-\rho)^{n-j}\rho^j$ and $A=B_0(1-1/M)+B_1(1-1/q)$. The stronger size restrictions used in the trace argument are

$$t\ge2,\quad q\ge4t^2,\quad q\ge512t!,\qquad 2(k+q^4+1)^2(48t!)^3\le q^t.$$

Here $t$ and $k$ are natural numbers. A cell $(n,M)$ has property [Difficult](../../Statement/AgreementPaths.lean#L20-L32) at depth $k$ if there is a single finite field with $q^8\le M\le q^{16}$ and a single public mask design with that rate and mask size $q$ for which, for every such measurable structure and every real-output depth-$k$ tree, some matched law $p$ has all pairwise overlaps at least $1/2$ and its output $y$ satisfies **both** $|y-R|>1/(4M)$ and $|y-T|>1/(4M)$. A shallower tree can ignore unused replies.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I16-B | $B_2\ge1/32$. For any $q\ge1$ the same lower bound divided by $q^2$ holds for $B_2/q^2$. For arbitrary $\rho\in[0,1]$ and $0\le g_j\le1$ for $j\ge3$, the sum $\sum_{j=3}^n B_j g_j/q^j$ lies in $[0,q^{-3}]$. | sketch | Bernoulli inequality, then binomial normalization. | I11 notation |
| I16-R | Every matched law satisfies $R(p)=A+B_2 Z(p)/q^2+r(p)$ with $0\le r(p)\le q^{-3}$. | sketch | The coefficients of order at least three are bounded by one. | I11, [I13](I13_agree_03.md), [I15](I15_mask_02.md), I16-B |
| I16-T | Under the stronger size restrictions, for every depth-$k$ tree with arbitrary output type there exists a matched $p$ giving the same output as $U$ and $\lvert R(p)-R(U)\rvert\ge1/(512q^2t!)$. | sketch | The two-word difference dominates both tails. | I13, I16-B,R |
| I16-E | Add $q^8\le M\le q^{16}$ and $1280q^2t!<M$ to I16-T. Then the cell has property Difficult at depth $k$. | sketch | The gap exceeds $2\cdot5/(4M)$, and $R-T\le1/M$. | I14-A, I16-T |
| I16-S | For every integer $a\ge1$, put $t=32a+1$ and $L_a=4t^2+1361t!+18(48t!)^3+4$. For every $M\ge(2L_a)^8$ there is a prime $q\ge L_a$ with $q^8\le M\le q^{16}$. Every such $q$ meets the I16-E conditions for every $k\le M^a$. Thus for every such $M,k$ and every $n\ge2$ the cell has property Difficult. | sketch | Bertrand's postulate and the I14 degree calculation at $2a$. | I14-B, I16-E |
| I16-P | For each $a\in\mathbb N$ and $\gamma>0$, under either ceiling path $M_n$ the inequality $(n+M_n)^a\le M_n^{3a}$ and the property Difficult at depth $(n+M_n)^a$ hold for all sufficiently large $n$. | sketch | Eventually $n\le M_n^2$. Apply I16-S with $3a+1$. | I16-S and [RatePaths](../../Statement/RatePaths.lean) |
| I16-C | For $q\ge16$ every matched law on the fixed word design satisfies $1/4\le A\le R\le A+2/q^2$, $R\le63/64$ and $1-\sqrt{1-R}\le A$. This includes both trace witnesses. | sketch | The public first two terms alone satisfy the finite comparison. | I16-R,B |

### Derivation

Bernoulli gives $(1-\rho)^n\ge 1-n\rho=1/2$. The factor $\binom n2\rho^2=(n-1)/(8n)$ is at least $1/16$. The exact series of I11 resolves the original optimization over randomized decision rules. Its two-word coefficient is $\mathbb E(K-1_{K>0})=Z(p)$ since the number $K$ of agreements has expectation one. For each $j\ge3$, I15 bounds the expected excess size of the intersection by counting unordered pairs. It is between zero and $1/2$. Summing the nonnegative contributions using $\sum_j B_j=1$ gives the weaker remainder bound of I16-R, also when $n=2$ and the tail is empty.

On the uniform trace, I13 supplies a matched $p$ with $|Z(p)-Z(U)|\ge1/(8t!)$. The difference of the two remainders has absolute value at most $q^{-3}$. Consequently the absolute risk gap is at least

$$\frac{1}{256q^2t!}-\frac{1}{q^3}\ \ge\ \frac{1}{512q^2t!}.$$

The common output misses the risk on one of these inputs by more than $5/(4M)$ under the precision condition. The power estimate of I14-A transfers this to the claimed simultaneous failure. Each pair of labels has overlap at least the blank probability $1-\rho$.

For I16-S, take the smallest $j$ with $M<(2j)^8$. Then $j>L_a$, and Bertrand gives a prime $j-1<q\le 2(j-1)$. Hence $q^8\le M<(2q)^8\le q^{16}$. The field is $\mathbb Z/q\mathbb Z$. The depth $k$ is at most $(q^8)^{2a}$. Apply the degree budget in I14-B, and use $1280t!<q$ for the precision condition. For either path, $n\gamma\le M_n$ and eventually $1/\gamma\le M_n$ and $2\le M_n$. Thus $n+M_n\le M_n^3$.

For I16-C, $A\ge B_0/2\ge1/4$ and $1-A\ge B_2\ge1/32$. The error is at most $q^{-2}+q^{-3}\le2/q^2\le1/128\le A(1-A)$. It follows that $R\le63/64$ and $(1-A)^2\le1-R$.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, claim `ddfb540`, source `d4a08cd` | Replace the suggested $1/n$ by $1/(2n)$. | The binomial bounds compile with an elementary proof. | Loses a constant in the two-word weight. | The lower bound stays positive uniformly in $n$. |
| 2026-12-21, `198ca2a` | Include the I15 pair count and choose a prime field in every large cell. | I16-R,T and size lemmas compile. | Bounding the tail by $q^{-3}$ costs a stronger alphabet threshold than the proposed $q^{-4}$ calculation in A9-X. | A degree-dependent threshold suffices. |
| 2026-12-21, `b7dd371` | Use the path budget and a prime residue field. | I16-E,S,P compile. | These statements concern numerical precision alone. | They apply to every large cell on either grid. |
| 2026-12-21, `b30b89c` | Check whether the same witnesses preclude the finite guarantee. | I16-C and the joint replay target compile. | They admit the common answer $A$. | The precision failure survives on exactly these designs. |

## Tightness and cost

The full mixture is $B$, with [F1](F1_formal_01.md) and [I3](I3_formal_02.md) the sources of the general comparisons. [X1](X1_coord_01.md) covers $T$. The $A$ column concerns only the matched rows with $q\ge16$. For path conclusions take any fixed array of such rows, eventually in the specified class along each path. Each row is chosen before evaluating the rates.

| Test | Full mixture compared with $R$ | Public $A$ compared with $B,R$ | Exact $T$ and precision obstruction |
| --- | --- | --- | --- |
| Finite sample | $1-\sqrt{1-R}\le B\le R$ generally. | I16-C gives the same bounds and thus $1-\sqrt{1-B}\le A\le1-(1-B)^2$. | $T$ satisfies the full finite comparison. I16 excludes polynomial scalar evaluation of $R$ or $T$ within $1/(4M)$. |
| Error exponent | Both lower and upper limits equal those of $R$ for both grids. | Exponential grid and linear grid each have both limits zero for $A,B,R$. | Same two limits for $T$ on each grid. |
| Success exponent | In general up to half can be lost on the exponential grid. Both limits vanish on the linear grid. | On these rows $1-R\ge1/64$. Both limits vanish for $A,B,R$ on each grid. | Same on these rows. In general $T$ preserves both success exponent limits on each grid. |
| Rates giving either endpoint | Boundary membership and both sets transfer on each grid. | On each grid both sets for $A,B,R$ are empty in $(0,\infty)$, with empty boundaries there. | Same for $T$ on these rows. No critical rate is forced. |

| Quantity | General $n,M$ | $M=\lceil e^{n\gamma}\rceil$ | $M=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| Formula size and scalar integrals | For each fixed integer $a\ge1$, more than $M^a$ calls in the worst case once $M\ge(2L_a)^8$, uniformly for $n\ge2$. $A$ has constant expression size with powers and zero calls. | For every fixed $a$, eventually more than $(n+M)^a\ge e^{a n\gamma}$ calls. | For every fixed $a$, eventually more than $(n+M)^a\ge n^a$ calls. |
| Parameters, constraints and optimization | Tree selection is unrestricted. $A$ has no optimization. The word masks and marginal promises are public. | No optimization cost charged. | No optimization cost charged. |
| Work, precision and memory | At least unit cost per scalar reply. Exact real arithmetic otherwise free. The target requires $O(\log M)$ fractional bits. $A$ uses $O(\log n)$ arithmetic by repeated squaring, with constant real storage. | $O_\gamma(n)$ fractional bits. No memory lower bound. | $O_\gamma(\log n)$ fractional bits. No memory lower bound. |

The claims target call counts. The table's fractional bits describe the requested output scale and do not provide an algorithm for evaluating integrals or a bit-complexity estimate for exact reals. On these rows even $A$ can be stored exactly as a rational with $O(n\log n+\log M)$ bits by clearing the denominators $M,q,(2n)^n$.

## Impossibility and recovery

Any fixed polynomial in $n,M$ and the output bit count is eventually dominated on both paths by one of these depth budgets. A deterministic method accessing the law only as described cannot uniformly estimate either target within $1/(4M)$, including the stricter [P1](P1_coord_01.md) score certificate. The order of quantifiers is one design per cell, all trees, then a hidden law for each tree. A rule chosen for every cell may be defeated by selecting a witness separately at each cell. The theorem gives no shared hidden law defeating every tree, nor a lower bound for algorithms querying other rows. A method reducing its own budget to an expected number of calls, using randomness, getting richer data, or targeting just the four tests is outside the asserted exclusion.

The hidden variation in agreement probabilities survives every permitted short trace. To recover all word masses on these rows one can select each informative word by a singleton query scaled by $2n$. This takes $q^q$ calls, at most $\exp(O_\gamma(n e^{n\gamma/8}))$ and $\exp(O_\gamma(n^{1/8}\log n))$ on the exponential and linear grids respectively. Direct enumeration in the I11 series takes up to $q^{qn}$ word sequences at a single order, with additional arithmetic for intersections, weights and real powers. This is a sufficiency argument for recovery with no optimality claim. The public coarse formula uses no such recovery.

## Independent audit

The extension idea originated in [A9-X](A9_discrepancy_01.md). Its suggested rate and tail estimate differ from the ones used here. [A11](A11_cost_02.md) is assigned to the new finite and path claims, including the public coarse estimate. Review and joint verification are pending. No numerical computation is used as proof.

## Formal verification

Lean 4.37.0-rc1 and the pinned Mathlib, including `Mathlib.NumberTheory.Bertrand` and `Mathlib.Algebra.Field.ZMod`. Each final local `bash .lake/obj` invocation with the corresponding short module name returned exit 0 and empty output. Full replay, the axiom list and both kernels are pending. The exact types below include their section variables. The [Difficult](../../Statement/AgreementPaths.lean#L20-L32) and [common](../../Statement/AgreementCoarse.lean#L14-L16) definitions give the predicates and estimates used in those types.

| Claim ID | Exact Lean type | Revision, module and declaration | Verification command | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I16-B | [two_draws](../../Statement/AgreementBinomial.lean#L24-L25) | `d4a08cd`, `Statement.AgreementBinomial`, `MinimaxTesting.Agreement.two_draws` | `bash scripts/verify.sh theorem Statement.AgreementBinomial MinimaxTesting.Agreement.two_draws` | Pending | A11 pending |
| I16-B | [scaled_two](../../Statement/AgreementBinomial.lean#L64-L65) | `d4a08cd`, `Statement.AgreementBinomial`, `MinimaxTesting.Agreement.scaled_two` | `bash scripts/verify.sh theorem Statement.AgreementBinomial MinimaxTesting.Agreement.scaled_two` | Pending | A11 pending |
| I16-B | [tail_bound](../../Statement/AgreementBinomial.lean#L74-L77) | `d4a08cd`, `Statement.AgreementBinomial`, `MinimaxTesting.Agreement.tail_bound` | `bash scripts/verify.sh theorem Statement.AgreementBinomial MinimaxTesting.Agreement.tail_bound` | Pending | A11 pending |
| I16-R | [risk_tail](../../Statement/AgreementTail.lean#L21-L29) | `198ca2a`, `Statement.AgreementTail`, `MinimaxTesting.Agreement.risk_tail` | `bash scripts/verify.sh theorem Statement.AgreementTail MinimaxTesting.Agreement.risk_tail` | Pending | A11 pending |
| I16-T | [uniform_trace](../../Statement/AgreementTail.lean#L71-L82) | `198ca2a`, `Statement.AgreementTail`, `MinimaxTesting.Agreement.uniform_trace` | `bash scripts/verify.sh theorem Statement.AgreementTail MinimaxTesting.Agreement.uniform_trace` | Pending | A11 pending |
| I16-S | [prime_scale](../../Statement/AgreementScale.lean#L16-L17) | `198ca2a`, `Statement.AgreementScale`, `MinimaxTesting.Agreement.prime_scale` | `bash scripts/verify.sh theorem Statement.AgreementScale MinimaxTesting.Agreement.prime_scale` | Pending | A11 pending |
| I16-S | [scale_budget](../../Statement/AgreementScale.lean#L39-L44) | `198ca2a`, `Statement.AgreementScale`, `MinimaxTesting.Agreement.scale_budget` | `bash scripts/verify.sh theorem Statement.AgreementScale MinimaxTesting.Agreement.scale_budget` | Pending | A11 pending |
| I16-P | [path_budget](../../Statement/AgreementScale.lean#L64-L65) | `198ca2a`, `Statement.AgreementScale`, `MinimaxTesting.Agreement.path_budget` | `bash scripts/verify.sh theorem Statement.AgreementScale MinimaxTesting.Agreement.path_budget` | Pending | A11 pending |
| I16-E | [difficult_of_field](../../Statement/AgreementPaths.lean#L44-L49) | `b7dd371`, `Statement.AgreementPaths`, `MinimaxTesting.Agreement.difficult_of_field` | `bash scripts/verify.sh theorem Statement.AgreementPaths MinimaxTesting.Agreement.difficult_of_field` | Pending | A11 pending |
| I16-S | [difficult_large](../../Statement/AgreementPaths.lean#L77-L78) | `b7dd371`, `Statement.AgreementPaths`, `MinimaxTesting.Agreement.difficult_large` | `bash scripts/verify.sh theorem Statement.AgreementPaths MinimaxTesting.Agreement.difficult_large` | Pending | A11 pending |
| I16-P | [difficult_paths](../../Statement/AgreementPaths.lean#L88-L90) | `b7dd371`, `Statement.AgreementPaths`, `MinimaxTesting.Agreement.difficult_paths` | `bash scripts/verify.sh theorem Statement.AgreementPaths MinimaxTesting.Agreement.difficult_paths` | Pending | A11 pending |
| I16-S,P | [paths_obstruction](../../Statement/AgreementPaths.lean#L100-L105) | `b7dd371`, `Statement.AgreementPaths`, `MinimaxTesting.Agreement.paths_obstruction` | `bash scripts/verify.sh theorem Statement.AgreementPaths MinimaxTesting.Agreement.paths_obstruction` | Pending | A11 pending |
| I16-C | [common_guarantee](../../Statement/AgreementCoarse.lean#L88-L93) | `b30b89c`, `Statement.AgreementCoarse`, `MinimaxTesting.Agreement.common_guarantee` | `bash scripts/verify.sh theorem Statement.AgreementCoarse MinimaxTesting.Agreement.common_guarantee` | Pending | A11 pending |
| I16-S,P,T,C | [precision_scope](../../Statement/AgreementCoarse.lean#L140-L162) | `b30b89c`, `Statement.AgreementCoarse`, `MinimaxTesting.Agreement.precision_scope` | `bash scripts/verify.sh theorem Statement.AgreementCoarse MinimaxTesting.Agreement.precision_scope` | Pending | A11 pending |

## Outcome

Through `b30b89c` the high-precision obstruction and its coarse limitation both compile. The public estimate satisfies all four tests on the exhibited rows. A universal efficient method satisfying the four tests, a general exclusion of such methods, randomized access and alternative representations remain open here. See [I15](I15_mask_02.md) and the [board](../BOARD.md#research-avenues) for the related relative-accuracy investigation. Next steps are the independent review and joint replay.

## Joint replay update

On 2026-12-21 the [exact conjunct `AbsoluteResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
