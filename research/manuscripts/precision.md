# A finite-precision obstruction to certifying zero identification error

## Abstract

For every sample size and number of labels in the minimax problem, a procedure with finite dependence at the exact zero-risk reply table cannot give a uniform guarantee from the additive-error oracle studied here. Even deciding whether the risk is positive is impossible at uniform confidence above one half under the stated access and termination assumptions. On the family witnessing the obstruction, an additional exact zero decision restores the guarantee. Deciding an exact threshold at an interior point is a separate problem.

## Inputs and success criterion

Fix integers $n\ge1$ and $M\ge2$. Use the [frozen minimax risk](../../Statement.lean) r for a single randomized rule on n independent observations. We seek a number y satisfying

$$1-\sqrt{1-r}\le y\le r.$$

Such an answer has $y>0$ exactly when $r>0$. Consider the discrete observation space of natural numbers and the reference law $\mu=M^{-1}\sum_i R_i$. A query q consists of a real function $f_q$ of one observation and the vector of normalized likelihoods $(dR_i/d\mu)_i$, together with any positive tolerance $\delta_q$. Its value is the expectation of that function under $\mu$. All queries are integrable on the finite supports used below.

An oracle is a table of replies indexed by queries. A procedure knows n and M and may know the family, with access to the unknown parameter t only through the replies. The scalar readout $\operatorname{read}(q,a)$ of a reply a lies within the requested tolerance, including its endpoints. Correctness is required for **every** such table. We first allow arbitrary real replies. For the positivity results, replies can more generally belong to any alphabet with a fixed readout rule admitting a reply strictly inside the tolerance for every query and every real target. This permits dyadics with unbounded integer parts.

At a table o a run has finite dependence if there is a finite set of queries such that every table agreeing on these entries gives the same output. A deterministic adaptive run that halts has this property. We impose no bound on the number of queries or the amount of computation between them.

## The family

For $0\le t\le1$ let a single observation under label i be blank (symbol zero) with probability t and otherwise be its private symbol $i+1$, starting the labels at zero. The all-blank sample has probability $t^n$. Uniform guessing on that event and decoding a private symbol whenever available yield the optimum

$$r(t)=(1-1/M)t^n.$$

Indeed the rule’s weights sum to one at the all-blank tuple. Some label has weight at most $1/M$ there, giving unconditional error at least $t^n(1-1/M)$ even when $t=0$. At a positive-mass blank the likelihood vector is all ones. At a positive-mass private symbol it is M times the corresponding coordinate vector. Therefore every exact query value is

$$V_q(t)=t C_q+(1-t)D_q,$$

where $C_q$ evaluates the function on the blank and the all-ones vector and $D_q$ averages its evaluations on the private symbols and their corresponding vectors. At endpoints the unused terms have zero weight regardless of the versions chosen at null points.

## Theorem 1. Finite dependence precludes uniform certification

A deterministic procedure with finite dependence at the exact real reply table for $t=0$ cannot meet the displayed risk guarantee on every input and admissible table. For general reply alphabets as above, finite dependence at even one strictly interior reply table for $t=0$ precludes uniformly deciding whether risk is positive.

The same obstruction applies to randomized positivity decisions at any uniform success probability $p>1/2$. Use a fixed seed distribution independent of the experiment and oracle. Assume almost sure finite dependence at one strictly interior table for zero, and measurability of the positive-output event for every admissible table.

### Proof

Fix the interior table o. At positive t keep each reply of o whenever it is still strictly valid, and otherwise replace it with a strictly valid reply. For each fixed query the original reply is eventually valid as t decreases to zero by the affine formula. Every finite set of replies therefore agrees eventually. If correct at zero, the procedure returns a nonpositive value there. Finite dependence forces that same value at all sufficiently small positive inputs on these modified tables, contradicting positivity.

For randomized runs choose the same modified table for all seeds. Along a sequence of positive t tending to zero, finite dependence gives almost sure eventual agreement of each run with its output at zero. By dominated convergence, the probability of positive output converges to its value at zero. Correctness would force every probability along the sequence to be at least p and the limiting probability to be at most $1-p$.

## Theorem 2. Necessary displacement and interior thresholds

Suppose a run correctly separates zero at the exact zero table from one fixed $t>0$ at every admissible real table there. Each finite determining set at that zero table contains a query with

$$\delta_q<t|C_q-D_q|.$$

For $|f_q|\le1$ this implies $\delta_q<2t$. The function equal to one at the blank and minus one elsewhere attains displacement $2t$ from the exact zero table. This measures displacement from one particular table.

At every fixed $0<t<1$, neither predicate $r(u)\le r(t)$ nor $r(u)\ge r(t)$ is uniformly decidable on $0<u<1$ by a deterministic rule with finite dependence at the exact table for t, using admissible real tables.

### Proof

If all the determining entries had tolerance at least their displacement, the exact zero replies there could be reused at t. The remaining entries can take their exact values. This contradicts separation. For the second assertion reuse the interior-table argument on both sides of t. The risk is strictly increasing, and equality belongs to both closed predicates. Knowing that all inputs have positive risk does not remove this ambiguity.

## Theorem 3. Recovery on this family

Supply one extra decision of whether $t=0$. Return zero in that case. Otherwise query the blank indicator with tolerances $\delta=2^{-k}$ for $k=0,1,\ldots$. For reply z let $a=z-\delta$. Stop when $4nM\delta\le a$ and return $y=(1-1/M)a^n$. For every admissible real table this terminates, meets the finite risk guarantee and satisfies $1-y\le2(1-r(t))$.

### Proof

We have $t-2\delta\le a\le t$, so the stopping test holds whenever $\delta\le t/(4nM+2)$. At a stop, $0<a\le t$ and $a/t\ge1-1/(2nM)$. Bernoulli's inequality gives $(1-1/(2M))r(t)\le y\le r(t)$. Write $S=1-r(t)\ge1/M$. Since $\sqrt S-S=\sqrt S\,r(t)/(1+\sqrt S)\ge r(t)/(2M)$ and $r(t)/(2M)\le S$, both conclusions follow.

The recovery assertion concerns this family only. The negative assertions concern the specified integral oracle. They leave exact integrals, other law descriptions and sampling access outside their scope.

## Formal record

At `2c59026`, prefix `MinimaxTesting`, the [combined declaration](../../Statement/Precision.lean#L544) passed the [standard audit and both replays](../logs/precision-2c59026.log).

| Result | Declarations |
| --- | --- |
| Family and reply identity | [Realization.reveal_risk](../../Statement/Realization.lean), [Precision.reveal_eval](../../Statement/Precision.lean#L110) |
| Theorem 1 | [Precision.no_separation and Precision.obstruction](../../Statement/Precision.lean#L231), [Precision.randomized](../../Statement/Precision.lean#L442) |
| Theorem 2 | [Precision.needed and Precision.maximal](../../Statement/Precision.lean#L295), [Precision.boundary](../../Statement/Precision.lean#L498) |
| Theorem 3 | [Precision.relative_recovery](../../Statement/Precision.lean#L345), [Precision.recovery](../../Statement/Precision.lean#L407) |
