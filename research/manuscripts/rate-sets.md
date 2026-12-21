# Which growth rates allow reliable identification?

## Abstract

A growth rate selects one experiment at each sample size. We characterize every set of rates on which minimax error has a specified limit, including zero and one. For a given array of experiments, one table of scores from single observations determines all the sets by countable unions and intersections of explicit intervals. Conversely, **any two tables of numbers in $[0,1]$**, one for exponential growth and one for linear growth, give sets realized together by a single array on the natural numbers. This allows separate transitions, isolated boundary points and failure of convergence. At a fixed sample size, varying the order in the same score gives exact tests for both closed error thresholds. These tests involve countably many inequalities.

## Experiments and growth laws

Fix a whole array of experiments, one for each pair of integers $n\ge1$, $M\ge2$. In a cell $(n,M)$ a fixed unknown label $i$ generates $n$ independent observations with law $R_i$. A single measurable randomized rule assigns nonnegative weights summing to one at every sample and outputs one label. Write

$$
r(n,M)=\inf_K\max_i\sum_{j\ne i}\mathbb E_{R_i^{\otimes n}} K(j\mid X^n),
\qquad S(n,M)=1-r(n,M).
$$

This is the [original minimax error](../../Statement.lean#L28-L75). There is no prior. The laws in a cell can coincide or be mutually singular. Both the measurable space and the laws can change from cell to cell. Varying the rate or growth law only changes which cells we read.

For $g\in\{E,L\}$ and $\gamma>0$ write

$$
m_{E,\gamma}(n)=\lceil\exp(n\gamma)\rceil,\qquad
m_{L,\gamma}(n)=\lceil n\gamma\rceil .
$$

Every positive integer $n$ is valid for $E$. For $L$ retain precisely $n>1/\gamma$, since $n\gamma=1$ gives just one label. Both label counts tend to infinity. The linear rate still determines the selected cells even though $\log m_{L,\gamma}(n)/n\to0$ for every $\gamma$.

## A score from the sampling laws

Work first at fixed $n,M$. Choose any dominating probability $\mu$, for instance $M^{-1}\sum_iR_i$. Take finite nonnegative versions $f_i=dR_i/d\mu$. Evaluate every coordinate at the **same observation**. For $d\in\mathbb R$ and $t\in\mathbb R^M$ put

$$
Z_d(x)=\left(\log\left(f_i(x)+(1+|d|)^{-1}\right)\right)_i,\qquad
\Phi_d(t)=\int \exp(2\pi\mathrm i\,t\cdot Z_d(x))\,d\mu(x).
$$

For integers $k\ge0$ use $p=k+2$ and $a_k=1-1/p$. The [Fourier criterion](fourier.md) uses $k=M$. Here we also vary $k$ while keeping the experiment fixed. Set $b(s)=\exp(-1/s)$ for $s>0$ and $b(s)=0$ otherwise, and $\chi(s)=b(s)/(b(s)+b(1-s))$. For $w$ in the closed probability simplex $\Delta_M$ and $u\in\mathbb R$ let

$$
h_{p,w,u}(y)=\chi(u-\|y\|_2^2)
   \left(\sum_{i=1}^M(w_i e^{y_i})^p\right)^{1/p},
\qquad
\widehat h(t)=\int_{\mathbb R^M}e^{-2\pi\mathrm i\,t\cdot y}h(y)\,dy .
$$

Our score is

$$
T_k(n,M)=1-\inf_{w\in\Delta_M}\inf_{d\in\mathbb R}
   \sup_{u\in\mathbb R}\operatorname{Re}
   \int_{\mathbb R^M}\Phi_d(t)^n\widehat h_{p,w,u}(t)\,dt .
$$

The $n$th power accounts for independence. The only integral against the sampling model is $\Phi_d(t)$.

## Theorem 1. Exact tests at a fixed sample size

For every admissible cell, every dominating probability and every $k\ge0$,

$$
a_k r\le T_k\le r,\qquad
S\le1-T_k\le\min\{S^{a_k},M^{1/p}S\}.
$$

Thus $0\le r-T_k\le r/(k+2)$ and $\lim_{k\to\infty}T_k=\sup_{k\ge0}T_k=r$. For every real $\varepsilon$, including equality at either threshold,

$$
\begin{aligned}
r(n,M)\le\varepsilon
 &\iff \forall k\ge0,\quad T_k(n,M)\le\varepsilon,\\
r(n,M)\ge1-\varepsilon
 &\iff \forall k\ge0,\quad T_k(n,M)\ge a_k(1-\varepsilon).
\end{aligned}
$$

In the second test the factor $a_k$ allows for the gap between $T_k$ and $r$ at each order. It tends to one.

**Proof.** The kernel $h_{p,w,u}$ is smooth with compact support. At least one weight is positive, so the quantity under the root stays positive for finite $y$. Fourier inversion, Fubini and independence turn the frequency integral into the expectation of $h_{p,w,u}(\sum_j Z_d(X_j))$ under $\mu^{\otimes n}$. The Fourier transform has integrable modulus. The cutoff is between zero and one and tends pointwise to one as $u\to\infty$. The uncut norm is dominated by the sum of the weighted products of the perturbed densities, integrable even with perturbation one. Hence dominated convergence gives the supremum in $u$. Each product increases with the perturbation, which tends to zero as $d\to\infty$. A second dominated convergence argument gives the infimum in $d$. This proves the identity

$$
1-T_k=\inf_{w\in\Delta_M}\int\|z\|_p\,d\mu^{\otimes n},
\qquad z_i=w_i\prod_{j=1}^n f_i(X_j).
$$

By the [attained minimax dual](mixture.md), replacing the norm by the maximum gives $S$. For nonnegative $z$,

$$
\|z\|_\infty\le\|z\|_p\le
 \min\{M^{1/p}\|z\|_\infty,\ \|z\|_\infty^{a_k}\|z\|_1^{1/p}\}.
$$

Integrate the lower bound for every weight. Apply both upper bounds at a weight minimizing the integrated maximum, using Hölder and $\int\|z\|_1=1$. This proves the success inequalities. Weighted arithmetic and geometric means give $S^{a_k}\le a_k S+1/p=1-a_k r$. The resulting squeeze proves convergence and identifies the supremum. Each risk threshold implies all its score inequalities by the finite bounds. Taking $k\to\infty$ proves both converses.

### Sample sizes and the gap at one order

Put $T(n,M)=T_M(n,M)$ and $a_M=1-1/(M+2)$. For $0<\varepsilon<1$ the [single-order tests](fourier.md) are

| Target | Sufficient | Necessary | Difference in score thresholds |
| --- | --- | --- | --- |
| $r\le\varepsilon$ | $T\le a_M\varepsilon$ | $T\le\varepsilon$ | $\varepsilon/(M+2)$ |
| $r\ge1-\varepsilon$ | $T\ge1-\varepsilon$ | $T\ge\max\{a_M(1-\varepsilon),1-2\varepsilon\}$ | $\min\{(1-\varepsilon)/(M+2),\varepsilon\}$ |

Indeed $M^{1/(M+2)}\le2$, giving $1-T\le2S$ for the extra necessary condition. The gaps measure uncertainty in a score at the same cell. They give no separation bound in sample indices.

For a sequence $m$ of label counts let $V_m=\{n\ge1:m(n)\ge2\}$. The two exact sets of qualifying sample sizes are

$$
\begin{aligned}
A_m(\varepsilon)&=\{n\in V_m:\ \forall k\ge0,\ T_k(n,m(n))\le\varepsilon\},\\
C_m(\varepsilon)&=\{n\in V_m:\ \forall k\ge0,\ T_k(n,m(n))\ge a_k(1-\varepsilon)\}.
\end{aligned}
$$

Use the following substitutions throughout, including in the one-order tests.

| Choice | $m(n)$ | Valid $n$ | $1-a_{m(n)}$ |
| --- | --- | --- | --- |
| Fixed label count | $M$ | $n\ge1$ | $1/(M+2)$ |
| Exponential | $\lceil\exp(n\gamma)\rceil$ | $n\ge1$ | $1/(\lceil\exp(n\gamma)\rceil+2)$ |
| Linear | $\lceil n\gamma\rceil$ | $n>1/\gamma$ | $1/(\lceil n\gamma\rceil+2)$ |

For either exact set $A$, its minimum is the first qualifying size if it exists. A guarantee for every subsequent valid size starts at the minimum of

$$
P_m(A)=\{N\in V_m:\ \forall n\in V_m,\ n\ge N\Rightarrow n\in A\}
$$

when this set is nonempty. An empty $A$ gives no qualifying size. Even a nonempty $A$ may have no permanent start. For each target the sufficient set lies inside the exact set, which lies inside the necessary set. The same inclusions hold after applying $P_m$, by its definition. An empty necessary set rules the target out. An empty sufficient set alone leaves the question open.

## Theorem 2. Every limit set for a given array

The rates selecting cell $(n,M)$ are exactly

$$
I_E(n,M)=\left(\frac{\log(M-1)}n,\frac{\log M}n\right],
\qquad
I_L(n,M)=\left(\frac{M-1}n,\frac Mn\right].
$$

For a real table $q(n,M)$ and any real target $x$ define

$$
D_g(q,x)=(0,\infty)\cap
 \bigcap_{j\ge1}\ \bigcup_{N\ge1}\ \bigcap_{n\ge N}
 \ \bigcup_{\substack{M\ge2\\ |q(n,M)-x|\le 1/j}} I_g(n,M).
$$

All indices of the set operations are integers. At tolerance $1/j$, keep the intervals in each row where the score is within tolerance. A rate must belong to the retained intervals on **every sufficiently late row**, with a possibly different starting row for each $j$.

For the single table $T$ defined by the sampling laws,

$$
\{\gamma>0:r(n,m_{g,\gamma}(n))\to x\}=D_g(T,x)
\qquad (g=E,L,\quad x\in\mathbb R).
$$

In particular the reliable rates are $D_g(T,0)$ and the strong-converse rates are $D_g(T,1)$. For $0<x<1$ this gives the rates with intermediate limiting error. Targets outside $[0,1]$ give empty sets. Rates in none of the limit sets are precisely those with no limit.

**Proof.** The ceiling is $M$ exactly when its argument lies in $(M-1,M]$. Taking the preimage gives the stated intervals. A lower endpoint produces $M-1$ and an upper endpoint produces $M$. The first exponential interval is $(0,\log(2)/n]$. The first linear interval is $(1/n,2/n]$, leaving $(0,1/n]$ inadmissible on that row.

At a fixed positive rate, after any invalid prefix the interval containing it is unique in each row. Therefore convergence of $q(n,m_{g,\gamma}(n))$ to $x$ implies membership in $D_g(q,x)$ by applying convergence separately at each tolerance. Conversely, for any $\eta>0$ choose $j$ with $1/j<\eta$. The corresponding tail gives strict error below $\eta$. Finally Theorem 1 gives $0\le r-T\le1/(M+2)$, which tends to zero on either path. This proves the criterion for the actual risk.

## Theorem 3. A simultaneous converse for both grids

Suppose sets $D(g,x)$ of positive rates are specified for both growth laws and all real $x$. The following conditions are equivalent.

1. They are exactly the limit sets of one array of admissible experiments on arbitrary measurable spaces.
2. There are two tables $q_E,q_L$ with entries in $[0,1]$ such that $D(g,x)=D_g(q_g,x)$ for every $g,x$.
3. They are exactly the limit sets of one array on the natural numbers.

Each table is shared by **all** targets and rates on its grid. The entries can be chosen independently by integer cell. Within a row, every rate in the same interval must read the same entry.

More precisely, for every pair of tables in condition 2 there exists one array such that for every $g$ and every fixed $\gamma>0$, writing $m=m_{g,\gamma}$, eventually

$$
r(n,m(n))=q_g(n,m(n))\left(1-\frac1{m(n)}\right).
$$

The starting index may depend on $g,\gamma$. The two tables may even disagree at every cell. The assertion concerns all path limits and does not require matching an input array’s finite risks.

**Proof.** For necessity, Theorem 2 supplies the same bounded table $T$ for both grids. Set any invalid entries to zero. For sufficiency, in each admissible cell choose

$$
v=\begin{cases}
q_E(n,M)&M>n^2,\\
q_L(n,M)&M\le n^2.
\end{cases}
$$

Under label $i\in\{1,\ldots,M\}$ let an observation be blank (symbol zero) with probability $v^{1/n}$ and otherwise equal $i$. The all-blank tuple has probability $v$ under every label. On that tuple at least one label receives decision weight at most $1/M$, forcing worst-case error at least $v(1-1/M)$. Uniform guessing there and reading a nonblank symbol whenever possible attain this bound. Extend the rule arbitrarily to inconsistent samples. This [one-cell construction](moments.md) includes $v=0$ and $v=1$.

For $n\ge\gamma$, $\lceil n\gamma\rceil\le n^2$. For fixed $\gamma>0$, $n^2/\exp(n\gamma)\to0$, so eventually $\lceil\exp(n\gamma)\rceil>n^2$. Thus the prescription is eventually the correct one on each path even though the two grids can visit the same cell at finite times. The factor $1-1/m(n)$ tends to one and is eventually positive. Multiplication and division transfer each real limit in both directions and preserve failure of convergence. The interval criterion for $q_g$ now proves condition 3, which implies condition 1.

### Transitions and their endpoints

Whenever the reliable set is a nonempty proper initial interval, its critical rate is its supremum. For a nonempty proper final strong-converse interval use its infimum. Apply Theorem 2 at the cut itself to test membership. Empty and full sets have no transition inside $(0,\infty)$. Neither set has to be an interval.

The [finite-cut theorem](boundaries.md) makes these possibilities explicit. In each regime independently, choose finitely many positive cuts. Assign a sequence in $[0,1]$ to each cut and each open interval they determine. One array follows those sequences up to the same eventual factor $1-1/m(n)$. To see the mechanism, compare $M$ in each row with the rounded sizes at the cuts on that grid. Distinct rates eventually give strictly ordered sizes, while equal rates tie on every row. Finitely many comparisons therefore select the correct sequence eventually at any fixed rate. Apply Theorem 3 to the resulting tables.

For example, choose $0<a\le b$ and $0<c<1$ on either grid. Prescribe zero below $a$, $c$ strictly between the cuts and one above $b$. At $a,b$ use arbitrary sequences $u_n,v_n$, requiring the same sequence when $a=b$. Each cut belongs to the reliable set exactly if its sequence tends to zero, and to the strong-converse set exactly if it tends to one. A sequence with an intermediate limit or with alternating zeros and ones puts that cut in neither set. Hence initial and final intervals can have equal or distinct thresholds. When $a<b$, taking $u_n=1$ and $v_n=0$ instead adds an isolated point to each set. A constant intermediate prescription everywhere makes both sets empty. Alternating zeros and ones everywhere gives nonconvergence at every positive rate.

## What information and computation are required?

**Comparison with the full mixture.** Write $B$ for the [optimized Rényi mixture](../../Statement.lean#L85-L118), with a common mixture of product laws, zero weights allowed and order and direction optimized separately per label, including the stated infinite-divergence conventions. The order $p$ above belongs to the power norm. The [finite comparisons](fourier.md) give

$$
1-\sqrt S\le B\le r,\qquad 1-\sqrt S\le T\le r,\qquad
1-\sqrt{1-B}\le T\le1-(1-B)^2 .
$$

Both scores preserve the zero and one limit sets, including every boundary point, by the first two comparisons.

For a probability sequence $v$ put $d_n(v)=-n^{-1}\log v_n$, with $-\log0=+\infty$. On either grid, $d_n(B),d_n(T),d_n(r)$ have equal lower limits and equal upper limits. Indeed $r/2\le B,T\le r$, so zeros agree and the scaled logarithms otherwise differ by at most $\log(2)/n$ from that of $r$. The same argument applies to success for $T$ since $S\le1-T\le2S$. For linear growth, uniform guessing gives $S\ge1/M$ so all three success exponents are zero. For exponential growth, [two arrays with the same entire table of $B$](mixture-gap.md) have true success exponents $\gamma$ and $\gamma/2$, while $1-B$ gives $\gamma/2$ on both. The joint density information in $\Phi_d$ goes beyond these scalar values.

**Formula size.** Per order there is one parameterized single-observation integral and two Euclidean integrals of dimension $M$. The two dot products, squared norm, power sum and simplex normalization each have $M$ terms. There are $M$ weight coordinates with $M$ sign constraints and one normalization, and two real scalar optimizations. At fixed $M$ this description has size independent of $n$, counting powers as single expressions. Its $O(M)$ size becomes $O(e^{n\gamma})$ or $O(n\gamma+1)$ on the respective grids. Each interval adds two endpoints. For the inverse construction, given an exact table lookup and root operation, a cell uses one comparison with $n^2$ and one root to specify the common probability, with two possible symbols per law. Listing the laws takes $O(M)$ entries, exponential or linear in $n$ on the respective grids. The theorem assumes no computability of the tables.

**Precision.** Choosing $k+2\ge1/\eta$ for $\eta>0$ makes the analytical order gap at most $\eta$. This leaves the cost of preparing densities, computing $\Phi_d$ over frequencies, integration and optimization unresolved by the order estimate. For the particular score $T$, the [certified enclosure rule](fourier.md) uses $|z-T|\le\delta$ and $y=\max(0,z-\delta)$. If $8M\delta\le y$, then $1-\sqrt S\le y\le r$ and $S\le1-y\le3S$. Eventual certification preserves both lower and upper exponents and both endpoint tests. A positive radius cannot pass at zero risk. See [one-observation sampling](sampling.md), [finite tapes](tapes.md) and [simultaneous screening](screening.md) for separate numerical results under specified access and confidence assumptions.

**Equality.** Theorem 1 fixes a finite sample size while quantifying over an unbounded integer order. A failed inequality witnesses failure of the corresponding test. The proof supplies no finite stopping rule for confirming the entire collection at equality. Theorem 2 also requires unbounded rows. Neither criterion supplies a finite worst-case query, bit or memory bound for exact membership on either grid.

There is a precise restriction for [additive oracle access](precision.md). In the blank-symbol family with blank probability $s\in(0,1)$, fix a threshold $(1-1/M)s^n$. Allow queries for expectations under the one-observation mean law of real functions of the observation and its entire normalized likelihood vector, each with a requested positive tolerance. A deterministic decision depending on finitely many replies at the exact table for $s$ cannot decide either closed comparison with that threshold correctly for every interior blank probability and every admissible real reply table. The exact query values are affine in the blank probability, so nearby values on either side can reuse those finitely many replies. This obstruction is specific to the stated access and correctness requirements.

## Relation to earlier results

At fixed weights, the integrated power norm is the mean posterior norm under the corresponding mixture, by homogeneity. [Routtenberg and Tabrikian, (21) and (27)–(28)](https://arxiv.org/pdf/1005.2880v1#page=6) give the Bayesian error bound and its limit at the maximum a posteriori decision, with a parameter conjugate to the norm order. [Sason and Verdú, (165) and Theorem 11](https://arxiv.org/pdf/1701.01974v5#page=21) give conditional entropy comparisons at fixed prior. Theorem 1 uses the attained minimax dual to control the optimized error at each order. For the inversion step, [Eberlein, Glau and Papapantoleon, Remarks 3.1 and 3.3 and Theorem 3.2](https://arxiv.org/pdf/0809.3405v4#page=11) give a related expectation formula with Fourier integrability on the test function.

The all-blank lower bound in Theorem 3 is the complete-erasure case of the counting argument of [Polyanskiy, Poor and Verdú, Theorem 38, (188)–(191) and footnote 11, p. 2323](https://www.mit.edu/~medard/Itpaperaward/Channel%20Coding%20Rate.pdf#page=17). Uniform guessing equalizes the errors there. [Verdú and Han, §V, Theorem 7, p. 1153](https://web.mit.edu/6.441/www/reading/IT-V40-N4.pdf#page=7) characterize the strong converse for a channel via suprema of information rates over input processes. Here each label count at a given sample size may supply an unrelated experiment. The interval criterion keeps those choices explicit.

## Formal record

Names below have prefix `MinimaxTesting`. At `c81c698` the [joint theorem `classification`](../../Statement/Classification.lean#L13-L34) includes `Regions` and, through [`Components`](../../Statement/Resolution.lean#L15-L19), [`Experiment.OrderClaims`](../../Statement/Execution.lean#L22-L32). The [verification log](../logs/classification-c81c698.log) records only `propext`, `Classical.choice` and `Quot.sound` in the axiom audit, acceptance by Lean, replay of 55,477 declarations by Lean4Lean and exit status zero. The [attempt record](../attempts/W13_ratepaper_01.md) gives reproduction commands.

| Result | Revision | Lean declarations |
| --- | --- | --- |
| Theorem 1, transform and comparison | `c81c698` | [Experiment.orderScore and orderConverse](../../Statement/OrderFourier.lean#L17-L21), [orderScore_eq and orderConverse_eq](../../Statement/OrderFourier.lean#L112-L152), [Experiment.powerConverse_bounds](../../Statement/PowerFinite.lean#L65), [Experiment.order_bounds and order_tests](../../Statement/OrderTests.lean#L19-L53) |
| Theorem 2, intervals and all real limits | `c81c698` | [Realization.in_cell and in_region](../../Statement/RateIntervals.lean#L11-L40), [Realization.criterion and of_cells](../../Statement/RegionFamily.lean#L15-L55) |
| Theorem 3, realization and equivalence | `c81c698` | [Realization.reveal_risk](../../Statement/Realization.lean#L75), [Realization.grid_inverse](../../Statement/GridInverse.lean#L32-L37), [Realization.attained_iff](../../Statement/RegionFamily.lean#L57) |
| Finite cuts and boundaries | [`4a2bb88`](../logs/clean-rate-oracle-4a2bb88.log) | [rateAndOracle, first conjunct](../../Statement/RateAndOracle.lean#L12-L31), [Realization.prescribe_regions and boundary](../../Statement/Boundary.lean#L78-L126) |
| Dual and full mixture | [`a0bfb55`](../logs/f1-a0bfb55.log) | [mixtureProof](../../Statement/Formal.lean#L13) |
| Single order, sample sets, exponents and enclosures | [`01d1a31`](../logs/synthesis-01d1a31.log) | [FourierTests.synthesis](../../Statement/Synthesis.lean#L17), [Experiment.explicitFourierConverse_eq](../../Statement/PowerExplicit.lean#L129), [FourierTests.cell_tests, all_limits and sample_sets](../../Statement/FourierTests.lean#L54-L137), [FourierTests.enclosure_stop and precision_limits](../../Statement/ScorePrecision.lean#L32-L56) |
| Exponential success gap and linear success | [`722fa9d`](../logs/gap-722fa9d.log) | [Gap.recovery](../../Statement/GapRecovery.lean#L84), [Gap.sharp_gap](../../Statement/GapRates.lean#L126), [Gap.linear_success](../../Statement/GapRecovery.lean#L77) |
| Additive oracle at interior thresholds | [`2c59026`](../logs/precision-2c59026.log) | [Precision.results](../../Statement/Precision.lean#L544), [Precision.boundary](../../Statement/Precision.lean#L498) |
