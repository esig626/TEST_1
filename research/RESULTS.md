# When does minimax identification succeed?

[Problem](BRIEF.md) · [Verification index](VERIFICATION.md) · [Primary sources](LITERATURE.md) · [Audits and reviews](BOARD.md)

**For either growth law, the optimal error tends to zero exactly when the single-observation score below tends to zero. It tends to one exactly when the score tends to one.** The score also tracks every intermediate limit and both probability exponents. The two sets of rates can be disconnected. Even when each has a single transition, those transitions can differ.

Fix one array of experiments before varying the growth law or the rate. For each $n\ge1$ and $M\ge2$, label $i$ supplies $n$ independent observations with law $R_i$. The laws and measurable space can change with the cell $(n,M)$. Write $r=r(n,M)$ for the [frozen minimax error](../Statement.lean#L28-L75) of a single randomized rule choosing one label, and $S=1-r$. There is no prior on the true label.

## A criterion from one observation

Use a dominating probability $\mu$, for instance the average of the laws. Write $f_i=dR_i/d\mu$, taking finite nonnegative versions. The essential input is the **joint** vector of all $M$ densities at the same observation. For real $d$ and $t\in\mathbb R^M$ form

$$
\Phi_d(t)=\int \exp\left(2\pi\mathrm i\sum_{i=1}^M t_i
\log\left(f_i(x)+\frac{1}{1+|d|}\right)\right)\,d\mu(x).
$$

Let $p=M+2$. For $w_i\ge0$, $\sum_i w_i=1$ and $u\in\mathbb R$, define

$$
h_{w,u}(y)=\chi(u-\|y\|_2^2)
\left(\sum_i(w_i e^{y_i})^p\right)^{1/p},
\qquad \chi(z)=\frac{b(z)}{b(z)+b(1-z)},
$$

where $b(z)=e^{-1/z}$ for $z>0$ and zero otherwise. Let $\widehat h(t)=\int_{\mathbb R^M}e^{-2\pi\mathrm i t\cdot y}h(y)\,dy$. The score is

$$
T(n,M)=1-\inf_{w}\inf_{d\in\mathbb R}\sup_{u\in\mathbb R}
\operatorname{Re}\int_{\mathbb R^M}\Phi_d(t)^n\widehat h_{w,u}(t)\,dt .
$$

Independence enters through the $n$th power. Fourier inversion adds the regularized log densities. The cutoff can then be removed and the regularization sent to zero. The resulting power norm is close enough to the maximum in the attained minimax dual to control both error and success. This argument handles zero weights, vanishing densities, coincident laws and singular laws. See [the transform and proof](manuscripts/fourier.md).

## What happens to the mixture converse?

Let $B$ be the [entire optimized Rényi bound](../Statement.lean#L85-L118). It uses a common mixture for all labels, with separate choices of order and direction and the prescribed infinite-divergence conventions. The [original theorem](manuscripts/mixture.md) and the [finite comparison](manuscripts/fourier.md) give, for $a=1-1/(M+2)$,

$$
1-\sqrt S\le B\le r,\qquad
1-\sqrt{1-B}\le T\le1-(1-B)^2,
$$

$$
ar\le T\le r,\qquad
1-\sqrt S+\tfrac14r\sqrt S\le T,\qquad
S\le 1-T\le 2S.
$$

These results compare the two optimized values. The transform retains information from the laws that is lost in the scalar $B$. Here is the distinction for the four tests. Exponent comparisons refer to **both** the lower and the upper limits of $-n^{-1}\log v_n$, with value $+\infty$ at $v_n=0$.

| Test | Full mixture $B$ | Single-observation score $T$ |
| --- | --- | --- |
| Finite lower bound | Passes the square-root test | Passes with the margin above |
| Error exponent | Exact on both grids | Exact on both grids |
| Success exponent | Can lose half on the exponential grid. Always zero on the linear grid | Exact on both grids |
| Rates of convergence to zero and one | Both sets exact, including boundaries | Both sets exact, including boundaries |

Indeed $r/2\le B,T\le r$. For success, $1-B$ can be as large as $\sqrt S$, whereas $1-T$ is within a factor of two of $S$. A factor of two changes the scaled logarithm by at most $\log(2)/n$ wherever the probabilities are positive. Uniform guessing gives $S\ge1/M$, which explains the linear result.

The [sharp obstruction](manuscripts/mixture-gap.md) uses two arrays with identical $1-B=1/\lceil\sqrt M\rceil$ at every cell. One has $1/M\le S\le2/M$. The other has $S=1/\lceil\sqrt M\rceil$. Thus the respective true success exponents on the exponential grid are $\gamma$ and $\gamma/2$ for every $\gamma>0$. Even the entire scalar table cannot distinguish them. This loss already occurs in the original benchmark.

## Rates and boundary behavior

For each $\gamma>0$ evaluate the score at $M=\lceil e^{n\gamma}\rceil$ or $M=\lceil n\gamma\rceil$, discarding any inadmissible initial indices. In either case $0\le r-T\le1/(M+2)\to0$. This proves the ordinary limit criterion at the beginning, including the equivalence of nonconvergence.

The [rate-set theorem](manuscripts/rate-sets.md) gives a countable description of the sets themselves. The rates selecting a given cell belong to the following intervals, with the right endpoint included.

$$
I_{\mathrm{exp}}(n,M)=\left(\frac{\log(M-1)}{n},\frac{\log M}{n}\right],\qquad
I_{\mathrm{lin}}(n,M)=\left(\frac{M-1}{n},\frac M n\right].
$$

For either grid $e$ and any real $x$, the set where optimal error tends to $x$ is exactly

$$
D_e(T,x)=(0,\infty)\cap
\bigcap_{k\ge1}\bigcup_{N\ge1}\bigcap_{n\ge N}
\bigcup_{\substack{M\ge2\\ |T(n,M)-x|\le1/k}} I_e(n,M).
$$

Use $x=0$ for reliability and $x=1$ for the strong converse. The half-open intervals pick exactly the cell given by the ceiling. The outer operations impose the limit test at every positive tolerance $1/k$.

**Which families of sets are possible?** Replace $T$ by an arbitrary table $q_e(n,M)\in[0,1]$ for each grid, holding the two tables fixed for all $x$. This describes exactly the attainable joint families of sets. For the reverse direction one array on the natural numbers has risk $q_e(n,M)(1-1/M)$ eventually along each fixed positive-rate path. Use linear prescriptions for smaller cells and exponential prescriptions for larger cells, separating the two at $n^2$. Every prescribed cell risk is in the attainable range. The starting index can depend on the rate. This result allows arbitrary **cell tables**, with the common intervals imposing compatibility between rates.

If the reliable region is an initial interval, its upper cut is its supremum. For a final interval of near-certain error the lower cut is its infimum. Empty and full regions have no interior transition. Test a finite positive cut itself by the same limit criterion. [Simultaneous realizations](manuscripts/boundaries.md) allow any two prescribed positive cuts $a_0\le b_0$, with error tending to zero below the lower cut, to one above the upper cut, and to any chosen value in $[0,1]$ between separated cuts. At each cut prescribe a sequence in $[0,1]$, using one sequence if the cuts coincide. The risk equals the prescribed sequence times $1-1/M$ eventually along that path. For separated cuts a lower endpoint tending to one can give an isolated point of near-certain error, and an upper endpoint tending to zero can give an isolated point of reliability, when the middle limit lies strictly between zero and one. This freedom holds independently on the two grids of the same array. There is no universal transition value or rule for including a boundary.

## Finite sample sizes

For each $0<\varepsilon<1$ the [finite tests](manuscripts/fourier.md) give the following conditions at fixed $n,M$. The last column measures the gap between score thresholds.

| Target | Sufficient | Necessary | Gap |
| --- | --- | --- | --- |
| $r\le\varepsilon$ | $T\le a\varepsilon$ | $T\le\varepsilon$ | $\varepsilon/(M+2)$ |
| $r\ge1-\varepsilon$ | $T\ge1-\varepsilon$ | $T\ge\max\{a(1-\varepsilon),1-2\varepsilon\}$ | $\min\{(1-\varepsilon)/(M+2),\varepsilon\}$ |

To include exact equality, let $T_k$ be the same transform with $p=k+2$ for integers $k\ge0$, and $a_k=1-1/(k+2)$. The inequalities $a_k r\le T_k\le r$ give $T_k\to r$ and

$$
r\le\varepsilon \iff \forall k,\ T_k\le\varepsilon,\qquad
r\ge 1-\varepsilon \iff \forall k,\ T_k\ge a_k(1-\varepsilon).
$$

These tests quantify over countably many orders. They do not give a finite numerical decision procedure at equality.

For fixed $M$ or either substitution above, form the set of valid $n$ meeting a target. It contains the sufficient set and is contained in the necessary set. The first qualifying sample size is its minimum when it is nonempty. A permanent guarantee uses the least valid $N$ such that every valid $n\ge N$ qualifies. Either set may be empty. The gaps compare score thresholds. We assume no monotonicity and give no bound on the spacing of sample indices.

## Size and precision

The analytical formula has $O(M)$ scalar terms, $M$ sign constraints and one normalization, $M+2$ optimization coordinates, one parameterized law integral and two Euclidean integrals of dimension $M$. This is constant in $n$ at fixed $M$, exponential in $n$ on the first grid and linear on the second. The continuum of frequencies matters. Counting a single parameterized integral does not give a finite query bound.

For an enclosure $|z-T|\le\delta$, put $y=\max(0,z-\delta)$. When $8M\delta\le y$, the square-root guarantee and both exponents survive, with $S\le1-y\le3S$. The test cannot accept a positive radius at zero risk. [Precision](manuscripts/precision.md) explains why even randomization cannot uniformly decide positivity at confidence above one half uniformly over all admissible fixed additive reply tables under the stated almost sure finite-dependence assumption. [Certificates](manuscripts/certificates.md) identifies the exact pairwise overlap test for zero and gives a separate deterministic approximation route. The [moment formula](manuscripts/moments.md) is another analytical route with much larger evaluation costs.

## How to evaluate the score at stated precision

The alternative to Fourier quadrature uses [pair sampling](manuscripts/sampling.md), [multiplicative weights](manuscripts/optimizer.md) and [finite random tapes](manuscripts/tapes.md). Set $\mu$ to the average law. The [pilot](manuscripts/screening.md) makes at most $M(M-1)$ separate overlap queries. It estimates each distinct pair overlap $\int\min(f_i,f_j)\,d\mu$ to absolute accuracy $2^{-b}$ with fixed replies $v/2^b$ for integers $0\le v\le 2^b$. If all estimates are at most $2\cdot2^{-b}$, return zero. Otherwise the algorithm uses fixed dyadic approximations to cumulative probabilities of events defined by the rounded density vector of **one** observation, at the [prescribed precision](manuscripts/execution.md) with exact endpoints. It tabulates sums of two integer exponents, samples conditionally and updates the weights. The proof counts calls to these integrals separately from the work of evaluating a call.

Let $L\ge1$ and $Q\ge440M^3$ be integers and take $K=2Ln(n+1)M(M+1)$. On the good event the active program completes with a rational $y$ of positive denominator satisfying

$$
0\le T-y\le\min\left\{\frac{110M^2r}{Q},\frac{220M^2T}{Q},\frac r{4M}\right\},
\quad 1-\sqrt S\le y\le r,\quad 1-y\le\tfrac94 S .
$$

The two choices of pilot precision give different finite guarantees.

* With a supplied integer $b_0\ge0$ guaranteeing that all overlaps vanish or one is at least $2^{-b_0}$, use $b=b_0+2$. The quiet branch then has zero risk. The displayed bounds hold on both branches.
* For arbitrary laws use $b=\ell(4M)+n^2+s$ with $\ell$ the positive integer bit length and $s\ge0$ an integer. On a quiet cell $r<2^{-n^2-s}$. Returning zero can fail the square-root guarantee there. If $2^{-s}\le\min(\varepsilon,1-\varepsilon)$, this cell satisfies the reliability target and fails the near-certain error target.

For fixed admissible replies and a fixed array, the cell laws admit a common realization with probability at least $1-1/(2L)$ of simultaneous success at every valid cell, counting rejection as failure. Almost surely the guarantees hold for all sufficiently large $n$ and every $M\ge2$. Both modes preserve the ordinary limits and both extended exponents for **all** positive rates on both grids on this eventual event. A quiet positive error has scaled negative logarithm at least $n\log 2$, so even replacement by zero there preserves these exponents. This is a probability guarantee. A returned value alone does not certify success.

For the active branch the [resource schedule](../Statement/ResourceSchedule.lean) includes preprocessing, queries, random bits, optimization, operand widths and storage. Its polynomial bounds use the numerical precision and confidence parameters. With the free pilot, the simultaneous choice of $K$ and $Q=440M^3+q$, the schedule is bounded by a polynomial in $n,M,s,L,q$. For the promised pilot charge $b_0$ in place of $s$. For fixed auxiliary inputs the upper bound becomes exponential in $n$ on the first grid and polynomial on the second. These can be very large budgets. The checked path charges and polynomial storage formula concern the stated arithmetic model. Actual machine runtime, allocator behavior and evaluation of arbitrary measure integrals are outside it.

Two separate lower bounds explain the role of access and randomization. In the [exact scalar model](manuscripts/exact-queries.md) with hidden atom masses, no fixed finite deterministic budget uniformly meets the square-root guarantee even at $n=M=2$. The [fine-accuracy obstruction](manuscripts/query-cost.md) rules out deterministic polynomial budgets in its exact scalar oracle model at absolute error $1/(4M)$ for either $r$ or $T$ on either grid. It leaves open coarser deterministic accuracy with a given positive scale.

## Formal evidence

The [index](VERIFICATION.md) gives the commands, first and repeat runs and axiom reports. The links below identify the checked joint declarations in the `MinimaxTesting` namespace. Each paper maps its individual results to the contributing lemmas.

| Section or cited result | Lean declaration | Source |
| --- | --- | --- |
| Original mixture guarantee and attained dual | [mixtureProof](../Statement/Formal.lean) | `a0bfb55` |
| Transform, finite comparisons, rate and exponent tests, sample sets and enclosures | [FourierTests.synthesis](../Statement/Synthesis.lean) | `01d1a31` |
| Success loss, indistinguishable tables and linear success floor | [Gap.recovery](../Statement/GapRecovery.lean) | `722fa9d` |
| Simultaneous cuts and boundaries | [rateAndOracle](../Statement/RateAndOracle.lean) | `4a2bb88` |
| Additive oracle obstruction | [Precision.results](../Statement/Precision.lean) | `2c59026` |
| Pairwise detection and deterministic certificates | [Experiment.certified](../Statement/Certified.lean) | `119f6cb` |
| Moment comparison and attainable cell errors | [Transfer.comparison](../Statement/Exponents.lean), [Realization.realize_rates](../Statement/Realization.lean) | `9b2858b` |
| All limit sets and their realization, exact sample tests | [classification](../Statement/Classification.lean), `Regions` and [Experiment.OrderClaims](../Statement/Execution.lean) | `c81c698` |
| Exact scalar and fine-accuracy obstructions | [rateAndOracle](../Statement/RateAndOracle.lean), [costObstruction](../Statement/CostObstruction.lean) | `4a2bb88`, `e6d5475` |
| Pair proposal, optimization and tape laws | [streaming](../Statement/Streaming.lean), [computation](../Statement/Computation.lean) | `e6d5475`, `4639118` |
| Active path, schedule, pilot and simultaneous event | [classification](../Statement/Classification.lean) including [resolution](../Statement/Resolution.lean) and [execution](../Statement/Execution.lean) | `c81c698` |
