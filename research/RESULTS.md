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

If the reliable region is an initial interval, its upper cut is its supremum. For a final interval of near-certain error the lower cut is its infimum. Empty and full regions have no interior transition. Test a finite positive cut itself by the same limit criterion. [Simultaneous realizations](manuscripts/boundaries.md) allow any two positive cuts $a_0\le b_0$, any prescribed intermediate limiting error between separated cuts and arbitrary boundary sequences, with a single prescription at a shared cut. This freedom holds independently on the two grids of the same array. There is no universal transition value or rule for including a boundary.

## Finite sample sizes

For each $0<\varepsilon<1$ the [finite tests](manuscripts/fourier.md) give the following conditions at fixed $n,M$. The last column measures the gap between score thresholds.

| Target | Sufficient | Necessary | Gap |
| --- | --- | --- | --- |
| $r\le\varepsilon$ | $T\le a\varepsilon$ | $T\le\varepsilon$ | $\varepsilon/(M+2)$ |
| $r\ge1-\varepsilon$ | $T\ge1-\varepsilon$ | $T\ge\max\{a(1-\varepsilon),1-2\varepsilon\}$ | $\min\{(1-\varepsilon)/(M+2),\varepsilon\}$ |

For fixed $M$ or either substitution above, form the set of valid $n$ meeting a target. It contains the sufficient set and is contained in the necessary set. The first qualifying sample size is its minimum when it is nonempty. A permanent guarantee uses the least valid $N$ such that every valid $n\ge N$ qualifies. Either set may be empty. No monotonicity or bound on the distance between sample indices follows from the score gaps.

## Size and precision

The analytical formula has $O(M)$ scalar terms, $M$ sign constraints and one normalization, $M+2$ optimization coordinates, one parameterized law integral and two Euclidean integrals of dimension $M$. This is constant in $n$ at fixed $M$, exponential in $n$ on the first grid and linear on the second. The continuum of frequencies matters. Counting a single parameterized integral does not give a finite query bound.

For an enclosure $|z-T|\le\delta$, put $y=\max(0,z-\delta)$. When $8M\delta\le y$, the square-root guarantee and both exponents survive, with $S\le1-y\le3S$. The test cannot accept a positive radius at zero risk. [Precision](manuscripts/precision.md) explains why even randomization cannot uniformly decide positivity at confidence above one half with almost surely finite dependence on the specified additive oracle. [Certificates](manuscripts/certificates.md) identifies the exact pairwise overlap test for zero and gives a separate deterministic approximation route. The [moment formula](manuscripts/moments.md) is another analytical route with much larger evaluation costs.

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
