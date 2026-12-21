# A17. Interim review of the mathematical and computational requirements

[Shared board](../BOARD.md) · [Research brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A17_scope_01 / A17 |
| Agent and date claimed | scope, 2026-12-21 |
| Starting revision | fd21e305cd4c3eaab552abb91974be5964a8a1640251c62748d2b6d7c67c7b96 |
| Exact question and method | Compare the verified and in-progress results with the full brief, independently test for missing mathematical implications and computational gaps, and recommend concrete next work. |
| Dependencies and their verification status | Verified articles W1–9, I8–17 and T13–29 in progress. |

## Interim verdict

**Keep the question open.** [W4](../manuscripts/fourier.md) and [W3](../manuscripts/mixture-gap.md) settle the mathematical comparisons and their scope. The weakest link in the proposed practical result is a verified polynomial computation of an output from a specified, succinct law input. A bound on the number of random bits alone cannot establish this. There is also a difference between a deterministic inequality, a correct output with stated confidence and an output one can certify from its value. None of the negative results excludes the current randomized approach under its stated access model.

I inspected the statements, entries in the replay logs, manuscripts and attempts. The starting assignment's “verified articles W1–9” means that the underlying results passed replay within the types listed below. At the time of review the board has W1–5 validated and W6–9 accepted by referees with clean repeats still to record. The [cost obstruction log](../logs/cost-obstruction-e6d5475.log) became available during review. This report neither runs Lean nor grants manuscript validation.

## Attempt history and claims

| ID | Date, scope and outcome | Label |
| --- | --- | --- |
| A17-M | 2026-12-21. Reconstructed the four comparisons from F1, W3 and W4. The exact mathematical score suffices. The scalar mixture alone fails the exponential success test. | proved within the replayed statements below |
| A17-N | Checked finite inversions and challenged exact threshold and sample-size conclusions. A single fixed-order score can leave genuine ambiguity. Countably many one-letter tests recover both closed predicates. | sketch for extensions, W4 enclosures proved |
| A17-C | Reviewed T13–26 at `4639118` and the scopes of T27–29. A polynomial schedule is plausible, with specific missing links below. | sketch |
| A17-S | Derived a screen using bounded precision for tests 2–4. Test 1 fails on screened positive cells. | sketch |
| A17-D | Replaced the sampling stage by simultaneous convolution of all M exponents. Cost is polynomial for fixed M and excessive as M grows. | sketch |

The results beyond the recorded Lean statements require separate review and verification. I use [the fixed formulation](../../Statement.lean) for every cell. Fix the full array before choosing any rate, with arbitrary spaces and laws, and ignore invalid initial indices. Let $r=e_n^\star$, $S=1-r$, $B$ the entire optimized mixture bound, $T$ the [explicit Fourier score](../../Statement/PowerExplicit.lean), $p=M+2$ and $a=1-1/p$. No restriction on the mixture simplex or on the separate per-label orders and directions enters these comparisons.

## A17-M. Mathematical and analytical scope

Fourier inversion is applied only to compactly supported smooth kernels. At least one weight is positive, so the norm of the weighted exponentials stays positive even on simplex faces. The cutoff is bounded by one and tends pointwise to one along integer radii. A positive density perturbation tending to zero and the dominating integrable sum at perturbation one handle vanishing likelihoods. This recovers the integrated power norm for comparison. The defining transform uses a single-observation joint likelihood characteristic function raised to the nth power. Its two other integrations have dimension M each. There is no dependence on product-law integrals as inputs.

For each weight, the p-norm lies above the maximum and below both $M^{1/p}$ times the maximum and the maximum to power $a$ times the sum to power $1/p$. Hölder and the unit integrated sum give the upper bounds at a dual minimizer. The lower bound holds at every weight. Thus $S\le 1-T\le\min(S^a,M^{1/p}S)$ and $ar\le T\le r$. F1 separately gives $1-\sqrt S\le B\le r$. In particular $aB\le T\le 1-(1-B)^2$. This comparison allows a gain over the benchmark. Indeed when two groups of experiments give identical scalar tables and different success exponents, an expression always below B cannot fix the loss. In the other direction, all coincident labels have $B=r=1-1/M$ by the forward constraints as the order increases, whereas $T=1-M^{-a}<B$. These two observations about ordering are deductions, not new replayed claims.

| Test | Full mixture | Fourier score and numerical scope |
| --- | --- | --- |
| Finite | $B\in[1-\sqrt S,r]$ for every legal cell. | Same interval for T. A certified lower endpoint within $r/(4M)$ of T suffices by W4. |
| Error exponents | On each of the exponential and linear grids both lower and upper limits agree with those for r. | Same on both grids. Positive errors differ by a factor at most two, and zeros coincide. Thus the extended logarithmic convention matters on arbitrary subsequences. |
| Success exponents | Exponential growth allows $\gamma/2$ versus $\gamma$ for every $\gamma>0$ in one fixed array. On the linear grid both limits vanish. | On exponential growth both limits agree with S by $1-T\le 2S$. On linear growth both vanish by $S\ge1/M$. The factor three for approved endpoints works on both paths. |
| Reliable and strong sets | Separately on each grid both sets, including every boundary point, agree with those of r. | T preserves **all** real limits because $0\le r-T\le1/(M+2)$. Neither grid requires an interval assumption. |

The exact rate set for limit $x$ can be written as
$$\bigcap_{k\ge1}\bigcup_{N\ge1}\bigcap_{n\ge N}\ \bigcup_{M\ge2:\,|T(n,M)-x|\le1/k} I(n,M).$$
Here $I=((M-1)/n,M/n]$ for linear growth and $I=(\log(M-1)/n,\log M/n]$ for exponential growth, restricted to positive rates. This is the elementary ceiling expansion of [W4, Theorem 2](../manuscripts/fourier.md), also in [E1](E1_coord_01.md) and [L1](L1_coord_01.md). Use $x=0,1$ separately. No finite rate search can follow purely from unrestricted array quantifiers. A reliable initial interval has its cut at its supremum and a strong final interval at its infimum. The same test decides inclusion of either cut. Empty and full sets have no interior cut. W4 and [W7](../manuscripts/boundaries.md) give countable prescriptions, coincident and separated cuts, isolated exceptions and oscillation. They do not assert arbitrary uncountable assignments. The expansion and the language of interval boundaries are elementary consequences outside the literal joint Lean types.

## A17-N. Finite tests, equality and index gaps

W4 gives separate sufficient and necessary tests as requested in [section 3](../BRIEF.md#3-derive-finite-sample-complexity). Their widths in T are $\varepsilon/(M+2)$ and $\min((1-\varepsilon)/(M+2),\varepsilon)$. The sharper interpolation immediately gives
$$
 T\le1-(1-\varepsilon)^a\ \Longrightarrow\ r\le\varepsilon\ \Longrightarrow\ T\le\varepsilon,
 \qquad
 T\ge1-\varepsilon\ \Longrightarrow\ r\ge1-\varepsilon\ \Longrightarrow\ T\ge1-\varepsilon^a .
$$
Each implication uses weak inequalities and monotonicity, with $0<\varepsilon<1$. At $\varepsilon\ge1-1/M$ the first target is automatic. For $\varepsilon<1/M$ the second target is impossible. Equality at $1/M$ in the second target requires maximal risk. Use fixed M first and then either grid. For a set of valid indices A use $\min A$ if nonempty and $+\infty$ otherwise. Apply the same convention to the subset whose every later valid index also belongs to A. The first and permanent indices for the necessary tests are lower bounds on the actual indices, and those for the sufficient tests are upper bounds. A nonempty set can have empty permanent subset.

**A stress test on index gaps.** In each cell use blank or private-symbol laws with one-draw blank probability $t^{1/n}$, where $t=1/[2(1-1/M)]$. Then $r=t(1-1/M)=1/2$. The integrated norm equals $1-t+t\|w\|_p$ because all nonblank samples identify the label. Its minimum is at uniform weights. Hence $T=t(1-M^{-a})$. Strict concavity at the tangent to $s^a$ at one gives $a/2<T$, and $M^{-a}>1/M$ gives $T<1/2$. At $\varepsilon=1/2$ every valid sample size meets both targets while **both W4 sufficient sets are empty**, on both grids. The index separation can therefore be infinite despite shrinking score gaps.

**A single T cannot decide exact membership.** At $n=1,M=2$, use a symmetric bit channel with crossover $1/4$. Then $r=1/4$ and $T=1-82^{1/4}/4$ by uniform optimality for both norms. A blank/private experiment with blank mass $T/(1-2^{-3/4})$ gives the same score, with strictly larger risk. Indeed the vector $(3/4,1/4)$ is the midpoint of $(1,0)$ and $(1/2,1/2)$. Strict convexity of their fourth norm on that segment gives $T>(1-2^{-3/4})/2$, and the uniform vector gives the strict score upper endpoint. Both closed predicates can thus disagree on inputs with common T, choosing appropriate tolerances.

**Exact mathematical extension.** For every integer $p\ge4$ use the same one-letter kernel at order p. [PowerFinite](../../Statement/PowerFinite.lean) already supplies general interpolation. Prove the Fourier link with variable p and obtain $a_pr\le T_p\le r$, $a_p=1-1/p$. Then
$$
 r\le\varepsilon\iff\forall p\ge4,\ T_p\le\varepsilon,
 \qquad
 r\ge1-\varepsilon\iff\forall p\ge4,\ T_p\ge a_p(1-\varepsilon).
$$
The reverse directions follow from $a_p\to1$. Each finite order leaves a gap at most $1/p$. These countably many tests handle equality as a mathematical predicate. They give no terminating equality decision and must stay separate from the fixed-order computational claim. [T30](T30_coord_18.md) now pursues this extension.

**Possible sharper finite comparison.** [A4-N](A4_fourier_01.md#primary-references-and-a4-n) identifies the fixed-prior envelopes in [Sason and Verdú, (91)](https://arxiv.org/pdf/1701.01974#page=12) and [Theorem 11, (166)–(167), (174)](https://arxiv.org/pdf/1701.01974#page=21). Their order-infinity limit in (176) is consistent with the extension. For a short proof of the first chord let $m=\max_i x_i$, $z=\sum_i x_i-m$, $x_i\ge0$. If $z\le m$, separate $(m-z)e_i$ at a maximizing coordinate. The remainder has norm at most $2^{1/p}z$ by bounding the sum of the other pth powers by $z^p$. If $z\ge m>0$, interpolation gives $\|x\|_p\le m(1+z/m)^{1/p}$. Concavity bounds this last expression by the extension of the chord between arguments zero and one of $(1+u)^{1/p}$. Both yield $\|x\|_p\le m+(2^{1/p}-1)z$. Integrate at a dual minimizer to get $T\ge(2-2^{1/p})r$. Equality at any $0\le r\le1/2$ is possible for each n and M using two labels with all-blank mass $2r$ and private symbols otherwise, with all remaining labels on disjoint private atoms. Assigning total weight u to the pair gives deficit at most $u(2-2^{1/p})r$ by equalizing the two weights, so the best deficit uses $u=1$. This extension sharpens the relative constant without any necessity to prove every possible sharp envelope before closing the four specified tests.

## A17-C. Access model and computational gaps

**Analytical size.** W4 has $O(M)$ summands with shared density entries and scalar powers, M nonnegativity constraints, one simplex equality, M weight coordinates and two further real optimization variables. One parameterized joint law integral is needed, or M when integrating under the individual laws and averaging. These counts are $O_\gamma(e^{n\gamma})$ and $O_\gamma(n)$ respectively as upper bounds on elementary expression size on the two paths. The characteristic function used over a continuum is not a bounded list of evaluated scalars. [W8](../manuscripts/exact-queries.md) already excludes a uniform finite scalar budget in its exact adaptive model at $n=M=2$. The law-dependent characteristic function is determined by the joint density vector on one observation. T13–26 use other one-draw probes of that vector, not a numerical quadrature using only scalar characteristic-function replies.

**Law input.** For each fixed experiment assume deterministic cumulative replies independent of the tape for predicates on the full normalized density vector under the one-letter mean. Charge exact threshold comparisons at atoms, construction of the densities and integration to that oracle. A promise of either zero overlaps or a maximal off-diagonal overlap at least $2^{-b}$ permits distinguishing the cases with $O(M^2)$ probes to error $2^{-b-2}$. An estimate at least $3\cdot2^{-b-2}$ supplies a witness at $b+1$. Equivalently, given an exact zero flag, on the positive branch try successively finer overlap tolerances. The required b can be arbitrarily large. On a finite alphabet of rational masses of bit length h, testing support directly and using $b=h$ for a shared atom suffices. Exact rational mean and density comparisons and each predicate integral can be evaluated by scanning that alphabet, polynomial in its supplied length and the grid parameters. General measures need no such representation.

**What the probability proof supplies.** The [joint computation](../../Statement/Computation.lean) at `4639118` concerns fixed admissible replies. A successful cell has an approved value. The existential [Approved](../../Statement/ScorePrecision.lean) permits a different witness with the same risk and B. It implies all requested inequalities, but it cannot alone assert approximation to the particular input's T. [T27](T27_coord_17.md) should propagate its direct enclosure to the terminal event for the same input. Rejection belongs in the failure event. Conditioning on complete survival can change the distribution. At $K=2Ln(n+1)M(M+1)$ the per-cell failure bound $2/K$ sums to $1/(2L)$ over legal cells, and the tail over $n\ge u$ sums to $1/(2Lu)$. Hence one common event gives simultaneous confidence and almost sure eventual validity for both grids at every positive rate. The experiments and replies are fixed before the tape. Coupling does not compute infinitely many cells for finite cost.

**Implementation hurdle.** [Cap.realize_row](../../Statement/BitRealization.lean) chooses an arbitrary finite equivalence and a full accumulated prefix. Its tree represents a terminal law. Materializing all children, all tapes or an exponential letter row defeats polynomial work. Prove the same one-step law for specified efficient enumerations and a prefix satisfying `IsPrefix`, use [T28](T28_interval_01.md) for the large letter row and [T29](T29_table_01.md) and [T32](T32_table_02.md) for the shared integer tables and normalization. Then induct on remaining steps along reachable branches, counting calls, arithmetic and operand sizes including final correction. The algorithm can accumulate M integer exponent sums and discard flags while drawing, without storing or enumerating words. The proof's $\mu^n$ and finite path expectations cannot be evaluated as subroutines. The tilted simulation uses one-letter codes, two-coordinate sums and rational gains. Its sampled vectors represent products of rounded coordinates. It never needs actual product observations, a product mixture integral, its optimized divergences, or the minimax risk as an input.

Use $Q=440M^3$, $J=nQ$, $u=\ell(Q)+(n+2)\ell(M)+bn$, $d=Ju$, $C=(d+2)^M$, $s=\ell(6n)+M\ell(d+2)+u$ with positive integer bit length $\ell$, $I=1+M\ell(d+2)$, $V=nd+1$, $N=M^2Q^3+2KQ^2$. Corrected replies have denominator $D=2^s+2C$. The following are **schedule estimates** outside the joint type. Use $x=\lceil e^{n\gamma}\rceil$ and $l=\lceil n\gamma\rceil$, with subscripts denoting substitution.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| Depth d | $O(n^2M^3(b+\log M))$ | $O_\gamma(n^2 x^3(b+n))$ | $O_\gamma(n^5(b+\log n))$ |
| Prefix bits s | $O(I+n(b+\log M))$ | $O_\gamma(I_x+n(b+n))$ | $O_\gamma(I_l+n(b+\log n))$ |
| Iterations N | $O(M^{11}+Ln^2M^8)$ | $O(x^{11}+Ln^2x^8)$ | $O_\gamma(n^{11}+Ln^{10})$ |
| Cached endpoints and prefix calls | $O(M^2(d+1)^2+NnI)$ | $O(x^2(d_x+1)^2+N_x nI_x)$ | $O_\gamma(n^2(d_l+1)^2+N_l nI_l)$ |
| Shared state entries | $O(M^2(n+1)V^2)$ | $O(x^2(n+1)V_x^2)$ | $O_\gamma(n^3 V_l^2)$ |
| Outside-oracle work and memory sought | Polynomial in $n,M,b,L$ | $e^{O_\gamma(n)}$ times polynomial in $n,b,L$ | Polynomial in $n,b,L$ |

Each forward entry takes at most $(d+1)^2$ products and additions. Counts require $O(1+n\log D+nd\log(J+1)+(n+2)\log M)$ bits, rounded-gain comparisons polynomially many bits and the unreduced average $O((N+1)^2\log(2MQ))$ bits by [A13](A13_arithmetic_01.md). Include address arithmetic, radix decoding, powers, backtracking, random lookup, weight updates, averages and final scaling in the cost theorem. No resource estimate for rounding an arbitrary real growth rate at an exact integer boundary is implicit. Use n and M as inputs, or charge a separate exact ceiling oracle.

For better confidence costs, take $K_0=16$ for each of $2h+1$ independent runs, assigning any flag value zero. A majority inside the same T27 enclosure puts the median in the enclosure. The failure probability is at most $2^{2h+1}(1/8)^{h+1}=2^{-h-2}$. Thus $h=\lceil\log_2 K\rceil$ is sufficient. This optional sketch uses a common fixed-score interval.

## A17-S. Screening without exact zero access

Let $k\ge n^2$, $\tau=2^{-k}$, $j=k+\ell(M)+2$ and $\delta=2^{-j}$. Ask for every off-diagonal one-draw overlap to absolute accuracy $\delta$. If all estimates are at most $2\delta$, [C1](../../Statement/Certificate.lean) gives $r\le3(M-1)\delta<\tau$. Report zero with upper endpoint $\tau$. Otherwise a pair has overlap above $2^{-j}$, so take $b=j$ in the positive estimator. This uses $O(M^2)$ calls, exponential or quadratic on the respective paths. With $k=n^2$ the scale used in the estimator is polynomial in n and $\log M$ regardless of the input.

On screened cells the true error exponent is at least $n\log 2$, with infinity allowed, and the reported one is infinity. For any fixed finite cutoff, truncating both exponents at that cutoff eventually makes them equal on screened indices. Elsewhere the successful estimate changes the error exponent by at most $\log(2)/n$. Applying this for every cutoff preserves both extended lower and upper limits. On screened cells $1\le 2(1-r)$, so the success comparison survives. The error difference on those cells tends to zero, giving both endpoint tests and all intermediate limits. A positive screened risk **fails test 1**. For a finite request take $\tau\le\min(\varepsilon,(1-\varepsilon)/2)$ as well. Screening then decides reliability affirmatively and near-certain error negatively. This refinement only applies when asking a finite question. [T31](T31_coord_19.md) now addresses screening.

## A17-D. Deterministic fallback at fixed M

Using the same positive scale, put $\beta=J/(J+1)$. Convolve all M digits jointly with one absorbing discard value per coordinate, adding exponents otherwise. There are at most $U=(nd+2)^M$ states including discards. Starting at the all-zero exponent vector, convolve the corrected C-slot law n times with integer denominators $D^t$ after t steps. The state determines each rounded product by $M^n\beta^e$ or zero. Evaluate the weighted sum minus its p-norm at every state and normalized [W6](../manuscripts/certificates.md) grid point with resolution $8M^2$. Use root bisection rounded upwards to absolute error $2^{-bn}/(2Q)\le r/Q$.

Write $E=6nC2^{-s}M^n$. For each weight the true integrated deficit is at most r. The grid loses at most $r/(8M)$ after maximization. The rounded product deficit lies below the original, losing at most $(1-\beta^n)r+M^n\beta^d\le2r/Q$ by monotonicity, homogeneity and [T19](T19_coord_13.md). The corrected prefix changes the mean by at most $E\le r/Q$ since the deficit is bounded by $M^n$ everywhere and the total overlap is at most $M^2r$. Subtract E from the largest computed grid deficit and clip at zero. Then the answer lies below T and loses at most $r/(8M)+5r/Q\le r/(4M)$. This is an alternative schedule with no random tapes.

Use $O(C)$ scalar calls and $O(nUC+U(8M^2+1)^M)$ transitions and evaluations. Each needs polynomial bit work in $n,M,b$ using common denominators $D^n$, $(J+1)^{nd}$, a fixed grid weight sum per point and a common dyadic root resolution. Stream weights and retain two layers, using $O(U+C)$ such records. Work and space are polynomial for fixed M in $n,b$, with upper bound $\exp(O(M\log(nd+2)))$ under these parameter choices. For polynomial b this is $\exp(O_\gamma(ne^{n\gamma}))$ or $\exp(O_\gamma(n\log n))$ on the two paths. The failure is growth in M. [Bhattacharyya et al., Theorem 5 and Definition 7](https://arxiv.org/pdf/2502.10527#page=4) approximate a binary product similarity with supplied component distributions. Their scalar ratio sparsification does not give this full joint law or the optimized multihypothesis deficit.

## Independent checks and further avenues

I checked the finite state update against direct enumeration solely as a diagnostic. This is separate from the proposed evaluator. Python 3, exit 0, output `64 232 512 12487168 400`.

```python
from collections import Counter
from itertools import product
from fractions import Fraction as F
n,M,d=3,3,2
codes=list(product(range(-1,d+1),repeat=M))
w=[(i*i+3*i+1)%9 for i in range(len(codes))]
def update(v,x):
    return tuple(-1 if min(a,b)<0 else a+b for a,b in zip(v,x))
D=sum(w)
A=Counter({(0,)*M:1})
for _ in range(n):
    B=Counter()
    for v,a in A.items():
        for x,b in zip(codes,w):
            B[update(v,x)]+=a*b
    A=B
C=Counter()
for i,j,k in product(range(len(codes)),repeat=n):
    z=tuple(-1 if -1 in t else sum(t) for t in zip(codes[i],codes[j],codes[k]))
    C[z]+=w[i]*w[j]*w[k]
assert C==A and sum(A.values())==D**n
for m in range(2,52):
    p=m+2
    assert F(1,m)**(p-1)<(1-(1-F(1,p))*(1-F(1,m)))**p
    assert F(1,m)**(p-1)>F(1,m)**p
    for k in range(1,9):
        u=F(1,2**(k+m.bit_length()+2))
        assert 3*(m-1)*u<F(1,2**k)
print(len(codes),D,len(+A),sum(A.values()),50*8)
```

**Obstruction scope.** W3 rules out scalar B recovery of the exponential success exponent. W5 excludes a finite additive-only uniform positive decision even with randomization and confidence above one half in its model. W8 excludes bounded deterministic exact scalar budgets without a scale. I8–17 exclude specific finer accuracies even with a common scale. The relative tolerance depends on the degree and the absolute construction explicitly admits a common coarse comparison. I18's geometric argument restricts label arity. None establishes an unrestricted coarse deterministic lower bound with a shared scale. The clipped Chernoff route and low-order projections remain partial alternatives. They need no role in a successful joint estimator. Record separately whether each is superseded, restricted or open. No claim that a unique minimal oracle has been found is justified.

## Formal record and handover

Use [the pinned setup](../ENVIRONMENT.md), Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. For each linked type use `bash scripts/verify.sh theorem Statement.MODULE MinimaxTesting.DECLARATION`, changing mode to `f1` for Formal. These are **existing** logs, each recording only propext, Classical.choice and Quot.sound, both kernels and exit 0. See [the board](../BOARD.md#independent-audit-and-verification) for independent reviewers and clean validation status.

| Module and exact type | Declaration suffix | Source or replay |
| --- | --- | --- |
| [Formal](../../Statement/Formal.lean) | mixtureProof | [F1](../logs/f1-a0bfb55.log) |
| [Exponents](../../Statement/Exponents.lean) | Transfer.comparison | [9b2858b](../logs/comparison-9b2858b.log) |
| [Realization](../../Statement/Realization.lean) | Realization.realize_rates | [c815492](../logs/rates-c815492.log) |
| [Synthesis](../../Statement/Synthesis.lean) | FourierTests.synthesis | [01d1a31](../logs/synthesis-01d1a31.log) |
| [GapRecovery](../../Statement/GapRecovery.lean) | Gap.recovery | [722fa9d](../logs/gap-722fa9d.log) |
| [Precision](../../Statement/Precision.lean) | Precision.results | [2c59026](../logs/precision-2c59026.log) |
| [Certified](../../Statement/Certified.lean) | Experiment.certified | [119f6cb, replay 18ee791](../logs/certified-18ee791.log) |
| [RateAndOracle](../../Statement/RateAndOracle.lean) | rateAndOracle | [4a2bb88, replay f2b5fa1](../logs/rate-oracle-f2b5fa1.log) |
| [Streaming](../../Statement/Streaming.lean) | streaming | [e6d5475](../logs/streaming-e6d5475.log) |
| [CostObstruction](../../Statement/CostObstruction.lean) | costObstruction | [e6d5475](../logs/cost-obstruction-e6d5475.log) |

For [Computation](../../Statement/Computation.lean), suffix `computation`, revision `4639118`, see [A16](A16_execution_01.md) and the coordinator's queue. The new sketches here have no Lean declarations or verification status. The next concrete work is the link from efficient rows to terminal outcomes with a total bit and memory budget. Review T27–32 independently, finish outstanding clean repeats, and require a fresh final scope review after assembly. The practical goal explicitly separates access and evaluation. A correctly scoped polynomial randomized approximation to a deterministic fully tight formula could address it. A guaranteed deterministic polynomial implementation in the exact normalized scalar model would be a different claim.
