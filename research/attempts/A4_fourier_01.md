# A4 · Independent audit of T4, X2 and I3-O/L

[Board](../BOARD.md) · [T4](T4_construct_03.md) · [X2](X2_coord_02.md) · [I3](I3_formal_02.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A4_fourier_01 / A4 |
| Agent and date claimed | fourier, 2026-12-21, published `0023ca6` |
| Starting revision | `65ebc5aca802d42b7a644766878a118c131509486934dd3bfe17f636e5c45b28` |
| Exact question and method | Independently reconstruct Fourier identity, costs, X2 tests and I3-O/L at `e176667b2e0a8e98ceb6fbfb5efd9d2ff431d223d41599716e19b4e152b7a41b`. I3 prose checked at `65ebc5a`. |
| Dependencies and their verification status | Existing [F1](../logs/f1-a0bfb55.log) and [X1](../logs/comparison-9b2858b.log) replays succeeded. Coordinator owns new checks. |

Throughout, fix any array of the frozen experiments at all legal $(n,M)$ before varying $\gamma>0$. Either $M=\lceil e^{n\gamma}\rceil$ or $M=\lceil n\gamma\rceil$ with $M\ge2$. Let $E=e_n^\star$, $S=1-E$, $B$ be the entire optimized `mixtureConverse`, $T$ be `fourierConverse` at a dominating probability $\mu$, $p=M+2$, and $a=1-1/p$. All results below retain their sketch status pending the stated checks.

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| A4-F | For every experiment, probability $\mu$ and simplex weight, the T4 transform equals the integrated power score using the frozen real derivatives. Domination gives the T4-B bounds. | sketch | Inversion and two limits below | T4-A/B, F1 |
| A4-X | Under domination, X2 finite implications hold for every $\varepsilon\in[0,1]$. Both paths preserve every real limit of $E$, both exponent pairs and both endpoint sets in $T$. | sketch | Pointwise squeeze below | A4-F, X1 |
| A4-I | I3-O excludes deterministic prediction from the exact scalar table for each positive exponential rate. I3-L gives zero success exponent for every eventually valid bound on subexponential grids. | sketch | Fixed pair and positivity below | I3-F/R, F1, uniform rule |
| A4-C | For $\tau=2^{-j}$, integer $j\ge2$, certified one-observation characteristic-function enclosures suffice for T4-C's absolute error and dense cost bounds. | sketch | Grid and bit audit below | A4-F, arithmetic model below |
| A4-N | For every experiment the two Bayesian bounds compared below imply a tighter finite sandwich. Both endpoints are attained at each possible risk when $n=1$. | sketch | Literature consequence and sharpness check below, referred to N1 | F1, A4-F, Sason–Verdú |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `e176667` | Trace T4, X2, I3 definitions and independent derivations | Scope matches their mathematical statements | Mathematical choice of bump gives no explicit arithmetic bound by itself | Explicit equivalent cutoff below |
| Same | Challenge the dense grid, precision and endpoint cases | Error budgets close under the stated oracle | Even the smallest grid is very large. Absolute tolerance cannot certify all four tests uniformly. | Finite absolute algorithm, adaptive certificate conditional on zero detection |
| Same | Compare with prior Bayesian bounds | Stronger finite tests available | Further Lean claims require their own review and checks | Sent A4-N to the coordinator |

## Independent audit

### A4-F. Formula and possible failures

Write $f_i$ for the specified one-letter real derivative and $\delta=(1+|d|)^{-1}$. For the log vector $Z=(\log(f_i+\delta))_i$, use $\Phi_d(t)=\int e^{2\pi i\langle t,Z\rangle}\,d\mu$. For weights $w$, let $h(y)=\chi_r(y)\|(w_i e^{y_i})_i\|_p$. The sum under the root is positive even at simplex vertices. A smooth compactly supported cutoff makes $h$ Schwartz. With the negative sign in $\widehat h$, inversion and the probability product law give

$$\int\widehat h(t)\Phi_d(t)^n\,dt
=\mathbb E_{\mu^{\otimes n}} h\Big(\sum_j Z(X_j)\Big).$$

The phase is jointly measurable. Absolute integrability follows from $\|\widehat h\|_1<\infty$ alone, without a Fourier tail assumption on the distribution of $Z$. In particular a discrete law or an atom at a log vector causes no issue. The general T4-A statement allows complex $h$ and $n=0$. The power comparison requires the positive $n$ of an experiment.

The norm at the sum without the cutoff is bounded by $\sum_i w_i\prod_j(f_i(X_j)+1)$, integrable by product integration even for the absolutely continuous parts of nondominated laws. At fixed $d$ the cutoff is in $[0,1]$ and equals one eventually pointwise along integer radii. Domination proves that the real supremum over $r$ recovers the uncut expectation. Next the norm increases in the positive perturbation and converges to its zero-perturbation value along $d\to+\infty$. The same majorant justifies this limit, which gives the infimum over $d$. There is no exchange of the supremum with the infimum. Zero densities are allowed throughout. For a nondominating $\mu$ the score can discard singular mass, so the risk comparison expressly requires domination.

For dominating $\mu$, write $m=\max_i u_i$, $q=\sum_i u_i$ for the weighted product likelihoods. Then
$m\le\|u\|_p\le\min(m^a q^{1/p},M^{1/p}m)$.
The integral of $q$ is one. Use F1's minimizing weights for the upper bounds and all weights for the lower bound. Hölder gives

$$ S\le1-T\le\min(S^a,M^{1/p}S)\le2S.$$

Here $S^a\le\sqrt S\,S^{1/4}\le\sqrt S(1-E/4)$ by the tangent at one. This proves the slack in T4-B. F1 gives $S\le1-B\le\sqrt S$, hence $1-(1-B)^a\le T\le1-(1-B)^2$. X2 uses the weaker square-root lower bound. This compares with the full optimized $B$ without changing any order, common weight or direction inside its definition. The separate decomposition of the cost of freezing a forward order and enlarging the auxiliary class is in [T1-A](T1_construct_01.md#t1-a-comparison-with-the-full-optimization). No identity of $T$ and $B$ follows. For identical laws $B=E$ by the forward limit while $T=1-M^{-a}<E$. The I3 low-success array has $T>B$ for large $M$.

**Cutoff qualification.** At Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `Mathlib/Analysis/Calculus/BumpFunction/Basic.lean` lines 98–100 and 119–120 use `Nonempty.some` for the bump base. Its axioms suffice for the identity. To count elementary terms explicitly take $b(t)=e^{-1/t}$ for $t>0$ and zero otherwise, $z=2+|r|-\|y\|_2$, and $\chi_r(y)=b(z)/(b(z)+b(1-z))$. This is smooth, including at the origin where it is locally constant. It has the required support and plateau, so the proof above gives exactly the same final value. The definitional equality of Mathlib's choice with this explicit function is unnecessary and should not be asserted. The numerical grid bypasses the cutoff.

### A4-X. Growth and finite samples

The tangent $S^a\le1-aE$ gives $aE\le T\le E$ and $0\le E-T\le E/p$. Thus on both grids the difference tends to zero, preserving convergence to every real value and all subsequential limits even when the array oscillates. The formal predicate `Tests` states the full sequence equivalences. It does not classify shapes of rate sets. The array is quantified before $\gamma$ and the Boolean selector. Invalid early cells have no effect on the tail. `Cell` requires the three quantities from the very same experiment, with the given $M$, and allows varying measurable spaces. The uniform one-letter average always dominates.

For $V=B,T$, F1 and A4-F imply $E/2\le V\le E$. At $E=0$ the decay rates are both $+\infty$. Else the normalized error logarithms differ by at most $\log(2)/n$. The identical argument with $S\le1-T\le2S$ works for success. `Transfer.matching` uses extended nonnegative liminf and limsup. A4-I instead uses real logarithms paired with eventual positivity for finite limits. These conventions agree on the positive tails used there.

At any valid cell and $\varepsilon\in[0,1]$, the reliability test $T\le a\varepsilon$ suffices and $T\le\varepsilon$ is necessary. For $E\ge1-\varepsilon$, $T\ge1-\varepsilon$ suffices and $T\ge\max(a(1-\varepsilon),1-2\varepsilon)$ is necessary. Threshold widths are $\varepsilon/p$ and $\min((1-\varepsilon)/p,\varepsilon)$. The additional square-root tests apply to both $T$ and $B$ by $V\le E\le1-(1-V)^2$. For each target, X2 encloses the valid set between these sufficient and necessary sets for $T$. Taking all valid later indices preserves inclusion. With $\min\varnothing=+\infty$ the first necessary index is at most the first actual one, which is at most the first sufficient one. The same holds separately for permanent sets. `sampleTests` states set inclusions, without a search algorithm or a bound on the separation in index units. A cell in the threshold gap gives no decision from those implications alone. In particular a first qualifying index need not be permanent.

### A4-I. Exact scalar table and loss of information

Check the two witnesses by partitioning labels into successive blocks of size $k=\lceil\sqrt M\rceil$ with a possible smaller last block. In A each draw gives its block except for blank probability $(1-1/k)^{1/n}$. In F it always gives the block. A has disclosure probability $1/k$ in the sample. The sum of diagonal successes of any common rule is at most $1-1/k$ on the all-blank sample plus at most $1/k$ per block off it. There are at most $k$ blocks. Hence $1/M\le S_A\le2/M$. F allows uniform guessing inside the disclosed block and no rule beats $1/k$ on every member of the first block.

For both arrays concentrate the auxiliary weights at a label of the first block. Its $k$ copies force $k(1-\varepsilon)^q\le1$ for every conjugate exponent $q>1$, giving $1-B\le1/k$ in the limit. In A the event of seeing the true block supplies a separate binary test for each label with true success $1/k$. Under the *same* mixture the sum of their probabilities is $\sum_i w_i |\mathrm{block}(i)|/k\le1$. F1's binary bounds thus certify feasibility for all orders in both directions, even when a divergence is infinite. Those tests need not form a common decoder. F1 and $S_F=1/k$ give equality for F as well.

Consequently the whole pair of scalar tables agrees, including the zero convention on invalid cells. The two arrays can be fixed for all rates. On the exponential grid the two true success exponents are $\gamma$ and $\gamma/2$ by squeezing between the bounds above and using $\sqrt M\le k<2\sqrt M$. Both mixture exponents are $\gamma/2$. A map to a single extended nonnegative prediction must miss one. A map to a real sequence cannot have both distinct positive finite decay limits. Zero estimates infinitely often also fail to match a finite exponent. This yields the deterministic obstruction at each fixed $\gamma$, even with unlimited access to all scalar entries. It does not quantify over randomized correctness probabilities. Extra information must distinguish these two arrays. Disclosure probability suffices on this pair. No universal minimal statistic follows.

For any eventually valid $0\le v_n\le E_n$ the uniform rule implies $1/M_n\le1-v_n\le1$. Therefore $0\le-\log(1-v_n)/n\le\log(M_n)/n$ on the valid tail. This proves I3-L for all subexponential paths including every positive linear rate. The universe-polymorphic eventual existence premise in `Gap.valid` imposes no common law or nesting.

### Supplement requested by the coordinator

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| A4-P | For every legal cell and certified lower score $y$ with $T-y\le E/(4M)$, P1's finite accuracy and success factor hold. Eventual certification suffices for both exponent pairs and both endpoint sets. | sketch | Reviewed 2026-12-21 at `f16f146b578955900f98083c960b6898fb356d8f5d7d05ebe876a301d4e9ae75` | A4-F/X, uniform rule |
| A4-T | The specified squared-norm radial cutoff in T5 gives the same score at each weight and the same converse for every experiment and probability $\mu$. | sketch | Reviewed 2026-12-21 at `8bcca7c6b15cb04f9b57c315652ded583f05718a53b47f9aa13b8b4cc6485cc4` | T4, Mathlib smooth transition |

**P1.** If $y\le T$ and $T-y\le E/(4M)$, then $T-y\le E\sqrt S/4$ and $T-y\le S/4$ since $1/M\le S\le\sqrt S$. Thus $1-\sqrt S\le y\le E$ and $S\le1-y\le9S/4\le3S$. This includes exact zero error. The normalized logarithmic success gap is at most $\log(3)/n$ and the same factor-two error argument as A4-X works. P1 factors the success interval at $\min(2S,1-y)$ to use the already available factor-two lemma twice.

From $|z-T|\le\delta$ the lower endpoint $y=\max(0,z-\delta)$ satisfies $0\le T-y\le2\delta$. The condition $8M\delta\le y$ gives approval without using $E$. When $E>0$, $T>0$ and any enclosures shrinking to zero radius eventually satisfy it, for example once $(8M+2)\delta\le T$. For $E=0$ the test requires zero radius. P1 transfers a supplied certificate. It does not construct enclosures, decide singularity or state the exact X2 sharper thresholds for $y$. The original square-root tests hold for $y$, and the weaker slope $a-1/(4M)$ follows by subtraction if needed.

**T5.** With the same $b$ as above T5 takes $z=r-\sum_i y_i^2$ and $b(z)/(b(z)+b(1-z))$. The denominator is strictly positive. The expression is smooth, has empty support for $r\le0$ and vanishes when $\|y\|_2^2\ge r$. It equals one whenever $r\ge1+\|y\|_2^2$. Thus A4-F applies with the same integrable majorant and the same uncut expectation for every $d,w$. The inner suprema agree despite the different cutoffs at fixed $r$. The equality survives both infima. `explicitCutoff_formula` exposes the actual piecewise elementary expression. This resolves the earlier choice qualification for the T5 score. No equality of individual cutoff functions is needed.

### A4-C. Numerical audit

Take the [T4-C grid and definitions](T4_construct_03.md#t4-c-deterministic-evaluation-from-finitely-many-frequency-samples). T4-C uses the uniform average for $\mu$ to ensure the stated clipping range. Domination alone would allow unbounded ratios. The assumptions are access to certified dyadic values of the joint one-letter transform $\Phi_d$ at specified arguments and precision, plus ordinary rational arithmetic. Individual-law preparation and integration costs depend on their representation.

* Since $0\le f_i\le M$ almost everywhere, $u=\sum_j Z(X_j)/H$ lies in $[-1,1]^M$. The triangle inequality bounds the average perturbation cost by $(1+\delta_d)^n-1\le2n\delta_d\le\tau/32$. The perturbed expectation is at most two.
* On the period-four torus, $4^L\cos^{2L}(\pi s/4)$ has Laurent polynomial $(2+x+x^{-1})^L$ at $x=e^{2\pi i s/4}$. Hence its central coefficient is $\binom{2L}L$ and all normalized coefficients are at most one. Averaging over $N=2L+1$ translated nodes kills every nonconstant mode, yielding unit mass. Averaging $e^{2\pi i k\cdot(u-v_\ell)/4}$ over the sample gives precisely $e^{-2\pi i k\cdot\ell/N}\Phi_d(k/(4H))^n$. This checks both the sign and the scaling.
* Conditioning on $u$, near nodes have score ratio in $[e^{-H\rho},e^{H\rho}]$ by the circular Lipschitz extension. The expected error is at most $4H\rho=\tau/32$. For one distant coordinate, $\log\cos x\le-x^2/2$ on $|x|<\pi/2$ and the normalized kernel is at most $N e^{-L\rho^2/4}$, also at the endpoints by continuity. The other coordinates sum to one after normalization. With $x=L\rho^2/8$, $N e^{-x}\le24\rho^{-2}$ follows from $x e^{-x}\le1$, $\rho\le1$. Thus the tail error is at most $e^H MN e^{-2x}\le24\tau/4096<\tau/128$.
* Scaling each phase or transform approximation by $(1+\eta)^{-1}$ contracts it to the unit disk with total error at most $2\eta$. Telescoping $n+1$ factors gives node mass error at most $2(n+1)\eta$. Multiplying by $D e^H$ bounds score error by $\tau/128$. The approximate weights have absolute sum at most two, so the dyadic node scores at precision $\tau/64$ add at most $\tau/32$.
* For the exact unperturbed norm objective the Lipschitz constant in simplex $\ell_1$ is at most one by integration. Rounding weights down and assigning the remainder to one coordinate costs at most $2M/U\le\tau/8$. This step uses the unperturbed objective, avoiding a uniform $e^H$ loss. Including final rounding, the error budget totals at most $46\tau/128<\tau$.
* Use a shared fixed dyadic denominator for the oracle and phase approximations and a common dyadic depth for all bisection results. The common denominator after the discrete transform divides $D\binom{2L}L^M$ times the common scaled input denominator to power $n+1$. Thus the bit length for each node mass, even after summing $D$ terms, is polynomial in $n,M,L,b_{\rm bits}$. Project Taylor approximants of real exponentials onto the nonnegative half-line before taking powers. A fixed dyadic depth giving absolute error $\tau/128$ for each exponential and $\tau/128$ for the final root suffices by the weighted triangle inequality. Standard factorial remainders with $O(H+b_{\rm bits}+1)$ terms at bounded arguments and rational multiples of $\pi$ reduced to one period yield polynomial bit work per entry. Here $b_{\rm bits}$ is T4's input precision **per component**. Total input length includes the $D$ responses.

The stricter T4-C certificate $\tau\le y/(16M)$ implies P1's stopping condition. Its alternative $\tau\le E/(16M)$ implies approval directly via $T-y\le2\tau$. An exact zero check could test whether each of the $\binom M2$ one-letter integrals $\int\sqrt{f_i f_j}\,d\mu$ vanishes. Indeed the affinity of the product laws is the $n$th power. A positive product affinity yields positive integrated minimum of the two densities and hence positive minimax error by equal dual weights on that pair. If every pair is singular their positive-density supports are disjoint up to null sets and the dual success is one. Arbitrary finite absolute enclosures alone need not decide exact zeros.

### Independent arithmetic check

No empirical input-law computation is claimed by T4, X2 or I3. This independent Python 3 check uses integers to test the frequency normalization and the literal grid dimensions, without allocating the grid. It provides a diagnostic only.

```python
from math import comb
for L in range(1,21):
    c={0:1}
    for j in range(L):
        c={k:c.get(k-1,0)+2*c.get(k,0)+c.get(k+1,0)
           for k in range(-j-1,j+2)}
    assert all(c[k]==comb(2*L,L-k) for k in c)
    assert sum(v for k,v in c.items() if k%(2*L+1)==0)==comb(2*L,L)
n,M,a=1,2,2
H=n*((M+1)*(1+64*n*2**a)-1).bit_length()
R=128*H*2**a
L=8*R**2*(H+(4096*M*2**a*R**2-1).bit_length())
D=(2*L+1)**M
print(H,R,L,D)
print('ok')
```

Output for $H,1/\rho,L,D$ at the smallest valid grid parameters, exit 0.

```text
10 5120 10485760000 439804651152343040001
ok
```

### Primary references and A4-N

* [Eberlein, Glau and Papapantoleon, Remark 3.1 and Theorem 3.2, (3.3)](https://arxiv.org/pdf/0809.3405#page=11) give a multidimensional transform formula in a pricing setting. Taking zero damping and shift and $u=2\pi t$ yields the same transform convention. The relevant variant is (A1′), requiring integrability of the transform of the test function. Their (A3) on the measure's transform would exclude atoms. T4-A follows directly from inversion, Fubini and independence. No process assumptions enter. The pinned Mathlib result used in the proof is `MeasureTheory.Integrable.fourierInv_fourier_eq` at `Mathlib/Analysis/Fourier/Inversion.lean` line 166.
* [Bavinck, Section 5.1, (5.1)](https://ir.cwi.nl/pub/7727/7727D.pdf#page=20) gives the cosine-power kernel in a Jacobi setting. The normalization here follows directly from the Laurent expansion. The discrete tensor grid, score error and bit budgets need their own estimates, as above.
* [Polyanskiy and Verdú, (34)–(35)](https://arxiv.org/pdf/1309.0141#page=5) sum binary constraints against a common auxiliary law. [Bruno, Vandenbroucque and Esposito, Theorem 1, (5)](https://arxiv.org/pdf/2601.09550#page=3) give both Rényi directions under mutual absolute continuity. The I3 witnesses require handling singular directions as in F1. Neither citation establishes an identical optimized scalar table for two arrays. That matched-table construction is potentially new relative to these references. I3-O itself is the direct indistinguishability argument, and I3-L follows from blind guessing.
* [Sason and Verdú, (14)–(15), (21)](https://arxiv.org/pdf/1701.01974#page=5) identify the mean posterior norm as $\exp(-aH_p)$ and the mean maximum as $\exp(-H_\infty)$. For any fixed simplex weights the posterior is obtained by normalizing the weighted likelihoods when their sum is positive. The zero-sum region has zero mixture mass. Their [Theorem 7, (135)](https://arxiv.org/pdf/1701.01974#page=17) assumes (129). Direct norm inequalities handle zeros here. Their [(165)](https://arxiv.org/pdf/1701.01974#page=21) gives the other side of the fixed-weight interpolation via entropy monotonicity. The optimization and transfer to the frozen worst-case risk use F1 separately.

**A4-N, a refinement for N1.** Compare [Sason and Verdú, (91)](https://arxiv.org/pdf/1701.01974#page=12) with [Theorem 11, (166)–(167)](https://arxiv.org/pdf/1701.01974#page=21). On $[0,1-1/M]$ set
$$ h(e)=\big((1-e)^p+(M-1)^{1-p}e^p\big)^{1/p},\qquad
g(1-1/k)=k^{1/p-1}\quad(1\le k\le M), $$
interpolating $g$ linearly. The minimax consequence is
$$ h(E)\le1-T\le g(E). $$
To check independently, consider any posterior with maximum $m=1-e$. Equalizing the remaining mass minimizes its norm, giving $h(e)$. Packing as many entries of size $m$ as possible, then one remainder, maximizes it by convexity. On $1/(k+1)\le m\le1/k$ the packed norm is the norm of an affine vector, hence below its endpoint chord $g(e)$. The function $h$ is convex, and $g$ is concave since its knots lie on $(1-e)^a$. Both decrease. Jensen thus bounds the integrated norm by the same functions at the Bayes error of the weights. Every Bayes error is at most $E$, giving the lower bound for every weight. A maximizing Bayes error exists by F1 and gives the upper bound.

For a threshold $e$ in the stated domain, $T\le1-g(e)$ suffices for $E\le e$ and $T\le1-h(e)$ is necessary. For $E\ge e$ the necessary test is $T\ge1-g(e)$ and the sufficient one is $T\ge1-h(e)$. Above the domain the uniform rule settles both questions. At $n=1$ the lower and upper score endpoints are each attainable. For $h$ take the symmetric channel with diagonal $1-e$ and uniform off-diagonal mass. For $g$ choose subset size $k$ or $k+1$ independently of the label with the interpolation probabilities and reveal a uniform subset of that size containing the label. At a knot use only that size. Uniform weights minimize the integrated norm and the integrated maximum by permutation symmetry and convexity. The posterior is respectively the channel row or uniform on the subset, giving equality. In particular the first chord gives $T\ge(2-2^{1/p})E$. This refinement is unformalized. No sharpness for every fixed $n>1$ is asserted.

## Tightness and cost

| Test | Full mixture | Fourier score | Evidence |
| --- | --- | --- | --- |
| Finite, all legal cells | $1-\sqrt S\le B\le E$ | $1-\sqrt S+\sqrt S E/4\le T\le E$, and $1-\sqrt{1-B}\le T\le1-(1-B)^2$ | A4-F/T |
| Error exponent | Both limits agree with $E$ in each regime | Both agree with $B,E$ in both regimes, including zeros | A4-X |
| Success exponent | Exponential can lose half the exponent. Linear liminf and limsup vanish. | Both limits agree with $S$ under exponential growth and both vanish under linear growth | A4-X/I |
| Endpoint rates | Both sets equal those of $E$ separately on both grids | Same, including boundary membership and empty sets | A4-X. P1 gives the four comparisons for approved endpoints against $E$. |

Let $C=2+nM/\tau$. Count elementary terms with reused density entries, fixed-dimensional scalar powers as single functions and transcendental evaluation charged separately in the numerical audit. The exact law input is a whole function of $d,t$, requiring a continuum of scalar transform values in this formula. The number of distinct integral templates is bounded in $n$. No polynomial bound on a list of exact scalar law queries follows.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| Exact expression | $O(M)$ elementary terms, one joint law integral template, two $M$-dimensional Euclidean integrations | $O(e^{n\gamma})$ terms | $O_\gamma(n)$ terms |
| Variables and constraints | $M+2$ real variables in nested optimizations, $M$ inequalities and one equality | $O(e^{n\gamma})$ | $O_\gamma(n)$ |
| Dense algorithm | $D$ complex responses or $MD$ under individual laws, $(D^2+WD)\operatorname{poly}(n,M,L,b_{\rm bits})$ bit work, $D\operatorname{poly}(n,M,L,b_{\rm bits})$ bits stored, all $\exp(O(M\log C))$ outside the oracle | $\exp(O_\gamma(e^{n\gamma}(n+\log(1/\tau))))$ | $\exp(O_\gamma(n\log(n/\tau)))$ |
| Input bits per component | $O((n+M)\log C)$ | $O_\gamma(e^{n\gamma}(n+\log(1/\tau)))$ | $O_\gamma(n\log(n/\tau))$ |

These bounds use $H=O(n\log C)$, $\log L=O(\log C)$, $\log D=M\log(2L+1)$ and $\log W=O(M\log C)$. The outer grid is superpolynomial in $M$ even at fixed precision. The oracle must supply certified answers at the requested bit depth. Forming the densities and computing the integrals have no universal cost in this model. At positive error, shrinking the tolerance until the P1 condition holds can depend on $\log(1/E)$ without any bound from $n,M$ alone.

## Impossibility and recovery

I3-O concerns every deterministic map of the optimized scalar table. It leaves all richer inputs open, including the joint density transforms used here. A4-C analyzes a particular dense algorithm. It establishes no lower bound against other quadrature, sampling, or optimization methods. The computational target of the [brief](../BRIEF.md#computational-usefulness) remains open in this audit.

## Formal verification and final type check

I checked sources and theorem types. The coordinator runs verification. References below give the exact binders at the listed revisions. For a standalone check run `bash scripts/verify.sh theorem <module> MinimaxTesting.<name>` at that revision. The project pins Lean 4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Existing F1 and X1 logs above show only `propext`, `Classical.choice`, `Quot.sound` and both kernels accepted with exit 0. New axiom lists, replays and exit statuses are pending with the coordinator.

| Claim | Exact type | Revision and module | Name after `MinimaxTesting.` | Verification route |
| --- | --- | --- | --- | --- |
| A4-F | [General inversion](../../Statement/PowerFourier.lean#L28-L32) | `e176667` `Statement.PowerFourier` | `Power.fourierValue_eq` | Synthesis dependency |
| A4-F | [Per-weight equality](../../Statement/PowerFourierTransform.lean#L138-L139) | `e176667` `Statement.PowerFourierTransform` | `Experiment.fourierScore_eq` | Synthesis dependency |
| A4-F | [Slack and comparison](../../Statement/PowerFourierTransform.lean#L182-L190) | `e176667` `Statement.PowerFourierTransform` | `Experiment.fourierConverse_bounds` | Synthesis dependency |
| A4-X | [Tests](../../Statement/FourierTests.lean#L138-L150) | `e176667` `Statement.FourierTests` | `FourierTests.fourier_tests` | Synthesis dependency |
| A4-I | [Scalar](../../Statement/GapRecovery.lean#L27-L28) | `e176667` `Statement.GapRecovery` | `Gap.scalar_obstruction` | Recovery dependency |
| A4-I | [Sequence](../../Statement/GapRecovery.lean#L39-L40) | `e176667` `Statement.GapRecovery` | `Gap.sequence_obstruction` | Recovery dependency |
| A4-I | [Subexponential](../../Statement/GapRecovery.lean#L56-L59) | `e176667` `Statement.GapRecovery` | `Gap.subexponential_success` | Recovery dependency |
| A4-I | [Linear](../../Statement/GapRecovery.lean#L77-L79) | `e176667` `Statement.GapRecovery` | `Gap.linear_success` | Recovery dependency |
| A4-I | [Combined statement](../../Statement/GapRecovery.lean#L84-L101) | `e176667` `Statement.GapRecovery` | `Gap.recovery` | Joint target |
| A4-P | [Finite](../../Statement/ScorePrecision.lean#L15-L16) | `f16f146` `Statement.ScorePrecision` | `FourierTests.margin` | Synthesis dependency |
| A4-P | [Enclosure](../../Statement/ScorePrecision.lean#L32-L34) | `f16f146` `Statement.ScorePrecision` | `FourierTests.enclosure_stop` | Synthesis dependency |
| A4-P | [Limits](../../Statement/ScorePrecision.lean#L48-L52) | `f16f146` `Statement.ScorePrecision` | `FourierTests.precision_limits` | Synthesis dependency |
| A4-T | [Cutoff](../../Statement/PowerExplicit.lean#L27-L30) | `8bcca7c` `Statement.PowerExplicit` | `Power.explicitCutoff_formula` | Synthesis dependency |
| A4-T | [Per weight](../../Statement/PowerExplicit.lean#L124-L125) | `8bcca7c` `Statement.PowerExplicit` | `Experiment.explicitFourierScore_eq` | Synthesis dependency |
| A4-T | [Converse](../../Statement/PowerExplicit.lean#L129-L130) | `8bcca7c` `Statement.PowerExplicit` | `Experiment.explicitFourierConverse_eq` | Synthesis dependency |
| A4-T | [Power](../../Statement/PowerExplicit.lean#L133-L134) | `8bcca7c` `Statement.PowerExplicit` | `Experiment.explicitFourierConverse_power` | Synthesis dependency |
| A4-X/P/T | [Combined statement](../../Statement/Synthesis.lean#L17-L55) | `a9c60fd` `Statement.Synthesis` | `FourierTests.synthesis` | Joint target |

At `a9c60fd31a08513c1dfe752d97f5711cdc0ca59b22233c9b4d2c98dfe21b32fc` the combined type explicitly includes the T5 cutoff, dominating-law existence, equality with the power converse under domination, a `Cell` witness, finite tests, the slack bound, both sample-set inclusions and their permanent versions, both grids, P1's conditional results and [R1](../../Statement/RatePaths.lean#L70-L76). The `Cell` witness bridges the explicit score to X2 and P1. R1 covers injectively indexed **countably many** positive-rate paths, with eventual equality up to $1-1/M$. Assigning a shared cell to its least path index is valid because each path eventually separates from its finitely many earlier competitors. No simultaneous separation from all later paths is required. This does not prove arbitrary prescription at an uncountable set of rates.

## Outcome

No outstanding mathematical objection to the reviewed exact statements or to the conditional error estimates. T5 resolves the original explicit-cutoff issue. The combined declaration does not itself state per-weight equality for nondominating laws, the T4-C algorithm, its cost, or A4-N. Check the standalone declarations if cited separately. Continue with official replay of `Gap.recovery` and `FourierTests.synthesis`, independent review of any new N1 sharpening, and the [other computational avenues](../BOARD.md#research-avenues). The overall question stays open.
