# A5 · Independent review of precision, overlap, moment truncation and simplex grids

[Board](../BOARD.md) · [Research brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A5_oracle_01, A5 |
| Agent and date claimed | oracle, 2026-12-21 |
| Starting revision | a1a0456 |
| Exact question and method | Audit [I4](I4_precision_01.md) at f9dc391 and [C1](C1_cert_01.md), [T6](T6_coord_03.md), [T7](T7_construct_05.md) and [T8](T8_construct_06.md) at their recorded revisions. Derive independently, attempt counterexamples, compare primary sources, inspect Lean scope and reproduce computations where applicable. |
| Dependencies and their verification status | Frozen Statement and verified F1. Verification of each audited claim to be checked separately against coordinator logs. |

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| A5-I | For each n ≥ 1 and M ≥ 2, I4's obstruction, pair displacement, recovery on the reveal family and threshold conclusions hold under the precise oracle promises below. | sketch | Reconstructed from the finite reveal support | [Precision](../../Statement/Precision.lean#L544-L595) at `f9dc391` |
| A5-C | For every frozen experiment and dominating probability, overlap and affinity each certify zero risk and give positive lower scales. | sketch | Common submeasures and a finite measurable maximum rule | Mean at `a1a0456`, overlap at `44104fd`, affinity at `1684381` |
| A5-G | For arbitrary frozen experiments, T7's integer grid contains approximations giving the claimed one-sided bound for every N > M. | sketch | Fixed-denominator verification and normalized floors | [WeightGrid](../../Statement/WeightGrid.lean#L123-L131) at `a1a0456`, costs at `44104fd` |
| A5-M | At p=M+2 the normalized error of the kth polynomial is at most η ≥ 0 when kη^p ≥ p. The raw sum has ∑_{j=0}^d M^j integral slots. | sketch | Residual summation and factorization | [FiniteMoments](../../Statement/FiniteMoments.lean), [GridMoments](../../Statement/GridMoments.lean) at `1684381` |
| A5-S | For a distinct pair with D≥2^(−b), any certified score enclosure of radius δ≤2^(−a−bn) suffices for P1 when 2^a≥32M+8. | sketch | Explicit lower scale | [Certificate](../../Statement/Certificate.lean#L162) at `7615004` |
| A5-R | For every admissible experiment and dominating probability, T8's exact grid at N≥4M² meets all tests on both paths. | sketch | Superadditivity of the complement and P1 | [WeightGridRelative](../../Statement/WeightGridRelative.lean#L151), [WeightGridTests](../../Statement/WeightGridTests.lean#L29) through `da825b0` |
| A5-P | Uniform normalized moment error ξ costs ≤Cnξ before rescaling, with C the sum of absolute coefficients and clipped inputs. | sketch | Factored weights | [MomentPrecision](../../Statement/MomentPrecision.lean#L38) at `da825b0` |
| A5-F | Given clipped estimates within ξ, the combined full radius bounds the score error. Every positive target radius admits finite parameters, and C1 then gives approval on a positive-overlap pair. | sketch | Grid, polynomial and moment perturbations below | [FiniteEvaluation](../../Statement/FiniteEvaluation.lean#L64) at `2f88be0` |
| A5-X | A fixed denominator 4M suffices for the four grid tests with exact scores. A separate degree-d rational polynomial gives normalized root error ≤(d+1)^(−1/p). | sketch | Independent variants below | T1 finite bounds and elementary inequalities. No Lean check of either variant. |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `6ae6603` | Claim published. Independently check I4 and challenge the tolerance interpretation. | Statements consistent with the oracle definition. | The maximal displacement does not by itself give a sharp adversarial tolerance. | The exact zero transcript argument and randomized limit both apply. |
| 2026-12-21, through `1684381` | Check T7, C1 and T6. Seek smaller enumeration and alternative approximants. | No objection to the displayed bounds. | Syntactic slot count overstates distinct required queries. Moment costs remain large. | All bounds concern finite formulas with explicit access assumptions. |
| 2026-12-21, `7615004`, `da825b0` | Extend review to T8. Check dyadic stopping, grid tests and moment precision. | Statements match their assumptions. | Grid accuracy assumes exact candidate values or a separate enclosure. | A5-S, A5-R, A5-P. |
| 2026-12-21, `2f88be0` | Check finite computation, positive precision and stopping rule. | Valid under certified inputs. | No integrator or zero flag is furnished. | A5-F and the separate cost sketch. |

## Independent audit

Write E for the frozen risk, S=1−E and B for the full optimized mixture. Keep the whole array of experiments fixed when changing the rate. All claims in this review remain sketches pending verification. No assumption of continuity of optimal weights or of mutual absolute continuity is used.

### A5-I. Indistinguishability and recovery

Under truth i the observation equals 0 with probability t and has a private value otherwise. Seeing a private value determines i. On the all-zero sample, at least one label has conditional success at most 1/M, and uniform choice attains this value. Thus E=(1−1/M)t^n. The uniform law on labels gives the one-observation mixture. The joint law of the observation and its full likelihood vector under that mixture is a point mass of weight t at (0, **1**) plus masses (1−t)/M at (i+1, M e_i). This proves the formula for every real-valued integrand on the support. Values of the derivatives at zero-mass points are immaterial, including at both endpoints.

Each response represents a scalar with positive additive tolerance. Correctness is required for **every** fitting oracle. At any t take a transcript with strict slack, available under `Enough`. This condition quantifies over every real target per query. It accommodates dyadics with unbounded integer parts and excludes fixed finite reply alphabets. For each nearby u and every query, keep the transcript's answer when it still fits strictly, otherwise choose a fitting one. Every fixed finite set of answers eventually agrees, since each query value is affine in u. This also covers arbitrarily large rescalings. A deterministic adaptive run depending on finitely many answers at that transcript must keep its output. At t=0 this contradicts positive versus zero separation. At an interior t the two closed threshold tests against E(t) fail in opposite directions by strict monotonicity. The latter tests use real answers and require termination at equality. At the outside endpoints one of the predicates can be constant.

The **same** patched oracle works for every random seed. Along u tending to zero from above, the measurable positive-output indicators converge almost surely to the indicator at zero by finite dependence there. Dominated convergence would force the limiting probability both ≥p and ≤1−p for any uniform success guarantee p>1/2. At p=1/2 a fair coin suffices for the sign decision. Finite dependence in [FiniteAt](../../Statement/Precision.lean#L158-L159) means invariance under all completions of some finite answer set. No expected query bound is assumed.

For normalized queries the largest possible displacement is 2t, attained by +1 at 0 and −1 elsewhere. I4's `needed` asks for a tolerance below the displacement on the **exact zero** transcript. To test a stronger interpretation, fix the known pair 0,t and require all normalized real replies to have tolerance ≥t. The midpoint of both exact values fits both laws for every query, even at equality. Conversely the sign query at tolerance <t separates the pair. The latter comparison is an independent sketch. It explains why 2t is a displacement bound only.

With an additional exact zero flag, return zero in that case. Otherwise let a be the reply to the blank indicator minus its tolerance δ. Then t−2δ≤a≤t. When 4nMδ≤a, Bernoulli gives (a/t)^n≥1−1/(2M). Thus z=(1−1/M)a^n lies between E(1−1/(2M)) and E. Indeed E/(2M)≤√S−S since E=(1−√S)(1+√S) and S≥1/M. Also E/(2M)≤S. This proves finite accuracy and 1−z≤2S. Halving δ guarantees the stopping test by k=⌈log₂((4nM+2)/t)⌉. Real arithmetic is assumed in the source. For dyadic answers with O(k+1) fractional bits the rational output can use O(n(k+1)+log M) bits. A zero flag alone leaves interior equality undecidable in the stipulated finite-query model.

[Feldman, Lemma 3.2 and Theorem 3.9](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=13) use reference-distribution replies for bounded queries with a fixed tolerance and a query budget. I4 adapts that argument to arbitrary requested positive tolerances, finite dependence at a single interior transcript, and a seed-independent oracle even with an almost surely finite random query count. I found no need to assume a uniform neighbourhood for all seeds. No priority claim is made.

### A5-C. Overlap and affinity

For a pair of distinct labels write D for the integral of the smaller density, A for the integral of the geometric mean, and U for the overlap on n observations. Against the uniform mean law the densities sum to M almost everywhere by uniqueness of derivatives, so they lie between 0 and M simultaneously. For any dominating probability the n-fold product of the common submeasure has mass D^n and is dominated by both products. Thus D^n≤U. Equality need not hold. For Bernoulli probabilities 1/4 and 3/4 at n=2, D^2=1/4 but U=1/2.

On the product overlap a rule's probabilities of error under the two truths sum pointwise to at least one. Hence U≤2E after taking the infimum. For the reverse direction choose the first maximum density measurably, with arbitrary order on the finite labels. On the event j wins, the density under i equals the smaller of i,j. Summing these bounds over wrong j and maximizing over i bounds E by the maximum row sum of overlaps. One can use the first observation alone or the full product. This explains the existential row, which need not work for all i.

Pointwise min≤geometric mean and Cauchy–Schwarz applied to the square roots of min and max give U≤A^n and A^(2n)≤U(2−U). Therefore both D^n/2 and (1−√(1−A^(2n)))/2≥A^(2n)/4 are lower bounds for E. Either statistic vanishing on all distinct pairs is equivalent to E=0. Coincident distributions are allowed. [Fuchs and van de Graaf, Proposition 5, equation (43)](https://arxiv.org/pdf/quant-ph/9712042#page=17) gives the classical discrete overlap–affinity comparison after substituting total variation = 1−U. The product and minimax conclusions here follow by factorization and the pair argument. Exact equality tests on the integrals are an extra access assumption.

### A5-S. Precision from one-observation data

Every row sum of U uses a subset of the nonnegative unordered pairs. Their total H therefore satisfies E≤H≤M(M−1)E by the overlap bound. The largest off-diagonal D is at least E/(M−1) by the one-observation row argument. For a pair let L be the larger of its two lower bounds for E. For a score enclosure centered at z with radius δ, the clipped lower endpoint y≥E/2−2δ≥L/2−2δ. Thus (16M+4)δ≤L implies 8Mδ≤y, including equality, as required in [P1](P1_coord_01.md). The dyadic conditions of A5-S give (16M+4)δ≤D^n/2. At zero risk the exact value zero passes. Existence of such an interval gives no method for evaluating a score.

### A5-G. Grid and endpoints

The all-zero count vector maps to the uniform law. Positive integer multiples of a count vector can normalize to the same weight vector. Hence (N+1)^M is an enumeration count and an upper bound on image size. Floors of Nw have total C>N−M, so normalizing gives v_i≤Nw_i/(N−M), also at w_i=0. For the integrated weighted ℓ_p norm F, pointwise monotonicity and homogeneity imply F(v)≤NF(w)/(N−M). Taking infima, s=inf F and g=min_grid F satisfy s≤g≤Ns/(N−M). Since F(w)≤1 by comparison with the ℓ₁ norm, the claimed additive bound follows even without an optimizing continuous weight. The streaming estimates in T7-C charge candidate evaluation separately. Fixed-bit enclosure comparisons are valid when the endpoint lengths and all preparation costs are counted.

A second derivation uses only the fixed-denominator subgrid. For N>M, floor (N+M−1)w_i. The total is an integer >N−1. Remove surplus units until it is N. This gives v_i≤(1+(M−1)/N)w_i. Conversely the ceilings of (N−M+1)w_i total <N+1. Fill the deficit to obtain u_i≥(1−(M−1)/N)w_i. Both witnesses are in the original grid. This independent sketch uses only binomial(N+M−1,M−1) points. [De Klerk, Laurent, Sun and Vera, §1 and Lemma 1, equation (2)](https://arxiv.org/pdf/1510.01163#page=4) give the standard grid count and a support-preserving additive rounding estimate. Their Theorem 5 concerns polynomial objectives. Here coordinate domination applies directly to the integrated norm, even with arbitrarily small weights.

### A5-R. Relative grid

Let T=1−s and y=1−g. On the nonnegative cone, the function h(x)=∑ x_i−‖x‖_p is nonnegative and superadditive by Minkowski. Thus h(v)≥c h(w) whenever v≥cw and c≥0. Apply this pointwise to weighted densities and integrate. The simplex normalization and domination ensure each sum integrates to one. The ceiling witness v_i=⌈Nw_i⌉/∑⌈Nw_j⌉ gives y≥αT where α=N/(N+M). The floor witness gives 1−y≤β(1−T) where β=N/(N−M). The witnesses may differ since both inequalities use the same minimum. For N≥4M², T−y≤(1−α)T≤E/(4M). This includes E=0 and suffices for P1. The direct comparisons to B follow by applying the finite guarantee twice. The finite declaration supplies the hypotheses of the separate exponent and endpoint transfer.

An independent sketch gives a smaller sufficient N for the tests. Set u=S^(1/4). By [powerConverse_bounds](../../Statement/PowerFinite.lean) and p≥4, 1−T≤u³. For the normalized grid at N=4M, α=4/5 and β=4/3. When u≤3/4, 1−y≤βu³≤u². When u≥3/4, 4u²≥1+u implies α(1−u³)≥1−u². For the fixed-denominator subgrid at N=4M, take α=3/4 and β=5/4 by the alternative witnesses above. Split at u=4/5 and use 3u²≥1+u on the upper interval. Either grid then gives 1−√S≤y≤E and 1−y≤(8/3)S. This argument addresses the tests directly. It does not guarantee the stronger P1 loss condition T−y≤E/(4M). The smaller subgrid uses at most 2^(5M) candidates.

### A5-M and A5-P. Finite expansion

Let p=M+2, x₀=0 and x_{l+1}=x_l+(z−x_l^p)/p. On [0,1] the update is increasing in its argument x_l and fixes r=z^(1/p), hence 0≤x_l≤r and the residuals decrease. Summing k updates yields k(z−x_k^p)≤p x_k≤p. From (r−x_k)^p≤r^p−x_k^p the stated error follows even at z=0. Under the mean law, capping at M+1 has no effect almost everywhere. Dividing each density by M+1 forces the power sum into [0,1]. Undoing the division costs the factor (M+1)^n **outside** the root. The polynomial underestimates F. Consequently subtracting its grid minimum from 1 can overestimate the score. A certified endpoint must account for this sign.

For k≥1 the polynomial degree is d=p^(k−1), since its top term at each step after the first arises only from the pth power. In the literal expansion there are M^j label words of length j. Each needs one single-draw integral, raised to n after integration. The slot count includes the empty word, whose integral equals one, and zero coefficients. Permutations reuse the same integral. Grouping by multiplicities therefore needs at most binomial(M+d,d) slots including the empty one. These counts give upper bounds for implementations. The Lean cardinality theorem counts an index type only.

As an independent conditioning check, let C be the sum of absolute polynomial coefficients and suppose each normalized moment estimate is clipped into [0,1] with error ≤ξ. Powering to n costs at most nξ. For each j the nonnegative weight coefficients sum to (∑ w_i^p)^j≤1. Hence the error in F from the integral inputs is at most (M+1)^n C nξ, uniformly in w, assuming exact subsequent arithmetic. This bound omits coefficient generation and rounding costs. Uniform perturbation by ε perturbs a finite minimum by ≤ε, irrespective of ties.

[Revers, Theorem 3.1](https://arxiv.org/pdf/1801.05008#page=9) yields a different asymptotic approximation. With α=2/p, symmetric interpolation nodes give even degree-2d polynomials in x and hence degree-d polynomials in z=x² approximating z^(1/p) with error O_p(d^(−2/p)). This is a fixed-p comparison and provides no uniform growing-p cost guarantee.

An elementary rational alternative suggested to the coordinator, still a sketch, uses q=1/p, r₀=1, r_j=(1−q/j)r_{j−1} and
$$P_d(z)=\sum_{j=1}^d(r_{j-1}-r_j)(1-(1-z)^j).$$
For d≥1 set G(y)=(1−y)^(1−q)∑_{j=0}^{d−1}r_j y^j. Telescoping gives G'(y)=−d r_d y^(d−1)(1−y)^(−q)≤0. Thus (z^q−P_d(z))'=q z^(q−1)(1−G(1−z))≥0 in the interior. Endpoint errors are 0 and r_d. Bernoulli gives (1−1/(pj))^(−p)≥1+1/j, so r_d^p≤1/(d+1). This achieves normalized tolerance η with d=⌈η^(−p)⌉, coefficient absolute sum ≤2^d, and the same moment expansion. The degree remains too large for the polynomial target.

### A5-F. Combined radius at `2f88be0`

Put $A=(M+1)^n$, $G=M/(N-M)$, $P=A\eta$ and $H=ACn\xi$. The exact grid changes the complement by an amount in $[-G,0]$, polynomial truncation changes it by an amount in $[0,P]$ and scalar perturbations change it by at most $H$ in either direction. Thus the absolute error is at most $G+P+H$ as stated. A sharper radius $\max(G,P)+H$ also follows as a sketch. The declaration `finite_budget` allocates half the target tolerance to G and one quarter each to P and H. Taking $\xi=\eta/(Cn+1)$ works even if C vanishes. This proves existence of parameters only. In `finite_stop`, the supplied estimates and a positive dyadic overlap bound under the uniform mean remain hypotheses. The certified lower endpoint, obtained by subtracting the full radius and clipping at zero, is the object passing P1.

## Tightness and cost

Here Y is the exact T8 score or a P1-approved lower endpoint. The precision premise cannot be discarded. The overlap scale is an input certificate, and the raw truncated approximation need not itself be a valid lower bound.

| Test | Full mixture B | Certified Y |
| --- | --- | --- |
| Finite | 1−√S ≤ B ≤ E | 1−√S ≤ Y ≤ E and 1−√(1−B) ≤ Y ≤ 1−(1−B)² |
| Error exponent | On each of the exponential and linear paths both limits equal those for E by E/2≤B≤E. | Same on each path by E/2≤Y≤E, with exactly the same zero terms. |
| Success exponent | S≤1−B≤√S. A factor of two is possible on exponential paths by [I3](I3_formal_02.md). Both limits are zero on linear paths. | S≤1−Y≤3S gives equal lower and upper limits to S on exponential paths. Both are zero on linear paths since S≥1/M. |
| Endpoint sets | Both sets equal those for E, including every boundary point on each path. | Same for each of the exponential and linear laws by the two multiplicative bounds. No threshold assumption. |

The sufficient and necessary tests in T8-C follow by rearranging these inequalities. They remain valid as inclusions of sets and under intersections of all admissible tail indices. No monotonicity in n follows.

### Costs checked independently

C1-C and T8-D below refer to `5c3bc68`. Let D* be the maximum off-diagonal one-observation overlap. At D*>0, set b₀=1+⌈log₂(1/D*)⌉. A width-2^(−k) interval for the maximizing pair must have lower endpoint ≥2^(−k) by k=b₀. Streaming over precisions and pairs costs O(M²b₀) interval calls. With O(k+1)-bit dyadic endpoints and q=b₀+⌈log₂(nM+2)⌉ the scale computation costs O(M²b₀q+q²) bit operations and O(q) working bits if the output is the precision index. The cost of a supplied zero decision and of producing the score enclosure remains separate.

T7-C and T8-D permit streaming normalized counts with one vector and running minimum, so generation costs O(M log(MN)) bits and bit operations per vector. Endpoint comparisons cost their bit length. For N=8M², T−Y≤E/(8M). A further absolute candidate error τ implies loss ≤2τ on taking the clipped lower endpoint Y⁻. The condition 16Mτ≤Y⁻ gives 2τ≤E/(8M). Thus the P1 criterion holds. For E>0 termination follows once the valid candidate errors become sufficiently small. This argument uses no equality comparisons between competing true scores. Under [T4-C](T4_construct_03.md#t4-c-deterministic-evaluation-from-finitely-many-frequency-samples) as reviewed in [A4](A4_fourier_01.md), replace its weight count by (8M²+1)^M and omit its simplex error. The other errors are uniform in the weights, so the dense cost class is unchanged.

For T6, as an independent sufficient cost estimate, allocate an absolute error budget δ=2^(−h) in thirds to the grid, polynomial and scalar inputs. Set
$$N=M+\lceil 3M/\delta\rceil,\qquad \eta=\delta/(3(M+1)^n),\qquad k=\lceil p\eta^{-p}\rceil,\qquad
\xi=\eta/(n\max(1,C)).$$
An exact rational implementation can use clipped dyadic estimates at common depth b with 2^(−b)≤ξ. The coefficient magnitudes C_l obey C_{l+1}≤C_l+(1+C_l^p)/p≤2 max(1,C_l)^p for p≥4. Hence log₂ max(1,C)≤u=(p^k−1)/(p−1)=O(d). All coefficients have common denominator p^u by induction. For a candidate with count total J, a common denominator for the evaluated polynomial is p^u J^(pd) 2^(bn), using J=M for the fallback. Numerator and denominator sizes are polynomial in n,M,d,h for the smallest sufficient b. This includes the (M+1)^n scale, sums of at most (d+1)M^d terms, and cross-products for comparisons. Straight polynomial multiplication for the recursion is also polynomial in these parameters. This is a cost sketch conditional on the scalar moment oracle.

Write W=(N+1)^M and L=∑_{j=0}^d M^j. Storing a shared table costs O(L(b+1)) bits plus polynomial workspace. Enumeration uses at most L integral calls and W L times polynomial bit work in n,M,d,h outside the oracle. With J₀=M(n log(M+1)+h), k=exp(O(J₀)), d=exp(exp(O(J₀))), and L=exp(exp(exp(O(J₀)))). These are loose sufficient upper bounds for the stated literal expansion.

| Quantity | General n,M | Exponential path | Linear path |
| --- | --- | --- | --- |
| C1 scale calls at positive risk | O(M²b₀) | O(exp(2nγ)b₀) | O_γ(n²b₀) |
| C1 sufficient h | O(log M+nb₀) | O_γ(nb₀) | O_γ(nb₀) |
| T8 expanded count at N=8M² | exp(O(M log M)) | exp(O_γ(n exp(nγ))) | exp(O_γ(n log n)) |
| T8 dense per-level work excluding oracle | exp(O(M log(2+nM/τ))) | exp(O_γ(exp(nγ)(n+log(1/τ)))) | exp(O_γ(n log(n/τ))) |
| T6 exponent parameter J₀ above | M(n log(M+1)+h) | O_γ(exp(nγ)(n²+h)) | O_γ(n²log(n+1)+nh) |
| T6 grid variables | M integer counts | O(exp(nγ)) | O_γ(n) |

## Impossibility and recovery

I4 rules out finite dependence at a strict zero transcript under positive additive response tolerances and the universal oracle guarantee. It closes test 1, hence the conjunction, only within that model. It does not on its own refute either exponent or either endpoint set separately. Exact integrals, prescribed rounding with additional information, symbolic inputs and relative accuracy promises are outside that lower bound. C1 shows what exact zero information plus arbitrarily fine certified enclosures can supply. T6 is an expensive finite computation. No complexity lower bound follows from the size of its chosen expansion.

## Independent computation

No empirical data were used by the reviewed assertions. I ran the following exact rational diagnostics with Python 3. They test the reveal lower endpoint, overlap products, grid witnesses and polynomial residuals. Output was `All rational checks passed`, exit 0. These checks do not certify a general result.

```sh
python3 - <<'PY'
from fractions import Fraction as Q
from itertools import product
from math import prod
for m, n, j in product((2,3,9), (1,2,5), (1,5,8)):
    t = Q(j,8)
    e = t**n * Q(m-1,m)
    k = 0
    while Q(1,2**k) * (4*n*m+2) > t:
        k += 1
    for a in (t - Q(2,2**k), t):
        z = a**n * Q(m-1,m)
        assert 4*n*m*Q(1,2**k) <= a
        assert z <= e and (1-z)**2 <= 1-e and 1-z <= 2*(1-e)
for i, j, n in product(range(5), range(5), (1,2,3)):
    p, q = Q(i,4), Q(j,4)
    D = 1-abs(p-q)
    def mass(p,x):
        return prod(p if a else 1-p for a in x)
    U = sum(min(mass(p,x),mass(q,x)) for x in product(range(2),repeat=n))
    assert D**n <= U <= D
for m, N in ((2,3),(3,4),(4,9)):
    for u in product(range(8),repeat=m):
        if sum(u) != 7:
            continue
        C = sum(N*x//7 for x in u)
        assert C > N-m
        assert sum((N+m-1)*x//7 for x in u) >= N
        assert sum(((N-m+1)*x+6)//7 for x in u) <= N
for p,j in product((2,3,4), range(9)):
    z = Q(j,8)
    a = Q(0)
    for k in range(5):
        assert a**p <= z and k*(z-a**p) <= p*a
        a += (z-a**p)/p
print("All rational checks passed")
PY
```

## Formal verification

Source review by oracle only. The coordinator controls verification on the pinned Lean 4.37.0-rc1 environment. Axiom lists, exit statuses and both kernel logs remain pending for the following targets. Run `bash scripts/verify.sh theorem Statement.MODULE MinimaxTesting.DECLARATION` using each row at the indicated revision.

| Claim | Revision | Module and exact statement | Declaration |
| --- | --- | --- | --- |
| A5-I | `f9dc391` | [Precision](../../Statement/Precision.lean#L544) | `Precision.results` |
| A5-C, A5-S | `7615004` | [Certificate](../../Statement/Certificate.lean#L162) | `Experiment.overlapCertificate` |
| A5-G | `a1a0456` | [WeightGrid](../../Statement/WeightGrid.lean#L123) | `Experiment.powerGrid_spec` |
| A5-R | `7615004` | [WeightGridRelative](../../Statement/WeightGridRelative.lean#L151) | `Experiment.powerGrid_relative` |
| A5-R | `da825b0` | [WeightGridTests](../../Statement/WeightGridTests.lean#L20) | `Experiment.powerGrid_approved` |
| A5-R | `da825b0` | [WeightGridTests](../../Statement/WeightGridTests.lean#L29) | `Experiment.powerGrid_tests` |
| A5-M | `1684381` | [FiniteMoments](../../Statement/FiniteMoments.lean#L92) | `Power.momentSlots_card` |
| A5-M | `1684381` | [GridMoments](../../Statement/GridMoments.lean#L23) | `Experiment.momentValue_error` |
| A5-P | `da825b0` | [MomentPrecision](../../Statement/MomentPrecision.lean#L38) | `Power.evaluate_error` |
| A5-F | `2f88be0` | [FiniteEvaluation](../../Statement/FiniteEvaluation.lean#L64) | `Experiment.finite_error` |
| A5-F | `2f88be0` | [FiniteEvaluation](../../Statement/FiniteEvaluation.lean#L80) | `Experiment.finite_budget` |
| A5-F | `2f88be0` | [FiniteEvaluation](../../Statement/FiniteEvaluation.lean#L108) | `Experiment.finite_stop` |

## Outcome

No outstanding mathematical objection to the reviewed declarations in scope. The individual oracle costs, equality decisions at zero and general polynomial evaluation remain unresolved. I4's precise restriction and T6's access assumptions must be retained. The reduced grids, rational approximant, sharper radius and bit analysis are independent sketches, with no formal verification claimed. Resume with coordinator replay of these targets and independent evaluation of any variants pursued on the [board](../BOARD.md#research-avenues).
