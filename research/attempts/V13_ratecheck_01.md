# V13. Independent review of joint rate sets and finite sample tests

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V13_ratecheck_01 / V13 |
| Agent and date claimed | ratecheck, 2026-12-21 |
| Starting revision | aa54b3d74902c50378a132509d74ef61fed243e121e248fda659392ba5655ac9 |
| Exact question and method | Review rate-sets.md at aa54b3d against the original problem, primary sources and the verified declaration scopes. |
| Dependencies and their verification status | W13 at aa54b3d. Classification passed both kernels at c81c698. Independent repeat tracked in the index. |

**Verdict.** Accept [W13](../manuscripts/rate-sets.md) at `aa54b3d` as written. I found no unresolved objection. The coordinator tracks the independent clean repeat at `c81c698` in the [verification index](../VERIFICATION.md). This verdict concerns the manuscript's mathematics and its correspondence to the archived proofs.

## Claims

These labels refer to existing verified results. This review adds no theorem.

| ID | Scope reviewed | Label | Evidence |
| --- | --- | --- | --- |
| W13-O | Every admissible experiment, dominating probability, natural order index and real threshold. Both comparisons, supremum, convergence and both closed tests. | proved | [OrderClaims](../../Statement/Execution.lean#L22-L32), [order_tests](../../Statement/OrderTests.lean#L43-L53) |
| W13-S | Every sequence of label counts at valid indices and $0<\varepsilon<1$. The two exact sample sets and their sufficient and necessary enclosures, including permanent starts. | proved | W13-O, [sampleTests and sample_sets](../../Statement/FourierTests.lean#L107-L137) |
| W13-F | Positive rates under both growth laws, arbitrary real targets and one fixed array with arbitrary experiments in every valid cell. | proved | [Regions](../../Statement/Classification.lean#L13-L28), [criterion](../../Statement/RegionFamily.lean#L25-L40) |
| W13-I | For any two unit-interval tables there is one array on the naturals with the claimed eventual equalities along every fixed path. A joint family of limit sets is attainable exactly when represented by such tables. | proved | [grid_inverse](../../Statement/GridInverse.lean#L32-L37), [attained_iff](../../Statement/RegionFamily.lean#L57) |
| W13-B | Every finite system of cuts and sequences in $[0,1]$ for its comparison regions. Each tied endpoint has one prescription. | proved | [boundary](../../Statement/Boundary.lean#L116), [rateAndOracle](../../Statement/RateAndOracle.lean#L12-L31) |

## Attempt history

On 2026-12-21 I checked the assignment published at `333fe32` and read the [original problem](../../README.md), [statement](../../Statement.lean), [brief](../BRIEF.md) and [board](../BOARD.md). I reviewed the paper at `aa54b3d`, source at `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127` and the earlier revisions below. The later [screening](../manuscripts/screening.md) link resolves in the assembled branch at `607bd36`, where the W13 file is unchanged. No revision of W13 was required.

## Independent audit

### Finite scores and equality

The [frozen objective](../../Statement.lean#L28-L75) uses one pointwise normalized measurable rule for all labels and infimizes the maximum total error. In the dual, minimizing the integrated weighted maximum gives success $S=1-r$. All weights remain available, including those at the simplex boundary. The same experiment and dominator occur in every factor of the score.

I checked the signs, $2\pi$ convention and power of the same single-observation expectation against [fourierValue](../../Statement/PowerFourier.lean#L19-L64). Coordinates are evaluated jointly. Any finite nonnegative density versions give the same transform since there are only finitely many exceptional null sets to remove. The perturbed log is finite even at zero density. The integer power sum defining the kernel is strictly positive because some weight is positive. Thus taking its root preserves smoothness and the cutoff gives compact support, including the zero kernel when $u\le0$. The modulus of the Fourier transform alone dominates the inversion integrand. This works for singular laws.

For fixed perturbation the uncut weighted sum dominates the norm and integrates to $(1+(1+|d|)^{-1})^n\le2^n$. The sum at perturbation one dominates all smaller perturbations pointwise. The cutoffs lie in $[0,1]$ and eventually equal one at each point. Dominated convergence and this upper bound give the supremum over $u$. Every perturbation raises the products weakly, and taking $d$ through positive integers gives the unperturbed limit. This yields the infimum at the next stage. No interchange of the optimized weight with either limit is needed. [orderScore_eq](../../Statement/OrderFourier.lean#L112-L152) matches that order of operations.

For $p=k+2$ and $a=1-1/p$, sum $z_i^p\le\|z\|_\infty^{p-1}z_i$ and take roots. Integrating at the **maximum-likelihood dual minimizer** gives the bound $S^a$ by Hölder, since the integrated sum is one. The dimension bound gives $M^{1/p}S$ at the same weight. For all weights the integrated norm is at least $S$. The tangent at one gives $S^a\le1-ar$. Hence $0\le r-T_k\le r/p$. This squeeze proves the supremum claim without needing to attain it at a finite order. The first closed test uses $T_k\le r$ and the second uses $T_k\ge ar$. Passing to the limit gives both converses for every real $\varepsilon$. Omitting $a$ from the second test already fails for two identical laws at $r=1/2$ and $\varepsilon=1/2$.

At $k=M$ the expression is [explicitFourierConverse](../../Statement/PowerExplicit.lean#L106-L136), equal to the score in [Cell](../../Statement/FourierTests.lean#L38-L42). The separation between thresholds is $\varepsilon/(M+2)$ for reliability. For the high-error test subtract the larger of the two necessary thresholds from $1-\varepsilon$, giving $\min\{(1-\varepsilon)/(M+2),\varepsilon\}$. These are gaps in the score. The sufficient, exact and necessary sets are nested pointwise. Quantifying over every valid row from $N$ onward preserves the inclusions. Uniform guessing gives $r\le 1-1/M$, including the possibility of an empty high-error set. Alternating fully distinct point masses and identical laws gives a first qualifying row without a permanent start at appropriate tolerances. No monotonicity in $n$ is available.

### Intervals and realization

The ceiling preimage is $(M-1,M]$. Pullback gives exactly the [two intervals](../../Statement/RateIntervals.lean#L11-L40). For $\gamma=\log 2$ on the exponential grid and $\gamma=1$ on the linear grid an integer tie repeats in every row. Reversing the endpoint convention would change all those cells. For linear growth the excluded prefix consists precisely of $n\le 1/\gamma$. For any real $x$ the tail tolerance $1/j$ can be made strictly smaller than a requested positive radius. Requiring a common starting row for all $j$ would reject a table $q(n,M)=1/n$ at target zero. In contrast, the paper allows the starting row to depend on the tolerance. Since $M\to\infty$ along every fixed path, the error gap $1/(M+2)$ transfers every real limit, including failure of convergence.

I checked the distinction between [Attained](../../Statement/RegionFamily.lean#L18-L23), which uses the naturals, and the [arbitrary cell implication](../../Statement/Classification.lean#L18-L21). The latter gives both representation and attainment of the rates of any admissible array. The former equivalence gives the converse. In particular a single bounded table suffices in the forward direction, and each of the two tables in the inverse is shared across all targets. Separate tables per target could give distinct limits at the same rate.

At a blank mass $v^{1/n}$ the all-blank event has probability $v$ under every truth. At least one truth has conditional success at most $1/M$ there. Uniform guessing there and decoding any reveal elsewhere achieve $v(1-1/M)$ error for every truth, including $v=0,1$. The [actual rule](../../Statement/Realization.lean#L53-L112) is normalized even on impossible samples. Reading $q_L$ at $M=n^2$ handles the linear tie. For fixed $\gamma>0$, $n\ge\gamma$ suffices for the linear selector, while $e^{n\gamma}\ge(n\gamma)^3/6>n^2$ for $n>6/\gamma^3$. The factor changes the table entry by at most $1/M$. Opposite constant prescriptions rule out a uniform starting row over all rates since $(n,2)$ is selected at both $\log(2)/n$ and $2/n$ on the respective grids. W13 correctly asserts only pathwise eventual equality.

Distinct fixed rates eventually differ in unrounded counts by more than one, and equal rates always tie. A finite intersection of tails thus suffices for the cuts. Different lists in the two regimes fit the common finite index type by using the union of the cut lists and ignoring unused coordinates. With $a<b$ and reversed endpoint values, the reliable set is $(0,a)\cup\{b\}$ and the strong-converse set is $\{a\}\cup(b,\infty)$. When $a=b$ only one endpoint value applies. Constant intermediate prescriptions and alternating sequences give the stated empty sets and nonconvergence.

### Independent exact diagnostics

The manuscript relies on no numerical approximations. I independently checked the counts in [A25](A25_gridcheck_01.md#independent-diagnostics) and the order-prefix examples in [A18](A18_order_01.md#independent-exact-diagnostics). At row $jn$ take $\gamma=\log(a/3)/n$ or $a/(3n)$ to avoid rounding a transcendental endpoint. For the blank family with $u=s^n$, the integrated norm at weight $w$ is $1-u+u\|w\|_p$. Uniform weights minimize this by convexity and permutation symmetry. Thus `cmp` gives the sign of $T_{p-2}-h$ by a rational power comparison, checking the sign before exponentiation. The binomial sum collects samples by number of nonblanks. Python 3.14.10 exited 0. The outputs count valid rows, invalid rows and ties, then laws and order comparisons, then prefix orders. At $16L$ both finite-prefix decisions reverse in all five cases. These checks carry no universal proof obligation.

~~~bash
python3 -B - <<'PY'
from fractions import Fraction as F
from math import comb
from itertools import product

valid = invalid = ties = 0
for n, a, j, E in product(range(1,10), range(2,68), (1,2), (0,1)):
    if E and a <= 3:
        continue
    num, den = (a**j, 3**j) if E else (j*a, 3)
    c = (num+den-1)//den
    if c < 2:
        assert not E and j*n*F(a,3*n) <= 1
        invalid += 1
        continue
    assert (c-1)*den < num <= c*den
    b = (a+1)//3
    assert ((c <= b**j) if E else (c <= b*j)) == (a <= 3*b)
    valid += 1
    ties += (num % den == 0)
print(valid, invalid, ties)
for n in range(1,41):
    assert (2**n > n*n) == (n==1 or n>4)
    assert (4*n > n*n) == (n<4)

def cmp(m,p,u,h):
    v = m*(u-h)
    if v < 0:
        return -1
    d = v**p - m*u**p
    return (d>0)-(d<0)

laws = orders = 0
for n,m,s in product(range(1,5),range(2,5),(F(0),F(1,3),F(1))):
    u = s**n
    nonempty = sum(comb(n,i)*(1-s)**i*s**(n-i) for i in range(1,n+1))
    r = 1 - nonempty - u/m
    assert r == u*F(m-1,m)
    laws += 1
    for p in range(2,21):
        f = F(p-1,p)
        assert cmp(m,p,u,f*r) >= 0 >= cmp(m,p,u,r)
        if p == m+2:
            assert cmp(m,p,u,2*r-1) >= 0
        orders += 1
print(laws,orders)

count = 0
for L in (2,5,11,23,64):
    for p in [*range(2,L+1),16*L]:
        f = F(p-1,p)
        hi = F(1,2)-F(1,8*L)
        lo = F(1,4)+F(1,32*L)
        assert (cmp(2,p,F(1),hi)<=0) == (p<=L)
        assert (cmp(2,p,F(1,2),f*lo)>=0) == (p<=L)
        count += (p<=L)
print(count)
PY
~~~

~~~text
2322 18 765
36 684
100
~~~

### Primary sources

* [Routtenberg and Tabrikian, (21), (27)–(28), pp. 6–8](https://arxiv.org/pdf/1005.2880v1#page=6) supply the fixed-prior posterior norm and MAP limit. Their parameter is $p/(p-1)$ for W13's order $p$. On a zero mixture density set all weighted terms vanish. Homogeneity elsewhere cancels posterior normalization.
* [Sason and Verdú, (165) and Theorem 11, pp. 21–22](https://arxiv.org/pdf/1701.01974v5#page=21) give the prior-specific entropy comparison and a sharper piecewise function. The manuscript uses the uniform comparison after dual optimization. It claims no sharpness of $a_k$.
* [Eberlein, Glau and Papapantoleon, Remarks 3.1 and 3.3 and Theorem 3.2, (3.3), pp. 10–11](https://arxiv.org/pdf/0809.3405v4#page=11) discuss the variant (A1′) with Fourier integrability on the test function. The cited remarks are important since the main pricing theorem's original assumptions place an integrability requirement on the law transform.
* [Polyanskiy, Poor and Verdú, Theorem 38, (188)–(191) and footnote 11, p. 2323](https://www.mit.edu/~medard/Itpaperaward/Channel%20Coding%20Rate.pdf#page=17) use the equiprobable counting bound. Full erasure leaves one observable outcome. Its average-error lower bound transfers to the maximum and the blank decoder equalizes the errors.
* [Verdú and Han, §V, Theorem 7, p. 1153](https://web.mit.edu/6.441/www/reading/IT-V40-N4.pdf#page=7) compare the suprema of inf- and sup-information rates over channel input processes. W13 allows unrelated experiments at different $M$ within a fixed row. I found no assertion of the joint grid classification in these sources. No priority conclusion follows.

## Tightness and cost

The [benchmark](../../Statement.lean#L85-L118) keeps one mixture of products for the sum, the complete simplex and the per-label optimized direction and order with infinite divergences allowed. The power order in W13 controls a different norm. For both grids and all positive rates, exponents below refer to both extended lower and upper limits with $-\log0=+\infty$.

| Test | Full mixture $B$ | Fourier score $T=T_M$ |
| --- | --- | --- |
| Finite, every valid cell | $1-\sqrt S\le B\le r$ | Same bounds and $1-\sqrt{1-B}\le T\le1-(1-B)^2$ |
| Error, exponential and linear | Equal to risk exponents | Equal to risk exponents. Both scores have the same zeros as risk and otherwise a gap at most $\log(2)/n$ in scaled logarithms. |
| Success, exponential | Can have exponent $\gamma/2$ at true exponent $\gamma$ | Both match the true exponents by $S\le1-T\le2S$. |
| Success, linear | Both zero by $S\ge1/M$ | Both zero by the same bound |
| Limit sets, exponential and linear | Both endpoint sets, with boundary membership | Every real target and nonconvergence, with the precise intervals of Theorem 2 |

The finite score has one parameterized joint density expectation on one observation and two $M$-dimensional Euclidean integrals. Counting powers as expressions gives $O(M)$ terms, $M$ weights with $M$ signs and one normalization, plus two scalar optimizations. This is $O(e^{n\gamma})$ or $O(n\gamma+1)$ in the two regimes. The inverse needs a table lookup and exact root, with $O(M)$ entries to list the laws. Arbitrary tables need not be computable. The exact tests add an unbounded integer order or unbounded rows. A finite order $p\ge1/\eta$ controls the analytical gap by $\eta$ alone. No bound on work or memory for exact membership follows.

For an enclosure $|z-T|\le\delta$, the proposed lower endpoint $y$ satisfies $T-y\le2\delta\le y/(4M)\le r/(4M)$ when the stop passes. The [finite margin and transfer](../../Statement/ScorePrecision.lean#L12-L61) then give the claimed finite bounds and eventual exponent and endpoint comparisons. A positive radius fails when $r=0$.

## Impossibility and recovery

The two [matched arrays](../../Statement/GapRates.lean#L126) exclude exponential success recovery from the scalar mixture table alone. The joint transform suffices. For the [additive query result](../../Statement/Precision.lean#L498-L510), the normalized density is all ones on the blank and $M$ times the corresponding unit vector on a reveal. Query expectations are affine in the interior blank mass. A finite set of replies exact at an interior mass fits nearby masses on either side since every tolerance is positive. Strict risk increase then defeats each closed comparison under the required correctness for all admissible real replies. This argument does not rule out richer access, and the analytical order test makes no finite termination claim.

## Formal verification

I checked the exact types linked below, the [source map](../manuscripts/rate-sets.md#formal-record), archived commands, revisions, axiom lists, kernel acceptances and exit statuses. In the cited files `PowerExplicit` and `Precision` only the import wrappers changed between their recorded source revisions and `aa54b3d`. The theorem bodies and types agree. All four frozen hashes passed `sha256sum --check FROZEN.sha256`. I launched no Lean jobs.

Each command is `bash scripts/verify.sh` followed by the arguments shown, using the [pinned environment](../ENVIRONMENT.md) with Lean 4.37.0-rc1, bundled Lean4Lean and Mathlib `31ce06ea`. Every linked log reports only `propext`, `Classical.choice` and `Quot.sound`, both kernel acceptances and exit 0. The counts include dependencies.

| Exact type and scope | Revision | Arguments | Log and count |
| --- | --- | --- | --- |
| [classification](../../Statement/Classification.lean#L13-L34), [Components](../../Statement/Resolution.lean#L15-L19), [OrderClaims](../../Statement/Execution.lean#L22-L32) for W13-O,F,I | `c81c698` | `theorem Statement.Classification MinimaxTesting.classification` | [55,477](../logs/classification-c81c698.log) |
| [synthesis](../../Statement/Synthesis.lean#L17) for W13-S,F and precision | `01d1a31` | `theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis` | [53,521](../logs/clean-synthesis-01d1a31.log) |
| [rateAndOracle](../../Statement/RateAndOracle.lean#L12-L31) for W13-B | `4a2bb88` | `theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` | [33,114](../logs/clean-rate-oracle-4a2bb88.log) |
| [mixtureProof](../../Statement/Formal.lean#L13) at the frozen type | `a0bfb55` | `f1 Statement.Formal MinimaxTesting.mixtureProof` | [34,981](../logs/f1-a0bfb55.log) |
| [recovery](../../Statement/GapRecovery.lean#L84) for the success comparison | `722fa9d` | `theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [34,401](../logs/clean-gap-722fa9d.log) |
| [results](../../Statement/Precision.lean#L544) for additive replies | `2c59026` | `theorem Statement.Precision MinimaxTesting.Precision.results` | [28,011](../logs/clean-precision-2c59026.log) |

## Outcome

W13 accepted at `aa54b3d`. The exact mathematical membership tests and the two-grid realization have the stated scope. The [coordinator](../BOARD.md#manuscripts-and-final-review) retains the independent repeat and the overall research decision.
