# V10 · Independent review of the deterministic query lower bounds

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V10_referee_10 / [V10](../BOARD.md#work-available) |
| Agent and date claimed | referee, 2026-12-21 |
| Starting revision | `84431f9969b7edbaa182b34eda0cbff36f7e24b37d30edb6c3486ab18c287ee4` |
| Exact question and method | Review [query-cost.md](../manuscripts/query-cost.md) against the six scopes of CostObstruction, the mathematical brief and primary sources. Reconstruct the proof, try to disprove it, run independent exact checks and recheck revisions. |
| Dependencies and their verification status | [CostObstruction](../../Statement/CostObstruction.lean#L258-L270) at `e6d5475` passed [both kernels](../logs/cost-obstruction-e6d5475.log). See [W10](W10_cost_01.md) and [A11](A11_cost_02.md). |

**Verdict.** Accept `5c9de2f88285014b8329facd4c6b2d7a06fde1548f5d1150060320d6d8985f95` for the six stated scopes. The coordinator's clean repeat is separate. There is no unresolved mathematical objection.

## Claims

The labels below refer to the existing verified conclusions. $R$ is the [frozen unrestricted risk](../../Statement.lean#L28-L75), $T$ the optimized power score for $p=M+2$ against the mean one-observation law. The links give the exact hypotheses and types, including all field and budget restrictions. Matching means equality to uniform on any two word coordinates, including the same coordinate twice.

| Claim ID | Reviewed scope | Label | Argument or evidence |
| --- | --- | --- | --- |
| W10-W | [WordResults](../../Statement/CostObstruction.lean#L21-L78), Lemma 3. Under (6) any depth-$k$ affine tree has a common output on uniform words and a matched law with a difference of at least $1/(8t!)$ in the probability of zero agreements. | proved | Projection, correction and adaptive trace below |
| W10-M | [MaskResults](../../Statement/CostObstruction.lean#L86-L113), (2)–(4), Proposition 2. Translated experiments have affine queries and uniform optimal weights. The separated masks exist at $M\ge4q^6$ and yield the intersection series at $p=0$ or $p\ge1$. | proved | Direct reduction to sample masses |
| W10-B | [BinarySampleResults](../../Statement/CostObstruction.lean#L121-L159). For these masks under (6), $n=2$, $\rho=1/2$, the risk gap is at least $1/(32q^2t!)$. For $M>80q^2t!$ an estimate misses both targets by more than $1/(4M)$ on one input. Includes arbitrarily large $M=q^8$ at every fixed integer degree $a\ge1$. | proved | Gap and strict error test below |
| W10-H | [TailResults](../../Statement/CostObstruction.lean#L167-L187). For matched laws (9) controls every higher intersection. For $n\ge2$, $m\ge2$, $m^2\le q$ and $\rho=mq^2/(n+mq^2)$ the normalized remainder in (12) is in $[0,9/m]$. | proved | Conditional pair count and factorial tail |
| W10-R | [RelativeResults](../../Statement/CostObstruction.lean#L195-L224), [RelativeHard](../../Statement/MaskRelativePaths.lean#L21-L38). Includes (1) for every experiment and Proposition 5. Every real-output tree within Theorem 1's relative budget fails both relative tests on some matched law at $\varepsilon_t=1/(128t!)$. | proved | Degree chosen before tolerance |
| W10-A | [AbsoluteResults](../../Statement/CostObstruction.lean#L232-L254), [Difficult](../../Statement/AgreementPaths.lean#L20-L32). Every real-output tree within Theorem 1's absolute budget fails both absolute tests on some matched law. Proposition 4 retains (11) for all matched laws of its design despite (10). | proved | Public estimate and both growth paths checked below |

## Attempt history

| Date and manuscript | Step | Objection and disposition |
| --- | --- | --- |
| 2026-12-21, `84431f9` | Compared all six propositions, nested definitions, theorem anchors and the proof with the manuscript. Checked primary sources. | The cited similarity paper states its approximation theorem, but an inequality in its proof fails. Suggested limiting the comparison to its input model. No W10 result uses that paper. |
| Same, `f396b43` | Reviewed the revised p. 6 citation. | Algorithm 1 explicitly receives the finite component distributions. Issue resolved. |
| Same, `5c9de2f` | Rechecked the change from a two-sided to a one-sided bound on the extending vector and every later use. | Both versions follow from the extension, with the revised bound exactly the one used in Lean. Positivity, total mass, the two-draw gap and the estimates downstream are unchanged. No other manuscript differences since `84431f9`. |

## Independent audit

### Information and minimax objective

I tested whether the oracle could reveal a hidden word mass through a likelihood ratio, whether zero masses could leak the support, and whether a prior was fixed in the decision problem. At each informative positive atom, division by the mean mass cancels the unknown factor. The resulting vector is constant in $P$ there. Values on null atoms drop out even if the chosen version changes. The blank term and every coefficient in (3) are thus public for a fixed integrand. This covers exact unbounded choices of finite real coefficients, including queries using the observation itself. It would fail for an oracle offering the raw hidden masses as arguments of the integrand.

In the dual formula the vector of weighted densities times the reference sample mass equals the vector of weighted sample masses. The equality also holds at reference nulls since each sample law is dominated. Translation permutes observations and labels, and the objective is convex on the full simplex. Averaging over all translations therefore certifies the uniform optimizer, even against weights on the boundary. The weighted sum integrates to one, so subtracting the optimized norm leaves the deficit $g_p(s)$ times common mass divided by $M$. For different shifts a repeated intersection would force equal differences between distinct encoded symbols. Both sides of the corresponding sum equality lie below $M$, and division by $2q^4$ recovers index sums and sums of squares. These determine the unordered pair, ruling out the repeated intersection. Only all-equal shifts contribute. The $M$ choices cancel $1/M$ exactly once, leaving the factor $q^{-j}$ for $j$ informative observations. This accounts for $p=1$, the flag $p=0$, $q=1$, and the two endpoints of $\rho$. For (1), the maximum is below the power norm at every weight. Evaluating the upper interpolation bound at the minimizing weight for the maximum gives $1-T\le(1-R)^{1-1/(M+2)}$. The tangent at one gives the stated relative inequality, including $R=0$.

### Constructing a matched law

The polynomial family has exactly $q^t$ words by uniqueness of interpolation, including after permuting symbols separately at each coordinate. Two distinct polynomials agree at fewer than $t$ positions. For the polynomial pair the partial inclusion-exclusion sum through $t-1$ thus needs only the correction from an identical pair. For uniform words the next two partial sums straddle the truth. After multiplying the signed difference by $t!$, the lower bound is at least $(3/4)(1-1/3-1/4)=5/16$ and the upper bound is one. This checks both parities in (7).

A possible failure of (8) would be a high-order interaction with large variance under the shared permutations. The single-coordinate kernel is the orthogonal projection off constants under the uniform symbol law. The product kernels are mutually orthogonal projections under uniform words. For an arbitrary word law the associated form is still nonnegative by the reproducing identity. Summing all subprojections on a block of at most $t$ coordinates gives expectation one under two independent polynomial words. The constant consumes that entire mass. For a larger set of size $s$, keep $s-t$ factors fixed and sum over subsets of the other $t$ positions. The block indicator then has expectation $q^{-t}$, which cancels $q^t$. The remaining factors are bounded in absolute value by $(q-1)^{s-t}$. The uniform permutation covariance is exactly $C(a,b)C(u,v)/(q-1)$, since its off-diagonal value is the negative of its diagonal value divided by $q-1$. Multiplication over coordinates gives the coefficient bound $(q-1)^{-t}$ after division by $(q-1)^s$. Centering removes the constant projection. The sum of the remaining energies is at most $U(h^2)$.

A bound on average discrepancy alone would allow a discontinuous next query to distinguish every reply. On the path taken at $U$, the coefficient span enlarged by the constant and all pair indicators has dimension $D\le k+1+q^4$. The determinant argument bounds every coordinate in an extremal basis by $U|h|$. Off the discarded set this gives $\sup_G|h|\le (D/\eta)U|h|$. Multiplying by $U|h|$ yields the claimed second moment bound. The restricted space may have smaller dimension than $D$, which only decreases the sum of the variances. Selecting one permutation and applying Cauchy–Schwarz gives $c=D\sqrt{\delta/\eta}\le\eta$ by (6). For the extension in the [correction lemma](../../Statement/PositiveCorrection.lean), $\alpha(x)\le cU(x)$ suffices. On $G$ the numerator of $P$ is at least $A(x)$ and on its complement at least $U(x)$. The constant test normalizes $P$ and the pre-extension discrepancy on that same test gives $A(G)\ge1-\eta-c$. The shared submeasure has mass at least $(1-\eta-c)/(1+c)$. Hence total variation is at most $3\eta$. Changing both independent draws costs at most $6\eta=1/(8t!)$ in the event probability. Exact matching along the reference path forces identical branching through early stopping as well. The [tree type](../../Statement/AgreementTrace.lean#L17-L31) allows arbitrary real continuations.

### From the hidden event to errors

For matched words $\mathbb E K_2=1$ gives $u_2(0)=Z$. Fixing the first word, each distinct pair of its entries survives $\ell$ further draws with probability $q^{-2\ell}$. The entry pairs need no independence from each other. This controls all orders through $0\le g_p(s)\le\binom{s}{2}$ and does not equate $u_2(p)$ to $Z$ at positive order.

* With two observations and $\rho=1/2$, the $Z$ coefficient is $1/(4q^2)$. For general $n$ at $\rho=1/(2n)$ it is at least $1/(32q^2)$. The remainder lies in $[0,q^{-3}]$, so the difference of two remainders costs at most $q^{-3}$. Taking $q\ge512t!$ yields (10). The strict size cutoffs $80q^2t!$ and $1280q^2t!$ make the respective gaps exceed $5/(2M)$. One common real answer therefore misses $R$ by more than $5/(4M)$ on one input. The same answer on the same input misses $T$ by more than $1/(4M)$ by (1). At the general-$n$ rate, $A\ge1/4$ and $1-A\ge1/32$, hence $R-A\le2/q^2\le A(1-A)$, exactly the rearrangement needed for the square-root bound.
* For the relative design divide the series by $w$ and put $r=mq$. The two low terms total at most $4/r^2+4q/r$. Each remaining term beyond order two is bounded by $(m/q)^\ell/(\ell+2)!$ from the falling factorial ratio and the entry-pair estimate. Their sum is at most $m/(3q)$, including an empty tail for $n=2$. At $m=288t!$, the normalized error is at most $4\varepsilon_t$ on each input. The original gap of $16\varepsilon_t$ leaves at least $8\varepsilon_t$. Since each risk is at most $w$ and $M\ge128t!$, missing one risk by more than $3\varepsilon_t w$ entails both strict relative errors. The all-blank event gives the claimed public floor for every law, independent of matching.

Expanding the Lean definitions gives $t=32a+1$ and $L_a=4t^2+1361t!+18(48t!)^3+4$. The relative floor adds $(288t!)^2$ inside the parentheses before doubling and taking the eighth power. Bertrand's interval with the largest $j$ such that $(2j)^8\le M$ gives $q^8\le M<(2q)^8\le q^{16}$ even at the integer endpoints. Thus $k+q^4+1\le3q^{16a}$ and the spare factor $q$ in $q^t$ covers the remaining constant. The two-observation subsequence uses $t=16a+1$ because $M=q^8$ there. For both ceiling paths $M_n\ge n\gamma$ and eventually $M_n\ge\max(2,1/\gamma)$, so $n+M_n\le M_n^3$. Degree $3a+1$ works also at $a=0$. Each design precedes the tree. The failing law may depend on the tree and the cell.

### Primary sources

* [Hinrichs, Novak and Woźniakowski, p. 3, (1) and the following definition](https://arxiv.org/pdf/1106.2945#page=3) permit adaptive linear information with arbitrary postprocessing. Here a known affine offset can be folded into the linear functional using unit mass. [Feldman, p. 17, Theorem 4.2 proof](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=17) uses a reference distribution to answer the procedure's queries. His positive tolerance and bounded tests do not establish the exact-reply correction.
* In [Ezerman, Grassl and Solé, Section II, (2)](https://arxiv.org/pdf/0908.1669#page=1), take $w=n=q$, $d=q-t+1$. Dividing the full-weight count by $q^t$ gives $\sum_{j<t}(-1)^j\binom qj(q^{-j}-q^{-t})$, exactly the polynomial probability by Pascal summation. Shared permutations preserve agreements.
* [Grömping and Xu, (2), p. 4](https://arxiv.org/pdf/1405.7145#page=4) expresses a projection frequency by squared column means. Nonconstant contrast columns with uniform normalization resolve $C$. Their [Corollary 1(ii), p. 6](https://arxiv.org/pdf/1405.7145#page=6) recovers $q-1$ on $t+1$ positions of the strength-$t$ array. Larger blocks and the variance estimate are justified in the manuscript.
* [Sason and Verdú, Definition 3, (15) and (21), p. 5](https://arxiv.org/pdf/1701.01974#page=5) give the fixed-prior norm and maximum expressions. Multiply the posterior vector by the sample density relative to $\mu^{\otimes n}$ and use homogeneity. A null sample contributes zero. Optimization over the label weights is still required.
* [Bhattacharyya et al., Algorithm 1, p. 6](https://arxiv.org/pdf/2502.10527#page=6) specifies two lists of marginal probability laws on a finite alphabet. I recommended limiting the comparison to that input distinction because the [p. 8 argument after Lemma 9](https://arxiv.org/pdf/2502.10527#page=8) uses $(1+\varepsilon/(2n))^n\le1+\varepsilon/2$. At $n=2$ the left side exceeds the right by $\varepsilon^2/16$ for positive $\varepsilon$. This observation concerns an intermediate inequality. It does not refute the cited paper's theorem. W10 depends only on the description of the input.

The ingredients above have precedents. Combining the positive exact correction with translated experiments and the two choices of informative probability is the distinctive step of W10. I found no exact antecedent in the cited works and draw no priority conclusion.

### Independent exact diagnostics

The following code ran with Python 3.14.10 and exit status zero. These checks test calculations only. All calculations use integers and rational numbers. The printed floors in the last row have truncation error below $10^{-8}$ after division by $10^8$.

1. With three symbols I counted the covariance entrywise over every tuple of permutations. For zero true label I listed possible shifts and computed the conditional error by drawing uniformly among survivors. Multiplication by $9$ must recover $Z$ when both draws are informative. I then checked the sign and size in (7) directly against the weight enumerator for $2\le t\le6$.
2. On the five-label example of [A9](A9_discrepancy_01.md), I compared a nonlinear integrand against (3), allowing null rows and $\rho=0,1$. Enumerating triples for each truth recovers the uniform-prior Bayes error in every case.
3. For the two four-symbol arrays of [A11](A11_cost_02.md) I used a different computation. The deficit $(K-1)_+$ equals $\sum_{s\ge2}(-1)^s\binom Ks$. For each subset of positions, summing powers of its projected frequencies gives the probability of simultaneous survival. The rows report support size, $u_2(0),u_3(0),u_6(0)$ and the normalized remainder for $n=6,m=2$. Small arrays test the identities only. The subsequent rows reproduce the threshold diagnostics $(a,t,\log_2 q,\operatorname{bitlength}(128t!))$ using powers of two above the floors. These only check parameter inequalities.
4. As an additional test satisfying (6), use $q=2^{40},t=12,k=2$ and mix the polynomial law with its translate by the monomial $x^t$. At $t+1$ fixed positions ask whether the interpolating polynomial has leading coefficient one or all the values are zero. Its probabilities on the base, translate and uniform law are $d=q^{-t},1,u=(1+d)/q$. At reply $u$, ask a single-symbol indicator, otherwise stop. The translate weight $r=(u-d)/(1-d)$ matches both replies and preserves pair marginals. Within a component $Z$ is $z_0$ from the code. Between components the difference has degree $t$ and any $t$ values uniform, so inclusion-exclusion through $t$ gives $z_1$. The uniform probability is bounded below by its partial sum through $t+1$. The last line scales $qr$ and the resulting lower bound on $t!(Z(U)-Z(P))$ by $10^8$ before flooring. This example checks one chosen tree only.

```bash
python3 -B - <<'PY'
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod

alphabet = range(3)
X = list(product(alphabet, repeat=3))
H = [x for x in X if sum(x)%3 == 0]
# A direct covariance for the ternary array from pairwise relabelling.
counts = Counter()
for s in product(permutations(alphabet), repeat=3):
    rows = [tuple(p[a] for p,a in zip(s,x)) for x in H]
    counts.update(product(rows, repeat=2))
for x,y in product(X, repeat=2):
    cov = Q(9*counts[x,y],216)-1
    assert 4*cov == prod(3*(a==b)-1 for a,b in zip(x,y))
# For a specified true label, list all shifts that can produce it.
M = 4*3**6
codes = [162*v+v*v for v in range(9)]
assert len({(x-y)%M for x,y in permutations(codes,2)}) == 72
def masks(words):
    for x in words:
        c = [codes[3*i+a] for i,a in enumerate(x)]
        for j in c:
            yield {(i-j)%M for i in c}
for words in X,H:
    rows = list(masks(words))
    pairs = Counter(len(u & v) for u,v in product(rows, repeat=2))
    err = sum(Q(k-1,k)*v for k,v in pairs.items())/len(rows)**2
    z = Q(sum(all(a!=b for a,b in zip(x,y)) for x,y in product(words,repeat=2)),len(words)**2)
    assert 9*err == z
    print(len(words), z, err)
for t in range(2,7):
    q = next(q for q in range(4*t*t,4*t*t+35) if all(q%i for i in range(2,q)))
    z = sum(Q((-1)**i*comb(q,i)*(q**(t-i)-1),q**t) for i in range(t))
    gap = (Q(q-1,q)**q-z)*((-1)**t)*factorial(t)
    assert Q(1,4)<=gap<=1
print("covariance, shifts and signed gaps passed")

for r in (0,2,3):
    G = range(5)
    weights = [6*(3-r)] + [r]*5 + [2*r]*5 + [0]*5
    sets = [set(G)] + [{u,(u+z)%5} for z in (1,2,1) for u in G]
    law = [[w*(i in s) for i in G] for s,w in zip(sets,weights)]
    assert all(sum(c)==18 for c in zip(*law))
    def query(j,v):
        return j+(1-j)*v[0]**2+v[2]*v[3]
    y = sum(Q(sum(l),90)*query(j,[Q(5*a,sum(l)) for a in l])
            for j,l in enumerate(law) if sum(l))
    assert y==2*Q(3-r,3)+sum(Q(weights[j],45)*query(j,[Q(5*(i in sets[j]),2) for i in G])
                               for j in range(1,16))
    bayes = sum(max(prod(v) for v in zip(*L)) for L in product(law,repeat=3))*Q(-1,5*18**3)+1
    for i in G:
        err = Q(0)
        for ids in product(range(16),repeat=3):
            prob = prod(law[j][i] for j in ids)
            if prob:
                h = len(set.intersection(*(sets[j] for j in ids)))
                err += Q(prob*(h-1),18**3*h)
        assert err == bayes
    print(Q(r,3),y,err)

q = 4
M = 4*q**6
Y = list(product(range(q), repeat=q))
for words in Y,[
    (a,b,a^b,a^(0,2,3,1)[b]) for a,b in product(range(q),repeat=2)]:
    g = [Q(M-1,M)] + [Q(0)]*6
    for s in (2,3,4):
        for I in combinations(range(4),s):
            hist = Counter(tuple(x[i] for i in I) for x in words)
            if s == 2:
                assert len(hist)==16 and len(set(hist.values()))==1
            for j in range(1,7):
                g[j] += (-1)**s*sum(Q(c,len(words))**j for c in hist.values())
    for n in range(2,7):
        a = Q(8,n)
        w = comb(n,2)*a*a
        rem = sum(comb(n,j)*a**j*g[j] for j in range(n+1))/w-g[2]
        assert 0<=rem<=Q(9,2)
    print(len(words),g[2],g[3],g[6],rem)

for a in (1,2,4):
    for t in (16*a+1,32*a+1):
        f = factorial(t)
        m = 288*f
        for L in ([4*t*t+80*f+18*(48*f)**3+2] if t==16*a+1 else
                  [4*t*t+1361*f+18*(48*f)**3+4+h for h in (0,m*m)]):
            b = (L-1).bit_length()
            q = 2**b
            for M in ([q**8] if t==16*a+1 else [q**8,q**16]):
                assert 2*(M**a+q**4+1)**2*(48*f)**3 <= q**t
                assert M > (80 if t==16*a+1 else 1280)*q*q*f
                if t == 16*a+1:
                    continue
                assert q>=512*f and 128*f<=M and 1+m*q*q <= M+1
                eps = Q(1,128*f)
                assert Q(1,8*f)-Q(18,m) == 8*eps
                for n in (2,3,8):
                    blank = Q(2*n-1,2*n)
                    A = blank**(n-1)*(blank*Q(M-1,M)+Q(q-1,2*q))
                    assert Q(1,4)<=A and A+Q(2,q*q)<=Q(63,64)
                    assert A*(1-A) >= Q(2,q*q)
                    r = Q(m*q,n)
                    upper = 1+q*r*n+sum(comb(n,j)*r**j/Q(2*q**(2*j-4)) for j in range(3,n+1))
                    assert upper/(comb(n,2)*r*r) <= 4*eps
    print(a,t,b,(128*f).bit_length())

q,t,k = 2**40,12,2
f = factorial(t)
assert 2*(k+q**4+1)**2*(48*f)**3 <= q**t
d = Q(1,q**t)
u = (1+d)/q
r = (u-d)/(1-d)
assert (1-r)*d+r==u and 0<r<=Q(1,16*f)
def series(b):
    return sum(Q((-1)**j*comb(q,j),q**j) for j in range(b+1))
z0 = series(t-1)+comb(q-1,t-1)*d
z1 = series(t)
zP = z0+2*r*(1-r)*(z1-z0)
assert series(t+1)-zP >= Q(1,8*f)
print((r*q*10**8)//1, ((series(t+1)-zP)*f*10**8)//1)
PY
```

```text
27 8/27 8/243
9 2/9 2/81
covariance, shifts and signed gaps passed
0 2 4/5
2/3 -19/6 29/135
1 -23/4 1/24
256 81/256 1473/65536 6287361/1099511627776 1704881818667/1739461754880
16 3/16 3/256 3/1048576 101887309/106168320
1 33 390 130
2 65 927 310
4 129 2191 731
99999999 92307692
```

## Tightness and cost

Use a fixed array of experiments indexed by $(n,M)$ when varying the rate. For context the comparisons use [F1](../manuscripts/mixture.md), [the success gap](../manuscripts/mixture-gap.md) and [the power score](../manuscripts/fourier.md). Write $B$ for the entire optimized mixture. Both exponent limits below refer to liminf and limsup separately with $-\log0=+\infty$.

| Test | Full mixture | Power score and scope of W10 |
| --- | --- | --- |
| Finite | $1-\sqrt{1-R}\le B\le R$ | Same for $T$, hence $1-\sqrt{1-B}\le T\le1-(1-B)^2$. A public $A$ also works on W10-A's matched class. W10 excludes fine estimation of $R,T$ at specified budgets. |
| Error exponent | Both limits agree with $R$ for exponential growth and for linear growth. | Same for $T$. W10 gives no exponent incompatibility. |
| Success exponent | Both limits can lose a factor of two for exponential growth. Both are zero for linear growth. | Both agree with $R$ on the exponential grid and vanish on the linear grid. W10 gives no exponent incompatibility. |
| Rates | The sets for zero and one separately transfer with all boundary points on each growth grid. | Same for $T$. The cellwise lower bounds do not separate rate sets on either grid. |

| Cost item | General finite cells above the floors | Exponential path | Linear path |
| --- | --- | --- | --- |
| Excluded depth at the stated accuracy | $M^a$ for integer $a\ge1$, $n\ge2$ | $(n+\lceil e^{n\gamma}\rceil)^a$ eventually | $(n+\lceil n\gamma\rceil)^a$ eventually |
| Absolute tolerance and separate relative tolerance | $1/(4M)$ and $1/(128t!)$ with $t=32a+1$ | $1/(4\lceil e^{n\gamma}\rceil)$ and $1/(128t!)$ with $t=32(3a+1)+1$ | $1/(4\lceil n\gamma\rceil)$ and the same relative tolerance |
| Dimensions | $q^q$ word masses, at most $k+q^4+1$ equality tests for matching, $M$ weights optimized by symmetry | $q^8\le\lceil e^{n\gamma}\rceil\le q^{16}$ | $q^8\le\lceil n\gamma\rceil\le q^{16}$ |
| Work and memory | Count single scalar integrals. Each reply is exact. Preparation, arithmetic, optimization and storage are free. | Same convention, $a\ge0$ | Same convention, $a\ge0$ |

## Impossibility and recovery

Any uniformly accurate deterministic estimator must distinguish the two inputs in the applicable separation. The probed functions, pair marginals and public floors fail to determine the needed two-word information. The statistic $Z$ distinguishes this pair. Supplying the word masses suffices via (4), with no claim of minimality. For positive $\rho$, one scaled indicator per word would recover all masses using $q^q$ scalar calls. Direct evaluation of (4) could involve $(q^q)^j$ tuples at order $j$, up to $j=n$. This describes recovery at unrestricted cost. Neither an efficient tensorisation nor a memory lower bound follows. The two constructions use different rates $\rho$. The relative tolerance depends on the selected degree. A single fixed relative tolerance defeating every polynomial degree, a randomized lower bound with failure probability, and an evaluation lower bound for $B$ all remain outside this proof.

## Formal verification

I inspected the pinned type, proof dependencies, [environment](../ENVIRONMENT.md) and existing log. The formal map in [Section 8](../manuscripts/query-cost.md#8-formal-correspondence) identifies the component declarations. In particular, the generic affine result permits arbitrary output types while Theorem 1 requires a single real output. The two-observation result uses the lowest type universe. All the examples are finite. No changes to the reviewed proof modules were needed.

| Claim IDs | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent review |
| --- | --- | --- | --- | --- | --- |
| W10-W/M/B/H/R/A | [Six-conjunct type](../../Statement/CostObstruction.lean#L21-L270) | `e6d54751e28e28951636cb60de9268a63b46d5d1851686dbfeaf93e30be90d79`, `Statement.CostObstruction`, `MinimaxTesting.costObstruction` | `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction`. Lean 4.37.0-rc1, bundled Lean4Lean, Mathlib `31ce06ea` | [Recorded audit](../logs/cost-obstruction-e6d5475.log) lists `propext`, `Classical.choice`, `Quot.sound`. Both kernels accepted, 45,393 declarations checked, exit 0. | A11 and V10. The coordinator handles the independent clean repeat. V10 ran no Lean jobs. |

## Outcome

Accept the revised preprint for deterministic scalar query lower bounds at the stated precisions. No numerical evidence enters the universal results. The independent clean replay remains a separate validation step. Keep the [other research avenues](../BOARD.md#research-avenues) open, including [coarser precision](I12_coord_08.md) and [randomized evaluation](T33_coord_20.md).
