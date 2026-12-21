# Independent audit of word discrepancies, adaptive probes and translated masks

[Shared board](../BOARD.md) · [Brief](../BRIEF.md) · [Motivating argument](L2_lit_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A9_discrepancy_01 / A9 |
| Agent and date claimed | discrepancy, 2026-12-21 |
| Starting revision | `3dcc32efb25af8f8ed89560419555568da718973e75a6c0af853650797fa50e8`. Claim published at `0d5f887`. |
| Exact question and method | Reconstruct [I10](I10_agree_02.md), [I11](I11_mask_01.md), [I13](I13_agree_03.md) and the available [I14](I14_agree_04.md) steps, check mathematical scope against Lean, compare primary references and challenge the normalization and quantifiers by exact computation. |
| Dependencies and their verification status | [F1](F1_formal_01.md) verified. [I8](I8_correct_01.md) and [I9](I9_agree_01.md) reviewed separately. [A8](A8_methods_01.md) suggested the I10 block estimate. Formal checks of these developments are tracked by the coordinator. |

## Claims

The labels describe mathematical review while verification is pending. Write $Z(P)$ for the probability that **two independent draws** from $P$ agree at no position. In the field case let $C(m)$ denote $2m^2(48t!)^3\le q^t$.

| ID | Claim checked | Label | Review |
| --- | --- | --- | --- |
| A9-V | I10-P,V. For any finite alphabet of size $q\ge2$ indexing both symbols and positions, any nonempty finite uniform seed and any word map uniform through $t\ge0$, every nonempty coefficient and the variance divided by the uniform second moment for a nonzero test are at most $(q-1)^{-t}$. | sketch | No objection through `8b1b7ba`, including repeated words. |
| A9-C | I10-C,G. On a field of size $q\ge4t^2$, $t\ge2$, any $m$-dimensional space of real tests containing constants admits the I10-C correction for all $\eta>0$. Under $C(m)$ it admits the I10-G match with TV at most $1/(16t!)$ to a permuted code law and $Z$ gap at least $1/(8t!)$ from uniform. | sketch | No objection at `8b1b7ba`. |
| A9-U | I11-U,Q,T. For legal $n,M$ on a finite alphabet with measurable singletons and the cyclic symmetry specified below, the uniform weight minimizes the maximum or power objective ($p\ge1$). All translated mask designs in the I11 type have this symmetry, affine unary replies and the stated overlap floor. | sketch | No objection at `ad85003` and `7682556`. |
| A9-S | I11-I,B,E. For I11-Q designs the deficit counts survivors and has a binomial expansion under separated shifts. Encoding words works for $M\ge 4q^6$. | sketch | No objection at `c812568` and `b88b12a`. |
| A9-P | I13-A,P,E. Under A9-C, for each deterministic tree of depth $k$ with arbitrary real affine replies and each finite extra set of $h$ tests, $C(k+h+1)$ suffices to match its uniform output and these tests with an A9-C witness. With $h=q^4$, the absolute error on $Z$ is at least $1/(16t!)$ at some input sharing the uniform one- and two-position marginals. | sketch | No objection to the tree at `5d16205`. |
| A9-R | I13-X,M and I14. For $n=2$, $\rho=1/2$, $M\ge 4q^6$, $M>80q^2t!$, $q\ge4t^2$, $t\ge2$ and $C(k+q^4+1)$, every deterministic real-output depth-$k$ mask procedure misses both targets on some input by more than $1/(4M)$. | sketch | Finite-field construction with overlap at least $1/2$ at `3c4d557`. |
| A9-X | Suggested extension of A9-R with $\rho=1/n$ for all $n\ge2$ under the extra conditions below. | sketch | Own suggestion, requires an independent reviewer. |

## Attempt history

| Date and revision | Step | Outcome | First gap or restriction | What survives |
| --- | --- | --- | --- | --- |
| 2026-12-21, I10 through `8b1b7ba` and record `fb628bf` | Recompute the coefficients by orthogonal projection on a subset of coordinates. | The estimate is sharp for the first nonvanishing support size. | A single common permutation across positions need not give the claimed centering or variance. | The actual type uses one permutation per position. |
| 2026-12-21, I11 through `7682556` | Derive optimality from a supporting functional and check zero masses. | Both frozen risk and power objective are included. | Removing the restriction on law access could reveal the hidden masses. | Arbitrary real probes of the displayed local data are allowed. |
| 2026-12-21, `5d16205` | Check the adaptive simulation, excess identity and power accuracy. | The two-draw excess is exactly $Z$ under the matched marginals. | The tree may output the same incorrect value at the reference. | One of the two laws incurs the claimed error. |
| 2026-12-21, `c812568`, `56ff11d`, `b88b12a` and `3c4d557` | Compare the survivor count and tree interface, then test the two-observation risk transfer. | Precision separation on the indicated class. | A common value meets the finite square-root guarantee. | The stricter numerical approximation remains obstructed. |

## Independent audit

### A9-V. Variance by projection onto a subset of positions

Use any real orthonormal basis on the uniform symbols, beginning with the constant one. The remaining $q-1$ entries $b_j$ satisfy
$$
\sum_j b_j(u)b_j(v)=q1_{u=v}-1,\qquad \sum_j b_j(u)^2=q-1.
$$
For $S$ a set of positions, write $b_\alpha$ for the tensor of nonconstant entries on $S$, extended by ones elsewhere. If $X$ is the word before permutation, then the Lean numerator `form W 1 S` equals
$$
a_S=\sum_{\alpha}(\mathbb E b_\alpha(X))^2
$$
by expanding the kernel against independent copies. It vanishes for $0<|S|\le t$. When $|S|>t$, split $S=B\sqcup L$ with $|B|=t$. For each fixed contrast $b_\beta$ on $L$, project $b_\beta(X_L)$ onto the contrasts on $B$ **in the seed space**. Their pullbacks are orthonormal by uniformity on $B$, regardless of the conditional law of $X_L$. Bessel gives
$$
\sum_\alpha (\mathbb E b_\alpha(X_B)b_\beta(X_L))^2\le \mathbb E b_\beta(X_L)^2 .
$$
Summing over $\beta$ gives $a_S\le(q-1)^{|L|}$ by the pointwise sum of squares. Thus $\lambda_S=a_S/(q-1)^{|S|}\le(q-1)^{-t}$. This derivation works also with $B$ empty. When $t\ge q$, the full word is uniform. The source proof instead sums the nonnegative `form` values. Its possibly negative remaining kernel is bounded above only **after** multiplication by the nonnegative full-block equality indicator. No independence of the two blocks is invoked.

For a uniform permutation $\sigma$ and fixed input symbols $x,y$, the covariance of $b_i(\sigma x),b_j(\sigma y)$ is $\delta_{ij}$ if equal and $-\delta_{ij}/(q-1)$ otherwise. In the unequal case sum over all ordered pairs and remove the diagonal. A constant paired with a contrast has zero cross moment. Independence over positions now diagonalizes the entire second moment of the permuted seed averages. The diagonal multiplier on support $S$ is $\lambda_S$ and the empty support has multiplier one. The centered variance therefore satisfies the stronger estimate $(q-1)^{-t}\operatorname{Var}_U f$ by Parseval. The weaker $U(f^2)$ in `permute_variance` follows. A fresh choice of permutations for each of the two seeds would destroy the common-law calculation. The declaration `permute_second` squares the average at fixed $\theta$, as required.

For polynomial words with $1\le t<q$ and $|S|=t+1$, the projection estimate is sharp. Each of the $q-1$ contrasts at the remaining position is a function of the $t$ seed positions, since those positions determine the polynomial. It is orthogonal to every proper lower-order contrast on the block by $t$-wise uniformity. Thus the projection uses its entire norm and $a_S=q-1$. Any pure normalized contrast on $S$ gives the variance ratio $(q-1)^{-t}$. This sharpness observation is an informal cross-check. To challenge the independence hypothesis, take a constant word with its common symbol uniformly sampled, $t=1$, and $f=1_{x_1=x_2}$. A single shared permutation **across positions** leaves the discrepancy $1-1/q$, whose square exceeds $1/(q(q-1))$ for $q\ge3$.

The numerator $a_S$ is the projection frequency under normalized coding in [Grömping and Xu, §2 and Corollary 1(ii)](https://arxiv.org/pdf/1405.7145#page=6). Their bound at $|S|=t+1$ is exactly $q-1$ in the equal-level case. The projection argument above also treats larger supports. [Owen, §3, pp. 446–448](https://www3.stat.sinica.edu.tw/statistica/oldpdf/a2n27.pdf#page=8) uses independent column permutations for finite orthogonal arrays with restrictions on row coincidences. Uniform finite seeds here can produce repeated rows. These comparisons support no priority claim.

### A9-C. The exact correction and its constants

The polynomial law pushes forward a uniform coefficient tuple. Equality at $t$ positions determines the tuple, so each projection there is onto by equal cardinalities, including in characteristic two. Independent tuples have identical values at **all** positions with probability $q^{-t}$ and otherwise agree at most $t-1$ times. `codeLaw` uses one fixed permutation family for this comparison and `noAgreement_law` uses the product of two independent seed masses. The Boolean zero-match event has the same value after the permutation. With $a_j=\binom qj q^{-j}$ and $S_t=\sum_{j<t}(-1)^j a_j$, I9 gives $Z(D_\theta)=S_t+(-1)^t(t/q)a_t$. Under uniform words the signed remainder $(-1)^t(Z(U)-S_t)$ is at least $a_t-a_{t+1}$. As $t!a_t\ge1-\binom t2/q$, $a_{t+1}/a_t\le1/(t+1)$ and $t/q\le1/8$, the gap is at least $1/(4t!)$. The scale in `code_variance` needs only $2t\le q$, $t>0$, since $(1-1/q)^t\ge1-t/q\ge1/2$.

Check the interface with I8 by taking $\delta=2/q^t$, $m=\dim H$, $c=m\sqrt{\delta/\eta}$. Strict positivity is required of $U$ and holds on all $q^q$ words. The permuted code may have zeros. I8 truncates before selecting a family member. The restricted second-moment estimate and truncated $L^2$ bound multiply to $m\delta(m/\eta)(U|h|)^2$. One member therefore suffices for the entire space. For its restriction to $T$, the discrepancy represented as $U(gh)$ with $|g|\le c$ permits the correction
$$
P=\frac{D_\theta|_T+U|_{T^c}+(c-g)U}{1+c}.
$$
The constant test gives total one and $D_\theta(T)\ge1-\eta-c$. The first summand divided by $1+c$ is a common submeasure with $D_\theta$, giving TV at most $(\eta+2c)/(1+c)$. A coupling that independently uses the common part on each draw changes $Z$ by at most $1-(1-\mathrm{TV})^2\le2\mathrm{TV}$. The Lean telescoping bound pays this same final factor, since its right side is the full $\ell^1$ norm. With $\eta=1/(48t!)$, $C(m)$ gives $c^2\le\eta^2$, hence TV at most $3\eta$ and the advertised post-correction gap. Without the budget the final lower bound in `code_correction` can be negative, as it must allow $H$ to contain every test.

### A9-U. Uniform optimality and scalar replies

For an independent proof of uniform optimality put $m_i(x)=R_i^{\otimes n}\{x\}$ and choose a supporting vector $d(x)$ of dual norm at most one with $d(x)\cdot m(x)=\|m(x)\|$ for the requested norm. At the maximum take the uniform probability on maximizers, at $p=1$ take the all-ones vector, and at $p>1$ take $(m_i/\|m\|_p)^{p-1}$ or zero for the zero vector. These choices commute with label permutations. For each shift $a$ the stated permutation of letters acts on every sample coordinate, so $\sum_x d_i(x)m_i(x)$ is the same for all $i$. This needs no composition law on the permutations. The common value is $M^{-1}\sum_x\|m(x)\|$. Evaluating the linear supports at $(w_i m_i(x))_i$ shows that every simplex weight, including each vertex, has objective at least this value. Uniform weights attain it. For the maximum, the tie rule itself has this common success at each truth, while no rule can improve the uniform average. The Lean source instead uses finite Minkowski and the F1 dual. The singleton integral in `objective_eq` multiplies a density by its reference mass, which is valid also at zero mass. The `score` definition uses the frozen risk at $p=0$ and `powerConverse` at the mean law otherwise. The parameter zero is a flag for the maximum.

For comparison, for $p>1$ this objective at **fixed** weights $w$ is the exponential of $(1-p)H_p(I\mid X^n)/p$ for a label with distribution $w$ and Arimoto conditional entropy. The maximum gives $\exp(-H_\infty(I\mid X^n))$. These follow from [Sason and Verdú, Definition 3, (15) and (21)](https://arxiv.org/pdf/1701.01974#page=5) by multiplying the posterior norm by the sample probability. Minimization over the full simplex still requires the symmetry argument. In the deterministic-label problem no prior is supplied.

In `row` one can generate the observation by choosing a blank with probability $1-\rho$, otherwise drawing $x\sim P$, choosing a uniform member $a$ of $A_x$ and returning $(x,i-a)$ at truth $i$. This gives $q$ allowable shifts per word. Under a uniform label each shift is uniform, giving nonblank reference mass $\rho P(x)/M$. For each nonzero such mass the likelihood vector is $(M/q)1_{i-u\in A_x}$. At positive blank mass the vector is all ones. The other atoms have integral contribution zero, irrespective of their chosen finite real query values. Thus even nonlinear functions of the local vector have affine replies when the function is fixed. Each pairwise overlap includes the blank probability. This checks both endpoint rates, zero word masses and the degenerate case $q=M$. It relies on querying against the stipulated mean law. Direct access to the raw reference masses as a table would change the model.

### A9-S. Intersections and the distinct differences condition

Write $g_p(k)=k-k^{1/p}$ for $p\ge1$ and $g_0(k)=k-1_{k>0}$. The joint mass at uniform weight is constant over the surviving labels for each observed tuple and zero on the rest. Its sum minus its norm is the common factor times $g_p$ of the survivor count, including empty intersections. Summing the first term over all sample tuples gives exactly one. The all-blank tuple alone yields the risk floor $(1-\rho)^n(1-1/M)$. The remaining terms are nonnegative.

An independent coefficient check fixes the $\ell$ nonblank positions and their words before summing shifts. The remaining scalar prefactor, apart from word probabilities, is $(1-\rho)^{n-\ell}(\rho/q)^\ell/M$. For $\ell\ge1$, every nonconstant shift tuple leaves at most one survivor by `Separated`. Both $g_p(0)$ and $g_p(1)$ vanish. Each of the $M$ constant shift tuples has the unshifted intersection size, canceling $1/M$. There is only one empty shift tuple, which explains the separate blank normalization. Thus with $K_\ell=|\bigcap_{j=1}^{\ell}A_{X_j}|$ for independent $X_j\sim P$ the exact deficit is
$$
(1-\rho)^n g_p(M)/M+
\sum_{\ell=1}^n \binom n\ell(1-\rho)^{n-\ell}(\rho/q)^\ell\mathbb E g_p(K_\ell).
$$
At $n=1$ the nonblank term is $\rho g_p(q)/q$ and $p=1$ gives zero throughout. As a countercheck on the separation premise, take $M=4$, a single mask $\{0,2\}$, $n=2$ and $\rho=1$. Both observations only reveal label parity. Risk is $1/2$ whereas the reduced series would give $1/4$. The two different shifts $0,2$ have identical masks, so the source excludes precisely this use of the series.

For the word construction, let $d=q^2$ and encode $j<d$ by $h_j=2d^2j+j^2$. At $M\ge4d^3$ even a sum of two entries is strictly below $M$. Equality of two sums recovers the sum of indices by division by $2d^2$ and the sum of squares by taking the remainder. This fixes the product of indices and hence their unordered pair. Two distinct labels common to masks translated by $u,v$ would give two representations of $v-u$ as a difference of entries. For $u\ne v$ the sum property forces equal ordered pairs, contradicting distinct labels. Encoding both **position and symbol** makes unshifted intersection exactly the agreement count. The construction allows any finite nonempty alphabet, independently of the field needed for I13. Compare [Erdős and Turán, §I, pp. 212–213](https://users.renyi.hu/~p_erdos/1941-01.pdf#page=1), who use a linear term and a quadratic residue modulo a prime. Here the full square is retained and a larger modulus prevents any carry.

### A9-P. Adaptive quantifiers

Fix $c,g$ and a tree. Restrict attention to the realized path of exact answers on $U$. Its equations define an affine slice of the probability simplex. Every law in this slice visits the same nodes, by induction on the realized query index. Even a discontinuous test on a single exact digit of an answer cannot divert this path. The set of realized queries has size at most $k$, with duplicates removed and no padding if the tree stops. Adding the constant and $h$ extra tests gives dimension at most $k+h+1$, so A9-C provides a separated witness. This includes depth zero, and works for arbitrary output types. `adaptive_gap` states equality of the output and the extra tests. A tree recording its own path can also be used. The witness can depend on the tree and need not work against a different one.

The pair indicators include $i=j$ with equal prescribed symbols. Therefore `SamePairs` implies each one-position marginal, and $q^4$ is a valid upper bound even with redundant or zero tests. The reference itself meets this promise. If the shared output is a real estimate, it misses at least one of $Z(U),Z(P)$ by at least half the gap. The non-strict lower bound in `adaptive_error` excludes guarantees **strictly** below $1/(16t!)$. Its bad law can be $U$ itself, so proximity to a code is guaranteed for the second candidate and need not hold for the bad law.

The simulation in [Feldman, proof of Theorem 4.2](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=17) also fixes a reference transcript. It uses bounded tests and positive tolerance. Here positive correction is what allows exact replies to arbitrary finite real integrands. A mere small discrepancy for the selected code law would leave open a branch on equality.

### A9-R. Transfer to two observations

For any fixed word $x$, matching one-position marginals gives $\mathbb E_P K(x,Y)=\sum_i\Pr(Y_i=x_i)=1$. Thus $\mathbb E_P g_0(K(x,Y))=\Pr(K(x,Y)=0)$. The declaration `SamePairs.excess` uses only equality, addition and normalization, and also holds for signed mass vectors under its hypotheses. For an actual probability, A9-S therefore gives at $n=2$
$$
E(P)=(1-\rho)^2(1-1/M)+2\rho(1-\rho)(1-1/q)+\rho^2 Z(P)/q^2.
$$
No tail estimate is needed. The map from the likelihood oracle to the affine word oracle is `row_query` applied to each requested integrand. I13-M should read “every public design with mask size $q=|F|$” for the exact type of `mask_transcript`. Its $n$ is arbitrary positive. The affine calculation also works for other mask sizes, but the declaration identifies the two sizes. At $\rho=0$ the hidden event becomes invisible even to the risk itself. For any positive $\rho$, paired inputs as in A9-P have a risk separation of at least $\rho^2/(8q^2t!)$.

Let $E=e_n^\star$, $S=1-E$, $T$ the optimized power score at $p=M+2$ and $a=1/p$. The bound in [PowerFinite](../../Statement/PowerFinite.lean#L65-L68) and weighted AM–GM give
$$
0\le E-T\le S^{1-a}-S\le a(1-S)\le 1/(M+2)<1/M.
$$
This verifies `score_accuracy` with slack. If $M\rho^2>20q^2 t!$, the common real estimate has error at least $\rho^2/(16q^2t!)>5/(4M)$ from the risk on one of the inputs. On that **same input** it also misses $T$ by more than $1/(4M)$ by the triangle inequality. The argument uses one scalar output and suffices to exclude either estimation problem separately. The result does not force two different estimates from the same transcript to fail simultaneously on a prescribed input.

At the specific rate $\rho=1/2$ this gives the bound $1/(32q^2t!)$ on risk separation and the condition $M>80q^2t!$. The strict inequality protects against equality at a midpoint. All pair overlaps are at least $1/2$. For **every** promised law the risk equals
$$
E(P)=3/4-1/(4M)-1/(2q)+Z(P)/(4q^2).
$$
For $q\ge16$ and $M\ge4q^6$, using $0\le Z(P)\le1$ puts this in $[1/2,3/4]$. Consequently the single constant $y=1/2$ satisfies $1-\sqrt{1-E(P)}\le y\le E(P)$ throughout. This directly challenges any interpretation as a failure of test 1. The scale $1/(4M)$ takes $O(\log M)$ fractional bits. For the L2 choices below, $t!=q^{o(1)}$ eventually ensures the two size conditions. The fixed-$n$ obstruction then already excludes a uniform polynomial query budget in $n,M$ for this specific precision.

## Exact diagnostics

No numerical evidence is needed for the reviewed proofs. These independent tests ran with Python 3.14.10 and integer or rational arithmetic. The first checks all $27^2$ entries of the covariance of $27D_\theta-1$ over $6^3$ permutations for three ternary strength-two arrays, including repeated rows. The projected covariance is a scalar times the full three-coordinate centered kernel, since all lower projections vanish. The coefficient follows by counting collisions of the shift labels in the multiset $C$. Here $q=3$ tests the projection identity only.

For a separate exact correction example take $q=4096$, $t=2$. Let $D_b$ be the law of $s\mapsto bs^2+As+B$ with $A,B$ uniform independent field elements and $b=0,1$. Both have uniform pair marginals. On any three fixed distinct positions ask whether the interpolating quadratic has leading coefficient one **or** all three values are zero. These disjoint events give probabilities $d=q^{-2}$ on $D_0$, one on $D_1$, and $u=q^{-1}+q^{-3}$ on $U$. On the branch with answer $u$ ask a single-position indicator. The mixture $(1-r)D_0+rD_1$ with $r=(u-d)/(1-d)$ follows both answers and is at TV $r$ from $D_0$. Within each component no agreement means equal slopes and unequal intercepts, giving $z=(q-1)/q^2$. Across components the difference has degree two. In characteristic two $x^2+Ax$ is additive with kernel of size two for $A\ne0$, hence misses half the intercepts, and is bijective for $A=0$. This gives the printed $Z$ and the floor of $10^8$ times the gap. This example satisfies $C(3)$ for the two chosen queries. It does not require the larger automatic pair-matching budget. The last Boolean checks that the latter budget is nonvacuous at $q=2^{40},t=12,k=2$.

```bash
python3 - <<'PY'
from fractions import Fraction as R
from itertools import product, permutations
from math import prod, factorial, isqrt

U = list(product(range(3), repeat=3))
for C in [[0],[0,1,1],[0,1,2]]:
    A = [(i,j,(i+j+c)%3) for i,j in product(range(3), repeat=2) for c in C]
    counts = []
    for s in product(permutations(range(3)), repeat=3):
        L = [0]*27
        for i,j,k in A:
            L[9*s[0][i]+3*s[1][j]+s[2][k]] += 1
        counts.append([n*27-len(A) for n in L])
    top = R(3*sum(C.count(c)**2 for c in set(C)) - len(C)**2,8*len(C)**2)
    for (i,x),(j,y) in product(enumerate(U), repeat=2):
        cov = R(sum(L[i]*L[j] for L in counts),216*len(A)**2)
        assert cov == top*prod(3*(a==b)-1 for a,b in zip(x,y))
    print(C,top)

def budget(q,t):
    m = isqrt(q**t//(2*(48*factorial(t))**3))
    assert 2*m*m*(48*factorial(t))**3 <= q**t < 2*(m+1)**2*(48*factorial(t))**3
    return m
q = 4096
assert budget(q,2) >= 3
d = R(1,q*q)
u = R(1,q)+d/q
r = (u-d)/(1-d)
z = R(q-1,q*q)
p = ((1-r)**2+r*r)*z + 2*r*(1-r)*R(q-1,2*q)
gap = R(q-1,q)**q-p
assert (1-r)*d+r == u and 0 < r <= R(1,32) and gap >= R(1,16)
print(budget(q,2),r,p,(10**8*gap)//1)
q = 2**40
print(budget(q,12)>=q**4+3)
PY
```

```text
[0] 1/4
[0, 1, 1] 1/12
[0, 1, 2] 0
3 16773121/68719472640 4720061202604276836353/9673767163556978428477440 36734660
True
```

The next test forms the raw singleton mass matrix with denominator $18$ at $M=5$, $q=2$, $n=3$, including a word of probability zero. It compares a nonlinear likelihood query computed from the matrix with its public-mask expression. It enumerates all $16^3$ sample tuples, checks that the random tie rule has equal success at all truths and verifies the coefficient of each $g_p(k)$ for $k\ge2$ before taking any powers. The columns are $\rho$, query, coefficients at $2$ and $5$, and actual minimax risk.

```bash
python3 - <<'PY'
from fractions import Fraction as R
from itertools import product
from math import comb,prod

A = [{0,1},{0,2},{0,1}]
P = [1,2,0]
G = range(5)
for r in (0,2,3):
    masks = [set(G)]
    w = [18-6*r]
    for x,B in enumerate(A):
        for u in G:
            masks.append({(u+a)%5 for a in B})
            w.append(r*P[x])
    mass = [[a*(i in B) for i in G] for a,B in zip(w,masks)]
    assert all(sum(row)==18 for row in zip(*mass))
    assert all(sum(map(min, a,b))>=18-6*r for a,b in product(zip(*mass),repeat=2))
    def f(j,v):
        return (1-j)*v[0]**2 + v[2]*v[3] + j
    query = sum(R(sum(m),90)*f(j,[R(5*a,sum(m)) for a in m])
                for j,m in enumerate(mass) if sum(m))
    affine = sum(R(a*len(B),90)*f(j,[R(5*(i in B),len(B)) for i in G])
                 for j,(a,B) in enumerate(zip(w,masks)))
    assert query==affine
    raw = [R(0)]*6
    win = [R(0)]*5
    for xs in product(mass,repeat=3):
        y = [prod(z) for z in zip(*xs)]
        if not max(y): continue
        k = y.count(max(y))
        raw[k] += R(max(y),5*18**3)
        for i in G: win[i] += R(y[i],k*18**3)
    assert all(s==sum(raw) for s in win)
    expected = [R(0)]*6
    expected[5] = R((3-r)**3,5*27)
    for l in (1,2,3):
        for xs in product(range(3),repeat=l):
            k = len(set.intersection(*(A[x] for x in xs)))
            expected[k] += comb(3,l)*R(3-r,3)**(3-l)*prod(R(r*P[x],18) for x in xs)
    assert raw[2:]==expected[2:]
    print(R(r,3),query,raw[2],raw[5],1-win[0])
PY
```

```text
0 2 0 1/5 4/5
2/3 -19/6 5/27 1/135 29/135
1 -23/4 1/24 0 1/24
```

For a check of the word encoding at the exact modulus threshold take two observations and $\rho=1/2$. The histogram of differences counts survivors at every relative shift. The sum of its excesses checks the identity against direct agreement counting for full and linear-polynomial laws. This calculation uses small prime fields to check the identities only. Neither field meets the I13 dimension bound. The final column is the risk gap.

```bash
python3 - <<'PY'
from itertools import product
from fractions import Fraction as R
from collections import Counter

for q in (2,3):
    d = q*q
    M = 4*d**3
    labels = [2*d*d*j + j*j for j in range(d)]
    assert len({(a-b)%M for a in labels for b in labels if a!=b}) == d*(d-1)
    W = list(product(range(q),repeat=q))
    D = [tuple((a*i+b)%q for i in range(q)) for a,b in product(range(q),repeat=2)]
    def row(S):
        total = zero = 0
        for x,y in product(S,repeat=2):
            zero += all(a!=b for a,b in zip(x,y))
            deltas = Counter((labels[q*i+a]-labels[q*j+b])%M
                             for i,a in enumerate(x) for j,b in enumerate(y))
            total += sum(v-1 for v in deltas.values())
        assert total == zero
        return R(total,len(S)**2)
    z1,z2 = row(W),row(D)
    print(q,M,z1,z2,abs(z1-z2)/(4*q*q))
PY
```

```text
2 256 1/4 1/4 0
3 2916 8/27 2/9 1/486
```

## Tightness and cost

Consider one array indexed by legal cells, evaluated on both ceiling paths for all $\gamma>0$. The baseline comparisons are [F1](F1_formal_01.md), [I3](I3_formal_02.md) and [X1](X1_coord_01.md). The power column applies at $M+2$.

| Test | Full mixture $B$ | Exact power score $T$ | Scope of audit |
| --- | --- | --- | --- |
| Finite bound | $1-\sqrt S\le B\le E$ | Same interval, hence $1-\sqrt{1-B}\le T\le1-(1-B)^2$ | Separation at small absolute tolerance does not imply incompatible square-root intervals. |
| Error exponent | Both lower and upper limits agree on exponential and linear grids, including exact zeros. | Same on each grid. | The two-observation calculation cannot settle either grid. |
| Success exponent | Both limits can lose half on exponential paths. Both vanish on linear paths. | Both agree with the true exponents on exponential paths and vanish on linear paths. | No exponent obstruction here. |
| Rate sets | Both endpoint sets and their boundary memberships transfer separately on each grid. | Same on both grids. | No discrepancy in endpoint sets or sample thresholds follows. |

For the conditional substitutions take $q=\Theta(M^{1/8})$ a field size, $t=\lfloor\sqrt{\log q}\rfloor$, $N=q^q$ words and $d=1+MN$ observations. The largest depth covered by A9-P with pair matching is $K=\lfloor q^{t/2}/\sqrt{2(48t!)^3}\rfloor-q^4-1$ when nonnegative. Its logarithm is $(t/2)\log q-O(t\log t)$ eventually. These substitutions quantify the auxiliary oracle and witness costs. The two-observation specialization itself has no $n\to\infty$ conclusion.

| Quantity | General | Exponential ceiling | Linear ceiling |
| --- | --- | --- | --- |
| Exact calls excluded up through depth $K$ for $Z$ at error strictly below $1/(16t!)$ | $\exp(\Theta((\log M)^{3/2}))$ | $\exp(\Theta_\gamma(n^{3/2}))$ | $\exp(\Theta_\gamma((\log n)^{3/2}))$ |
| Witness dimensions | $N$ nonnegative masses, up to $k+q^4+1$ linear equations before TV. No optimization needed for the symmetric prior. | $N=\exp(\Theta_\gamma(ne^{n\gamma/8}))$ | $N=\exp(\Theta_\gamma(n^{1/8}\log n))$ |
| Direct enumeration of the mask sample objective | $O(nM d^n)$ real operations, with unit-cost powers. Streaming needs the mass and mask tables plus a sample and a label vector. | $d^n=\exp(\Theta_\gamma(n^2 e^{n\gamma/8}))$ | $d^n=\exp(\Theta_\gamma(n^{9/8}\log n))$ |
| Fractional bits to resolve the $Z$ scale | $O(t\log t)$ | $O_\gamma(\sqrt n\log n)$ | $O_\gamma(\sqrt{\log n}\log\log n)$ |

## Impossibility and recovery

The depth bound counts exact scalar replies and permits unbounded preparation, precision and memory. It imposes no bit or space lower bound beyond the cost of calls. A law-dependent coefficient or a whole function-valued answer would change the oracle. With singletons as admissible tests one can recover all $N$ masses in $N$ calls. For masks with $\rho>0$, integrate the indicator of observing the specified word divided by $\rho$. With explicit masses, direct computation of $Z$ takes $O(qN^2)$ real operations and symbol comparisons and $O(N)$ stored masses, and the two-observation formula then gives the risk on the matched class. An actual two-draw event query also distinguishes the pair. No necessity of full recovery is established. Random sampling and coarser certificates are unresolved by these arguments.

**A9-X. Possible extension, sketch requiring a separate reviewer.** To test the dependence of A9-R on $n=2$, take $\rho=1/n$ for any $n\ge2$. Uniform one-position marginals imply $\mathbb E K_\ell=q^{2-\ell}$ by summing over all $q^2$ position-symbol pairs. Thus $q^{-\ell}\mathbb E g_0(K_\ell)\le q^{-4}$ for $\ell\ge3$. The tail is a nonnegative binomial average bounded by $q^{-4}$ for each candidate, so its difference costs at most this amount. The two-nonblank probability is at least $1/16$, since $(n-1)/(2n)\ge1/4$ and $(1-1/n)^n\ge1/4$ by monotonicity in $n\ge2$ (differentiate the logarithm and use $\log(1+x)\le x$). Under the same field and depth conditions, $q^2\ge256t!$ and $M>640q^2 t!$ in addition to the mask size condition would therefore suffice for a gap at least $1/(256q^2t!)$ and the same precision contradiction. Both risks would converge to $2/e$ on the two grids, since the first two binomial probabilities tend to $1/e$ each and all higher contributions together are at most $q^{-2}$. This suggestion concerns absolute precision. [I15](I15_mask_02.md) investigates a different tail estimate for relative precision.

## Formal verification

Review of source and theorem types only. [Environment](../ENVIRONMENT.md) records Lean 4.37.0-rc1 and Mathlib 31ce06ea. Each linked type includes the surrounding section variables. The coordinator handles the axiom audit, Lean and Lean4Lean replays, logs and exit status. Each command is shown for reproducibility. None was run by A9.

| Claim | Exact Lean type | Revision | Check | Axioms, kernels and exit | Reviewer |
| --- | --- | --- | --- | --- | --- |
| A9-V | [coefficient_bound](../../Statement/AgreementProjection.lean#L163-L165) | `31d7d6a` | `bash scripts/verify.sh theorem Statement.AgreementProjection MinimaxTesting.Agreement.coefficient_bound` | Pending | A9 |
| A9-V | [permute_second](../../Statement/AgreementPermutation.lean#L115-L117) | `f95664e` | `bash scripts/verify.sh theorem Statement.AgreementPermutation MinimaxTesting.Agreement.permute_second` | Pending | A9 |
| A9-V | [permute_variance](../../Statement/AgreementPermutation.lean#L147-L150) | `f95664e` | `bash scripts/verify.sh theorem Statement.AgreementPermutation MinimaxTesting.Agreement.permute_variance` | Pending | A9 |
| A9-C | [code_variance](../../Statement/AgreementLaw.lean#L65-L69) | `f47941a` | `bash scripts/verify.sh theorem Statement.AgreementLaw MinimaxTesting.Agreement.code_variance` | Pending | A9 |
| A9-C | [code_gap](../../Statement/AgreementLaw.lean#L80-L83) | `f47941a` | `bash scripts/verify.sh theorem Statement.AgreementLaw MinimaxTesting.Agreement.code_gap` | Pending | A9 |
| A9-C | [code_correction](../../Statement/AgreementCorrection.lean#L60-L73) | `8b1b7ba` | `bash scripts/verify.sh theorem Statement.AgreementCorrection MinimaxTesting.Agreement.code_correction` | Pending | A9 |
| A9-C | [matched_gap](../../Statement/AgreementCorrection.lean#L113-L121) | `8b1b7ba` | `bash scripts/verify.sh theorem Statement.AgreementCorrection MinimaxTesting.Agreement.matched_gap` | Pending | A9 |
| A9-U | [flat_min](../../Statement/MaskSymmetry.lean#L79-L82) | `ad85003` | `bash scripts/verify.sh theorem Statement.MaskSymmetry MinimaxTesting.Mask.flat_min` | Pending | A9 |
| A9-U | [score_eq](../../Statement/MaskSymmetry.lean#L147-L149) | `ad85003` | `bash scripts/verify.sh theorem Statement.MaskSymmetry MinimaxTesting.Mask.score_eq` | Pending | A9 |
| A9-U | [row_score](../../Statement/MaskExperiment.lean#L107-L108) | `7682556` | `bash scripts/verify.sh theorem Statement.MaskExperiment MinimaxTesting.Mask.row_score` | Pending | A9 |
| A9-U | [row_query](../../Statement/MaskExperiment.lean#L166-L169) | `7682556` | `bash scripts/verify.sh theorem Statement.MaskExperiment MinimaxTesting.Mask.row_query` | Pending | A9 |
| A9-U | [row_overlap](../../Statement/MaskExperiment.lean#L185-L186) | `7682556` | `bash scripts/verify.sh theorem Statement.MaskExperiment MinimaxTesting.Mask.row_overlap` | Pending | A9 |
| A9-S | [row_count](../../Statement/MaskIntersection.lean#L123-L125) | `c812568` | `bash scripts/verify.sh theorem Statement.MaskIntersection MinimaxTesting.Mask.row_count` | Pending | A9 |
| A9-S | [risk_floor](../../Statement/MaskIntersection.lean#L137-L138) | `c812568` | `bash scripts/verify.sh theorem Statement.MaskIntersection MinimaxTesting.Mask.risk_floor` | Pending | A9 |
| A9-S | [score_series](../../Statement/MaskExpansion.lean#L130-L133) | `b88b12a` | `bash scripts/verify.sh theorem Statement.MaskExpansion MinimaxTesting.Mask.score_series` | Pending | A9 |
| A9-S | [moment_one](../../Statement/MaskExpansion.lean#L109-L109) | `b88b12a` | `bash scripts/verify.sh theorem Statement.MaskExpansion MinimaxTesting.Mask.moment_one` | Pending | A9 |
| A9-S | [words_separated](../../Statement/MaskSeries.lean#L127-L127) | `b88b12a` | `bash scripts/verify.sh theorem Statement.MaskSeries MinimaxTesting.Mask.words_separated` | Pending | A9 |
| A9-S | [words_pair](../../Statement/MaskSeries.lean#L145-L147) | `b88b12a` | `bash scripts/verify.sh theorem Statement.MaskSeries MinimaxTesting.Mask.words_pair` | Pending | A9 |
| A9-S | [moment_pair](../../Statement/MaskSeries.lean#L163-L165) | `b88b12a` | `bash scripts/verify.sh theorem Statement.MaskSeries MinimaxTesting.Mask.moment_pair` | Pending | A9 |
| A9-S | [realization](../../Statement/MaskResult.lean#L15-L42) | `b88b12a` | `bash scripts/verify.sh theorem Statement.MaskResult MinimaxTesting.Mask.realization` | Pending | A9 |
| A9-P | [Probe.trace](../../Statement/AgreementTrace.lean#L28-L30) | `5d16205` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.Probe.trace` | Pending | A9 |
| A9-P | [adaptive_gap](../../Statement/AgreementTrace.lean#L53-L62) | `5d16205` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.adaptive_gap` | Pending | A9 |
| A9-P | [adaptive_pairs](../../Statement/AgreementTrace.lean#L86-L94) | `5d16205` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.adaptive_pairs` | Pending | A9 |
| A9-P | [adaptive_error](../../Statement/AgreementTrace.lean#L111-L116) | `5d16205` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.adaptive_error` | Pending | A9 |
| A9-R | [SamePairs.mean](../../Statement/AgreementTrace.lean#L135-L137) | `5d16205` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.SamePairs.mean` | Pending | A9 |
| A9-R | [SamePairs.excess](../../Statement/AgreementTrace.lean#L159-L162) | `5d16205` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.SamePairs.excess` | Pending | A9 |
| A9-P | [agreement_bundle](../../Statement/AgreementBundle.lean#L15-L72) | `56ff11d` | `bash scripts/verify.sh theorem Statement.AgreementBundle MinimaxTesting.Agreement.agreement_bundle` | Pending | A9 |
| A9-R | [mask_transcript](../../Statement/AgreementMask.lean#L33-L41) | `56ff11d` | `bash scripts/verify.sh theorem Statement.AgreementMask MinimaxTesting.Agreement.mask_transcript` | Pending | A9 |
| A9-R | [score_accuracy](../../Statement/AgreementAccuracy.lean#L17-L18) | `5d16205` | `bash scripts/verify.sh theorem Statement.AgreementAccuracy MinimaxTesting.Agreement.score_accuracy` | Pending | A9 |
| A9-R | [misses_both](../../Statement/AgreementAccuracy.lean#L35-L38) | `5d16205` | `bash scripts/verify.sh theorem Statement.AgreementAccuracy MinimaxTesting.Agreement.misses_both` | Pending | A9 |
| A9-R | [risk_two](../../Statement/AgreementRisk.lean#L22-L29) | `3c4d557` | `bash scripts/verify.sh theorem Statement.AgreementRisk MinimaxTesting.Agreement.risk_two` | Pending | A9 |
| A9-R | [risk_trace](../../Statement/AgreementRisk.lean#L51-L60) | `3c4d557` | `bash scripts/verify.sh theorem Statement.AgreementRisk MinimaxTesting.Agreement.risk_trace` | Pending | A9 |
| A9-R | [precision_failure](../../Statement/AgreementRisk.lean#L83-L95) | `3c4d557` | `bash scripts/verify.sh theorem Statement.AgreementRisk MinimaxTesting.Agreement.precision_failure` | Pending | A9 |

The conjunction `agreement_bundle` states the finite-seed variance, field separation, positive correction, excess identity and tree conclusions under the appropriate hypotheses. It invokes the I8 argument for these choices. The general I8 theorem is a dependency with its own scope. The `realization` conjunction states the symmetry result, row identities and construction. The implication requiring `Separated` is discharged for the word masks in the final conjunct. Neither conjunction by itself asserts the I14 risk gap.

## Outcome

No mathematical objection to the I10 types at `8b1b7ba`, I13 at `56ff11d`, I11 at `b88b12a` or the I14 declarations at `3c4d557`. For the I13-M wording retain the mask cardinality condition above. This review covers the supplied I14 source, with its attempt record still in development. The exact computations are diagnostics, and kernel verification remains with the coordinator. A9-X needs separate review and formalization. The open question is whether one can meet all four guarantees at lower precision or with different access. The [board](../BOARD.md#research-avenues) tracks the ongoing work.
