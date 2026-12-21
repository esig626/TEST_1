# Independent audit of the online optimizer and common density grid

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [T11](T11_coord_07.md) · [T12](T12_coord_09.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A10_online_01 / A10 |
| Agent and date claimed | online, 2026-12-21 |
| Starting revision | `ddfb540`, claim published at `267704a` |
| Exact question and method | Reconstruct T11 and T12 from the declarations, challenge quantifiers, constants and costs, and examine the joins to [T9](T9_coord_05.md) and [T10](T10_coord_06.md). |
| Dependencies and their verification status | [F1](F1_formal_01.md), [X2](X2_coord_02.md), [C1](C1_cert_01.md) and [P1](P1_coord_01.md) have replay records. See verification below for the proposed numerical method. |

## Claims

| ID | Scope | Label | Verdict |
| --- | --- | --- | --- |
| A10-O | For every finite proposal and fixed gain map satisfying the per-vector hypotheses below, the probability of leaving the closed T11-F interval is at most $2/(N\eta^2)$. | sketch | No mathematical objection. |
| A10-G | For every frozen experiment, $0\le\beta\le1$, natural depth $d$ and simplex weight, the common grid gives the integrated inequalities below. | sketch | No mathematical objection. |
| A10-C | On successful histories, with the mass and objective approximation hypotheses below, T9 applies at $440 M^3\eta\le1$. The stated rational optimizer cost is conditional on a vector sampler. | sketch | The failure-budget encoding issue was corrected. |

## Attempt history

| Date and revision | Step | Outcome | First gap or loss | Retained conclusion |
| --- | --- | --- | --- | --- |
| 2026-12-21, `c812568` | Reconstruct T11 via unnormalized products. Test a nonzero probability of failure. | Constants check | Reusing one draw for all steps breaks centering | Fresh draws suffice |
| 2026-12-21, `56ff11d`, `74592b9`, `d4a08cd` | Compare rounded products, deficits and pair masses independently. Inspect null sets and zero codes. | Types agree | Rounding can reduce component mass | Integrate the rounded **deficit** |
| 2026-12-21, `d4a08cd` | Check T11-C after the coordinator's revision | Rational budget length now counted | An arbitrarily long encoding can specify a fixed-order budget | Bounds stand including its length |
| 2026-12-21, `416f96d`, `b7dd371` | Inspect level budget and joint target | Types agree | No sampler construction in the conjunction | Independent mathematical components |

## Independent audit

### A10-O. What the optimizer estimates

Set $p=M+2$, $H(x)=\sum_{i<j}\min(x_i,x_j)$, $G_w(x)=\sum_i w_ix_i-\|wx\|_p$ with componentwise multiplication, $h_w=G_w/H$ with value zero at $H=0$. For nonnegative $x$, retaining the coordinate of the **unweighted** maximum in the norm proves $0\le G_w\le H$. Let $\pi$ be a fixed probability on $D$ nonnegative vectors $z_j\in\mathbb R^M$, $M\ge1$. Write $F(v)=\sum_j\pi_j h_v(z_j)$ and $P=\sup_v F(v)$. No lower mass, full support or maximizer is required. For $M=1$ every score vanishes.

At $u(w)=(1-\eta)w+\eta\mathbf1/M$, $0<\eta\le1$, the raw gain $r$ of T10 has $u(w)\cdot r=h_{u(w)}$, $v\cdot r\ge h_v$ and $r_i\ge0$ by the dual norm inequality. Thus each $r_i\le M/\eta$. The pulled gain $g_i=(1-\eta)r_i+(\eta/M)\sum_k r_k$ obeys the same cap and $v\cdot g=u(v)\cdot r$. In particular $v\cdot g\ge(1-\eta)h_v\ge h_v-\eta$. Fix a map $a(w,j)$ in the same box within $\eta$ per coordinate of this **individual** gain at $z_j$, for every $w,j$. The dot product $D_t=w_t\cdot a_t$ is measured before updating. Hence
$$
(1-\eta)v\cdot a_t\ \ge\ (1-\eta)(h_v(z_{j_t})-2\eta)\ \ge\ h_v(z_{j_t})-3\eta,\qquad
D_t\le h_{u(w_t)}(z_{j_t})+\eta .
$$
The upper score uses the iterate determined by the past. T10's error bound on the **averaged** gain alone would not imply these inequalities.

Start with all unnormalized weights one and multiply by $1+\alpha a_{ti}$, $\alpha=\eta^2/M$. Their sum multiplies by $1+\alpha D_t$. Since $0\le\alpha a_{ti}\le\eta$, bounding the log of the final sum from below by the $v$-average of the individual logs and from above by $\log M+\alpha\sum_t D_t$ gives
$$
\sum_t D_t\ge(1-\eta)\sum_t v\cdot a_t-\log M/\alpha .
$$
This follows also from [Cesa-Bianchi, Mansour and Stoltz, Lemma 2 and (6)–(7)](https://arxiv.org/pdf/math/0602629#page=8). Use their rate $\alpha$, payoff lower bound $-1/(2\alpha)$, and $\alpha a_{ti}^2\le\eta a_{ti}$, then average the comparator. That source covers the regret step.

Fix **one** $v$ with $F(v)>P-\eta$ before sampling. Let $L_N,U_N$ be sums of $h_v(z_{j_t})-F(v)$ and $h_{u(w_t)}(z_{j_t})-F(u(w_t))$, respectively. For $N\ge1$ and $\log M\le\alpha\eta N$,
$$
N(P-5\eta)+L_N\le\sum_tD_t\le N(P+\eta)+U_N .
$$
With the same conditional law $\pi$ after every positive-probability history, each centered increment has conditional mean zero and square at most one. Cross terms against the past vanish. The two sums need no independence from one another. Thus $\mathbb E(L_N^2+U_N^2)\le2N$. A strict violation of $[P-6\eta,P+2\eta]$ by the average forces $L_N<-N\eta$ or $U_N>N\eta$. Markov gives the claimed probability, possibly vacuous at small $N$. The [recursion](../../Statement/OnlineTail.lean#L10-L13) averages the terminal indicator under precisely these fresh draws. The result concerns a value estimate and supplies no guarantee for the final weight.

[Cesa-Bianchi, Conconi and Gentile, §2, Lemma 1](https://papers.nips.cc/paper_files/paper/2001/file/01931a6925d3de09e5f87419d9d55055-Paper.pdf#page=3) gives a stronger tail tool for the same centering. Take losses $h_v$ and $1-h_{u(w_t)}$ separately, with unit bound, then add the failure probabilities. This yields $2\exp(-N\eta^2/2)$ informally. The reviewed Lean target uses only second moments. Neither source states the complete normalized proposal result.

### A10-G. Rounding before multiplication

Write $\mu=M^{-1}\sum_iR_i$. Its single-letter densities are in $[0,M]$ almost everywhere by [the density sum](../../Statement/CertificateMean.lean#L35-L76). All $nM$ bounds hold simultaneously almost everywhere under $\mu^n$ by the coordinate marginals. No pointwise upper bound on arbitrary versions is necessary. For input in this interval the scalar grid returns the largest of $0,M,M\beta,\ldots,M\beta^d$ at most the input. It is measurable by its threshold tests, including equality. There are **at most** $d+2$ values. At $\beta=0$ or $1$ levels may coincide, and $d=0$ tests only $M$.

Let $x_i$ be the original product density and $y_i$ the product of rounded letters. If every letter keeps a factor $\beta$, so does the product with factor $\beta^n$. Otherwise one letter is at most $M\beta^d$ and the other $n-1$ are at most $M$. Thus, with $c=\beta^n$ and $\delta=M^n\beta^d$, almost everywhere
$$
0\le y_i\le x_i,\qquad cx_i\le y_i+\delta .
$$
No factor $n$ multiplies the additive error. Independent of the duality proof in Lean, $G_w$ is coordinatewise increasing since increasing the vector adds a weighted sum at least the norm of the increment, by the triangle inequality. Adding $\delta\mathbf1$ increases $G_w$ by at most $\delta$ since the norm cannot decrease. Both $G_w$ and $H$ are homogeneous, and each unordered pair contributes at most $\delta$ more to $H$. Consequently
$$
G_w(y)\le G_w(x),\qquad cG_w(x)\le G_w(y)+\delta,\qquad
H(y)\le H(x),\qquad cH(x)\le H(y)+\tbinom M2\delta .
$$
The formal coefficient $M^2$ is conservative. All quantities are integrable by domination by $H(x)$ or finite sums of integrable densities. Write $A,Y$ for the integrals of $H(x),H(y)$ under $\mu^n$, and $T_w,Z_w$ for those of $G_w(x),G_w(y)$. The exact integrated claim is
$$
Y\le A,\quad cA\le Y+M^2\delta,\qquad Z_w\le T_w,\quad cT_w\le Z_w+\delta .
$$
Only $T_w$ is identified with $1-\int\|wx\|_p$. Substituting $y$ in this last expression can give one when all rounded coordinates vanish and $Z_w=0$. The same inequalities hold for the respective score suprema $T=\sup_w T_w$ and $\sup_w Z_w$ by uniformity. The theorem itself fixes $w$. Its sample-space integrals enter only the error analysis.

[Bhattacharyya et al., Theorem 5 and §5, Definition 7 and construction following Proposition 8](https://arxiv.org/pdf/2502.10527#page=4) use geometric bins for a likelihood ratio with conditional-mean representatives in a binary product similarity algorithm. Here one common mean law caps all densities, rounding is downward before multiplication, and the score ranges over the full simplex. That result does not give the present error estimates or sampling interface. I make no priority claim.

### A10-C. Joining the estimates

Take $Q=1/\eta$ integral, $M\ge2$. Suppose $A>0$ and a known $0<L_0=2^{-nb}\le A$. C1 supplies such a scale from a positive one-letter overlap at least $2^{-b}$. A zero flag or positive lower promise on nonzero inputs is separate. At $A=0$ the risk and score vanish, so return zero directly. A sampler normalized by zero is undefined.

For $\beta=J/(J+1)$ and positive integer $J$, Bernoulli gives $\beta^n\ge1-n/(J+1)\ge1-n/J$ and $\beta^J\le1/2$ from $(1+1/J)^J\ge2$. One sufficient choice is
$$
J=nQ,\qquad d=J\big(nb+(n+2)\lceil\log_2 M\rceil+\lceil\log_2 Q\rceil\big).
$$
Then $1-c\le\eta$ and $M^2\delta\le\eta L_0$. Since $0\le T_w\le A$, the integrated mass and each objective lose at most $2\eta A$. Under the **exact** common law of rounded products, weighting by $H(y)$ gives mass $Y$ and objective $Z_w$. After normalization the resulting finite law therefore meets the T11-C inputs when $\eta\le1/4$. Reaching this law efficiently requires further work.

[T13](T13_coord_10.md) handles the sampling problem separately. Rounded prefix probabilities can induce different joint one-letter laws for different pairs. If their $\ell^1$ errors against the common law are at most $e$, tensor telescoping costs at most $ne$ per pair. Since both $\min(y_i,y_j)$ and $\min(y_i,y_j)h_w(y)$ are bounded by $M^n$, a sufficient uniform discrepancy budget is $\binom M2 M^n ne\le\eta A$. Apply $Hh_w=G_w$ under the common law. The law of successive optimizer inputs must remain fixed given the past.

$A/2\le A'\le2A$ and $\lvert A'P-T\rvert\le10\eta A$ suffice. On T11's success event the average $\bar D$ gives
$$
|A'\bar D-T|\le6\eta A'+10\eta A\le22\eta A,\qquad
y_*=\max(0,A'\bar D-44\eta A').
$$
At $440M^3\eta\le1$ the T9 tolerance $22\eta$ is valid and $0\le T-y_*\le110\eta A\le r/(4M)$, $r=e_n^\star$. This is the specific witness $T$ for [Approved](../../Statement/ScorePrecision.lean#L12-L17). The existential definition allows another witness at the same $(n,M,r,B)$, where $B$ is the full frozen mixture.

## Tightness and cost

Keep a fixed unrestricted array of experiments indexed by $(n,M)$, and for each $\gamma>0$ follow the exponential and linear ceiling paths on eligible rows. All conclusions about $y_*$ use the successful-estimate conditions above, eventually for limits.

| Test | Full optimized mixture $B$ | Conditional output $y_*$ |
| --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B\le r$ by F1 | Same sandwich by [P1](P1_coord_01.md), hence $1-\sqrt{1-B}\le y_*\le1-(1-B)^2$ |
| Error exponents | Both lower and upper limits agree with the risk on exponential and linear paths | Both agree on each path by $r/2\le y_*\le r$, with simultaneous zeros |
| Success exponents | Exponential paths can lose a factor two by [I3](I3_formal_02.md). Both linear limits vanish. | On exponential paths both limits agree by $1-r\le1-y_*\le3(1-r)$. On linear paths both vanish by $1-r\ge1/M$. |
| Rates with limits zero and one | Both sets preserved separately on each grid | Both preserved separately on each grid, including boundary membership |

For a single fixed path, summable failure budgets give eventual success almost surely by the union bound on tails. Simultaneous guarantees for all rates can instead use a summable allocation over the countable cells, for example $\xi_0/[n(n+1)M(M+1)]$ split between optimization and sampling. These statements require a common probability space for the runs. None certifies a particular answer without a success condition.

**Optimizer arithmetic.** With $p=M+2$ and $Q$ as above, let $L$ bound the bit length of one rational vector, $Q$ and rational $0<\xi<1$. For the T10 coefficients $C_i,D_i$ and sum $S$ of $p$th powers, return zero at $H=0$. Otherwise $S>0$ and the gain is at least $t$ exactly when $C_i\ge t$ and $(C_i-t)^p S^{p-1}\ge D_i^p$. The sign check matters at even $p$. Lower rounding on ticks $k/(2Q)$, $0\le k\le2MQ^2$, costs at most $\eta/2$ in each coordinate. Multiplying unnormalized weights by $2MQ^3+k$ implements the update exactly. With $h=1+\lceil\log_2(2MQ^3+1)\rceil$ the weights fit in $O(Nh)$ bits. Using a common denominator per vector, the nested powers need $O(p^2(L+Nh))$ bits. Summing unreduced dot products by multiplying denominators can require $O(N^2h)$ bits. Put $W=O(p^2(L+Nh)+N^2h)$. A conservative schoolbook bound outside the sampler is $O(N(L+M^2+Mph)W^2)$ bit operations and $O((L+M+N)W)$ bits of memory. Computing $N=\max(MQ^3\max(1,\lceil\log_2 M\rceil),\lceil2Q^2/\xi\rceil)$ includes the budget's encoding and division. Dependence on $\xi^{-1}$ is polynomial, which can be exponential in its bit length.

**Grid size.** A coordinate has at most $d+2$ letter bins, requiring $O(d\log(J+1)+\log M)$ bits per explicit rational boundary. A rounded product is zero or $M^n\beta^k$, $0\le k\le nd$. Thus one sampled vector uses $O(M(1+n\log M+nd\log(J+1)))$ bits as explicit rationals. There are up to $(d+2)^M$ joint letter bins. Querying all their probabilities separately or expanding the $D^N$ path recursion can be prohibitive. The analytic comparator remains [X2](X2_coord_02.md).

For $Q=\Theta(M^3)$ satisfying the tolerance, write $m=e^{n\gamma}$ on exponential paths and $m=n\gamma$ on linear paths. Constants below hold eventually for fixed $\gamma>0$.

| Quantity | General $n,M$ | Exponential ceiling | Linear ceiling |
| --- | --- | --- | --- |
| Levels and vector calls | $d=O(n^2M^3(b+\log M))$, $N$ vectors | $d=O(n^2m^3(b+n\gamma))$, one per step | $d=O(n^2m^3(b+\log m))$, one per step |
| Optimization | $M$ nonnegative weights, one sum constraint, $N=O(M^{10}\log(2M)+M^6/\xi)$ | $O(m)$ coordinates, $O(m^{10}(1+n\gamma)+m^6/\xi)$ steps | $O(m)$ coordinates, $O(m^{10}\log(2m)+m^6/\xi)$ steps |
| Work, precision and memory | Polynomial in $n,M,b,1/\xi,L$ outside the sampler, plus law preparation and sampler costs | Exponential dependence on $n$ through $m$, even for fixed confidence | Polynomial in $n$ when auxiliary lengths, inverse budget and sampling costs are polynomial |

The number of levels grows with $n$ even at fixed $M$. There is no uniform bound on $b$ in terms of $n,M$ alone. These evaluation calculations are informal and do not establish a deterministic polynomial algorithm or a general impossibility result.

## Exact diagnostics

Python 3.14.10, both commands exited zero. These finite checks challenge the arguments independently. The general statements still require proof.

For T11 take $M=2$, equiprobable vectors $(0,0),(1,1)$, $Q=32$, $N=2Q^3$. Symmetry keeps the uniform start fixed under lower-rounded gains. The optimal normalized score of the second vector is $c=1-2^{-3/4}$ by convexity of fourth powers, so $P=c/2$. Its gain on this history is $25/64$ after rounding. The horizon condition holds since $N\alpha\eta=1$. Count both tails directly by binomial coefficients. Output shows the last bad lower count, first bad upper count, bit length of the positive failure numerator, denominator exponent and theoretical probability bound. Reusing one Bernoulli draw forever would force a bad endpoint with probability one.

```sh
python3 - <<'PY'
from fractions import Fraction as F
from math import comb
Q = 32
N = 2*Q**3
lo, hi = F(40539644,10**8), F(40539645,10**8)
assert (1-hi)**4 < F(1,8) < (1-lo)**4
g = F(25,2*Q)
assert g < lo < hi < g+F(1,2*Q)
def cuts(c):
    return tuple((c/2 + F(a,Q))*N/g for a in (-6,2))
l, u = (int(x) for x in cuts(lo))
assert all(l < x < l+1 and u < y < u+1 for x,y in [cuts(lo),cuts(hi)])
def head(k):
    v = s = 1
    for i in range(1,k+1):
        v = v*(N+1-i)//i
        s += v
    assert v == comb(N,k)
    return s
b = head(l) + head(N-u-1)
assert 0 < b*N < (2*Q**2 << N)
print(l,u+1,b.bit_length(),N,F(2*Q**2,N))
PY
```

```text
2549 44493 59340 65536 1/32
```

For T12 let the mean law be uniform on seven letters. Row sums of three and column sums of seven certify this density table. Check all two-letter samples and three weights including zeros. The fifth roots are enclosed by rational bisection with width $2^{-40}$, with exact zero deficits on single-coordinate supports. Output gives $\beta,d$, the count of positive coordinates lost across all products and the exact masses $A,Y$. Moving depth from 23 to 24 changes whether the rare letter coordinate survives.

```sh
python3 - <<'PY'
from fractions import Fraction as F
from itertools import product, combinations
a = F(1,256)
X = [(3,0,0),(0,2,1),(1,1,1),(0,1,2),(a,3-a,0),(0,a,3-a),(3-a,0,a)]
assert all(sum(x)==3 for x in X) and all(sum(c)==len(X) for c in zip(*X))
R = 2**40
def bounds(v,w):
    q = [F(x*b,sum(w)) for x,b in zip(v,w)]
    t = sum(q)
    if sum(x>0 for x in q)<2: return 0,0
    s = sum((x*R)**5 for x in q)
    l,h = 0,int(t*R)+1
    while h-l>1:
        m = (l+h)//2
        if m**5<=s: l = m
        else: h = m
    assert l**5<=s<h**5
    return max(0,t-F(h,R)),t-F(l,R)
def H(v):
    return sum(min(pair) for pair in combinations(v,2))
for b,d in [(F(0),1),(F(1),4),(F(1,2),0),(F(3,4),23),(F(3,4),24)]:
    D = 9*b**d
    levels = [3*b**k for k in range(d+1)]
    def grid(x): return max([0]+[v for v in levels if v<=x])
    A = Y = cut = 0
    for r,s in product(X,repeat=2):
        x = [v*u for v,u in zip(r,s)]
        y = [grid(v)*grid(u) for v,u in zip(r,s)]
        assert all(0<=l<=h and b*b*h<=l+D for l,h in zip(y,x))
        cut += sum(l==0<h for l,h in zip(y,x))
        A += H(x)
        Y += H(y)
        for w in [(0,2,1),(2,1,3),(1,0,0)]:
            lo,hi = bounds(x,w)
            l,h = bounds(y,w)
            assert h<=lo and b*b*hi<=l+D
    assert Y<=A and b*b*A<=Y+9*D*len(X)**2
    print(b,d,cut,F(A,len(X)**2),F(Y,len(X)**2))
PY
```

```text
0 1 65 122149/458752 0
1 4 65 122149/458752 0
1/2 0 65 122149/458752 0
3/4 23 25 122149/458752 741393/3211264
3/4 24 0 122149/458752 898907237003798423245468314459/3882179963198952542083653566464
```

## Formal verification and outcome

I checked the source types against the mathematics. The coordinator owns the build, axiom checks and both replays. With [pinned versions](../ENVIRONMENT.md), the command for each row is `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y` substituting the two columns. The final row bundles the earlier conclusions, restricting the finite-grid statement to $0\le\beta\le1$. Logs and exit statuses remain pending at review.

| Claim | Exact type | Revision | X | Y |
| --- | --- | --- | --- | --- |
| T9 and T10 | [Proposal and finite optimizer](../../Statement/ProposalOptimizer.lean#L14-L52) | `f47941a` | ProposalOptimizer | proposalOptimizer |
| A10-O | [Online probability](../../Statement/OnlineOptimizer.lean#L10-L20) | `c812568` | OnlineOptimizer | MW.online |
| A10-G | [Grid membership](../../Statement/DensityGrid.lean#L22-L23) | `74592b9` | DensityGrid | Power.grid_finite |
| A10-G | [Integrated comparison](../../Statement/DensityIntegral.lean#L51-L60) | `d4a08cd` | DensityIntegral | Experiment.rounded_integrals |
| A10-C | [Level budget](../../Statement/GridBudget.lean#L11-L13) | `416f96d` | GridBudget | Power.grid_budget |
| Joint | [All conjuncts](../../Statement/Streaming.lean#L15-L78) | `b7dd371` | Streaming | streaming |

No open objection to the joint type. The [first component](../../Statement/Streaming.lean#L16-L53) preserves the domination hypothesis for translating proposal estimates into risk guarantees. The [online component](../../Statement/Streaming.lean#L54-L64) has a fresh finite proposal as input. The [grid components](../../Statement/Streaming.lean#L65-L78) do not construct this input. The implementation, oracle precision, sampling costs and total failure allocation require separate verification. Continue with [T13](T13_coord_10.md) and replay the joint declaration at `b7dd371`.
