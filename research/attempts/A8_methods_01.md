# Independent methods review

[Shared board](../BOARD.md) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A8_methods_01 · A8 |
| Agent and date claimed | methods_audit, 2026-12-21 |
| Starting revision | `dfe54b2` on `research/strong-converse`. Claim published at `e312a0e`. |
| Exact question and method | Independently reconstruct [I9](I9_agree_01.md) and [T10](T10_coord_06.md), compare Lean types and primary sources, challenge edge cases, reproduce computations and cost both grids. Examine [I10](I10_agree_02.md) as available. |
| Dependencies and their verification status | Frozen formulation and F1 verified. [T2](T2_coord_01.md), [T9](T9_coord_05.md), T10, [L2](L2_lit_01.md) and I8–10 are partial or awaiting replay. The coordinator handles the Lean checks. |

## Claims

Each row is a sketch until the project verification procedure succeeds. The reviewed types and mathematical scope are given below.

| Claim | Exact scope | Label | Disposition |
| --- | --- | --- | --- |
| A8-W | For every finite field of order $q$, integer $t\ge2$ with $4t^2\le q$, and arbitrary fixed coordinatewise bijections, I9-W gives uniform projections through $t$, the two agreement formulas and the absolute gap. | sketch | No objection at `902ac74`. |
| A8-M | For all admissible sequences of real gains and updates as in MW.regret and MW.estimate_bound, the regret inequality holds and the estimate is between $\sup F-3\eta$ and $\sup F+\eta$ under the extra assumptions below. | sketch | No objection at `059c43f`. |
| A8-G | For $M\ge1$, all simplex weights and all nonnegative vectors $z$, Power.gain supplies an exact nonnegative linear upper support for the normalized score, including zeros. | sketch | No objection at `2ca0063`. |
| A8-F | For $M\ge1$, $0<\eta\le1$, any fixed finite probability vector and nonnegative input vectors, the smoothed direction has entries in $[0,M/\eta]$. The stated capped approximation assumptions and horizon imply the unsmoothed value interval $[\sup F-4\eta,\sup F+\eta]$. | sketch | No objection at `f95664e` or `d375286`. |
| A8-C | Conditional implementation for a finite uniform collection of $m\ge1$ rational vectors with known common denominator for each vector, under the size, precision and update assumptions below. | sketch | This cost derivation still needs independent review. |
| A8-R | Exact comparison on a rational grid for the pulled coefficients with any rational finite probability vector, integer $1/\eta$ and rational nonnegative vectors. | sketch | Coordinator's alternative is valid under the bit qualifications below. |
| A8-V | For any law on $q$-ary words, $q\ge2$, uniform on every projection of size at most $t$, the centered product coefficient $\lambda_S$ defined below is nonnegative and at most $(q-1)^{-t}$ for $\lvert S\rvert\ge t$. | sketch | I contributed this simplification to I10. An independent agent must review it. |

## Attempt history

| Date and revision | Step | Outcome | First gap or loss | What survives |
| --- | --- | --- | --- | --- |
| 2026-12-21, `902ac74` | Reconstruct I9-W from projections and a monic polynomial count | Types agree | Taking $t=q$ can erase the gap | The size condition suffices |
| 2026-12-21, `059c43f` | Derive regret from unnormalized weights | Types agree | No oracle construction in this type | Pathwise regret and a conditional value interval |
| 2026-12-21, `2ca0063` | Check all degeneracies of the normalized support | Types agree | Unsmoothed gains can be arbitrarily large | Smoothing controls all gains |
| 2026-12-21, after publication | Challenge the I10 coefficient estimate by summing the nonnegative quadratic forms | Stronger bound reported to agreement and coordinator | Cannot independently audit the adopted argument | Separate reviewer needed |
| 2026-12-21, `f95664e` and `d375286` | Audit smoothed supports and finite optimizer | Types agree | No sampling, oracle complexity or bit cost in this type | Deterministic optimization interval |

## Independent audit

### A8-W. Agreement of two words

Fix the *same* bijection of the field alphabet at each position in both draws. The difference of their unpermuted polynomials is uniform on the $q^t$ coefficient tuples. A nonzero polynomial of degree below $t$ has at most $t-1$ roots. Restriction to $t$ distinct positions has no nontrivial kernel and hence is bijective, and the coordinate maps preserve that property. Smaller restrictions follow by projection. Thus a collision has probability $q^{-t}$, and for the agreement count $K$ one has $\mathbb E\binom Kj=\binom qj q^{-j}$ through $t$.

For an independent derivation, count nonzero polynomials with no zeros. Prescribing $j<t$ distinct roots leaves $q^{t-j}-1$ nonzero choices. No nonzero polynomial vanishes in $t$ positions. Inclusion-exclusion gives
$$
P_0=q^{-t}\sum_{j=0}^{t-1}(-1)^j\binom qj(q^{t-j}-1)
=\sum_{j<t}(-1)^j a_j+(-1)^t(t/q)a_t,\qquad a_j=\binom qj/q^j .
$$
This is exactly the full-weight specialization of [Ezerman, Grassl and Solé, §II, Eq. (2)](https://arxiv.org/pdf/0908.1669#page=1) with length $q$, dimension $t$ and distance $q-t+1$. The permutations need not preserve linearity, only equality. The linear code used in the calculation precedes permutation.

Two independent uniform words miss everywhere with probability $U_0=(1-1/q)^q$. Because $a_{j+1}/a_j=(q-j)/(q(j+1))$ up to the last term, the signed difference $(-1)^t(U_0-P_0)$ lies between $a_t(1-1/(t+1)-t/q)$ and $a_t$. The product $t!a_t$ is at least $1-\sum_{j<t} j/q\ge7/8$ by $\prod_i(1-x_i)\ge 1-\sum_i x_i$ on the unit cube. This proves the stated constants $1/(4t!)$ and $1/t!$ under $q\ge4t^2$. The exact type uses two independent uniform seeds, allows characteristic two, and never averages different permutations on the two sides. Resampling permutations for each seed would instead produce two independent uniform words. At $t=q$, evaluation already fills the full word space and gives zero gap. Neither challenge affects the stated theorem. The general signed-weight version of the moment argument was reviewed in [A7](A7_scope_01.md).

### A8-M. Optimization with inexact supports

Write $M$ for the number of labels, $\alpha>0$ for the step, and $g_t\ge0$ with $\alpha g_{ti}\le\eta$ for every time and label. Set $u_{0i}=1$ and $u_{t+1,i}=u_{ti}(1+\alpha g_{ti})$. Normalization gives exactly the MW.step recursion starting from uniform weights. For $A_t=w_t\cdot g_t$, $U_t=\sum_i u_{ti}$,
$$
\log(U_N/M)=\sum_{t<N}\log(1+\alpha A_t)\le\alpha\sum_{t<N}A_t .
$$
The bound $\log(1+x)\ge x-x^2$ for $x\ge0$ gives $\log U_N\ge\log u_{Ni}\ge\alpha(1-\eta)\sum_{t<N}g_{ti}$. Average the last inequality under **any** simplex comparator $v$, allowing zero coordinates. Subtraction yields the precise regret type for all $N\ge0$. The gain sequence can react to previous answers. No independence is used.

This is a corollary of the Prod update in [Cesa-Bianchi, Mansour and Stoltz, Lemma 2, pp. 8–9](https://arxiv.org/pdf/math/0602629#page=8). Their learning rate is $\alpha$, and nonnegative payoffs admit the required negative lower bound $-1/(2\alpha)$. Bound their quadratic correction by $\eta$ times cumulative payoff and average over experts. Their lemma concerns a single comparator action.

In the second type let $0\le\eta\le1$, $N>0$, $\log M\le\alpha\eta N$, and $F(v)\le1$ for all simplex points. For every $t<N$ assume $F(v)\le v\cdot g_t+\eta$ for every $v$ and $A_t\le F(w_t)+\eta$. Then $(1-\eta)v\cdot g_t\ge (1-\eta)(F(v)-\eta)\ge F(v)-2\eta$. Divide regret by $\alpha N$, use the horizon, then take the supremum over $v$. The upper estimate follows by averaging the second support inequality. No maximizer, concavity, positive lower bound on $F$, or derivative is required. This estimates the value. It gives no assertion about the last iterate. A finite transcript extends by zero gains and constant weights for the all-time update and cap assumptions. At $\eta=0$ the positive horizon condition cannot hold for $M\ge2$. At $N=0$ only regret applies.

### A8-G. Normalized upper support

Let $p=M+2$, $x_i=w_i z_i$, $H=\sum_{i<j}\min(z_i,z_j)$ and $h_w=(\sum_i x_i-\|x\|_p)/H$ with zero convention. For any $p>1$ and $\|x\|_p>0$ define $d_i=(x_i/\|x\|_p)^{p-1}$. Its conjugate norm is one, $x\cdot d=\|x\|_p$, and $0\le d_i\le1$. This is the duality functional from [Muga and van der Zee, Eqs. (2.3)–(2.4)](https://nottingham-repository.worktribe.com/index.php/OutputFile/2463151#page=5), divided by the norm on nonzero vectors. Taking disjoint unit intervals with constant values recovers the finite sum. At $x=0$ select $d=0$. Hölder gives $y\cdot d\le\|y\|_p$ in both cases. Therefore $r_i=z_i(1-d_i)/H$ is nonnegative, $w\cdot r=h_w$, and $v\cdot r\ge h_v$ for every comparator. If $H=0$, at most one coordinate of $z$ is positive. Every score and every gain then vanishes. For $H>0$ and $x=0$, $r=z/H$ is a valid supergradient, and differentiability is unnecessary.

For $w=(0,1),\, z=(R,1),\,R>1$, the first gain equals $R$. For $w=(1/(2R),1-1/(2R))$ it still grows linearly in $R$. Just keeping iterates positive is insufficient for the scaled cap. Smoothed weights or another quantitative bound are essential for this use of MW.estimate_bound.

### A8-F. Smoothed directions and a finite optimizer

Fix $M\ge2$, $0<\eta\le1$ and $u(w)=(1-\eta)w+\eta\mathbf1/M$. For $r$ at $u(w)$ use $g_i=(1-\eta)r_i+(\eta/M)\sum_j r_j$. Every $r_i\le M/\eta$ because $0\le(\eta/M)r_i\le u(w)\cdot r\le1$. The pullback is a convex combination of these entries and has the same bounds. Its evaluation at any $v$ is $u(v)\cdot r$. This supports the smoothed objective with equality at $w$. Also $h_{u(w)}=u(w)\cdot r\ge(1-\eta)w\cdot r\ge(1-\eta)h_w\ge h_w-\eta$. The proof holds at $\eta=1$. Averaging over any fixed finite probability vector $\pi$, including zero coordinates, preserves all inequalities.

Let $F(w)=\sum_j\pi_j h_w(z_j)$, with $z_j\ge0$. Coordinate error $\le\eta$ in the averaged pullbacks gives error $\le\eta$ in every simplex dot product. Clipping to $[0,M/\eta]$ preserves that error. With $\alpha=\eta^2/M$ and $N=\lceil M\lceil\log_2 M\rceil/\eta^3\rceil$, A8-M estimates the smoothed supremum. The unsmoothed and smoothed suprema differ by at most $\eta$, with the latter no larger. Thus the estimate lies in $[\sup F-4\eta,\sup F+\eta]$.

The Lean theorem permits $M=1$ with a separate $N>0$ hypothesis, so replace the displayed horizon by its maximum with one in this degenerate case. A vector of weights in dimension zero cannot sum to one. In the implementation, $G$ must be a single deterministic function obeying the error and cap assumptions at every simplex point. Define it by exact order comparisons, even on real inputs. Only rational inputs are reachable when using rational steps and rounded directions. An arbitrary history-dependent sequence would require the more general regret statement.

### A8-C. Conditional implementation and quantitative checks

For [T9](T9_coord_05.md) put $K=M(M-1)/2$, $C=4096MK$, $\eta=1/C$ with $M\ge2$. Write $A$ for the original overlap mass, $A'$ for its simulation approximation and $T$ for the exact power score. Conditional on $A/2\le A'\le2A$, uniform objective discrepancy at most $10\eta A$ in the unnormalized simulation, and smoothed empirical discrepancy at most $2\eta$ in the normalized objective, the output $z=A'\operatorname{estimate}$ satisfies
$$
\lvert z-T\rvert\le 10\eta A+(1+2+3)\eta A'\le22\eta A .
$$
The three summands in parentheses account for smoothing, concentration and optimization. The bound remains within $30\eta A$ for the conservative T9 choice, and $20M^3(30\eta)=(1200/4096)M/(M-1)\le1$. Therefore clipping after subtracting $60\eta A'$ is sufficient under these hypotheses. At $A=0$ there is no normalized probability distribution to draw from and a separate zero decision is required.

**Bit accounting for a uniform empirical objective.** Suppose each of $m\ge1$ retained vectors is a list of integers with a shared positive denominator and each such integer, including the denominator, has bit length at most $W$. Assume the vectors are already supplied. For $H>0$ the norm $R=\|u(w)z\|_p$ satisfies
$$
2^{-W}\eta/M\le R\le 2^W,\qquad H\ge 2^{-W}.
$$
Use the *upper* endpoint $r^+$ in a rational bisection of $R$. For $s\ge R$, the derivative with respect to $s$ of $z_i[1-(u_i z_i/s)^{p-1}]/H$ has magnitude at most
$$
(p-1)2^{3W} M/\eta,
$$
since $u_i z_i\le R$. From the bracket $[0,2^W]$, $b_0=\lceil4W+\log_2(4(p-1)M/\eta^2)\rceil$ bisections ensure error at most $\eta/4$ in each gain. Handle $H=0$ exactly. Use dyadic denominator $Q=2^{\lceil\log_2(4/\eta)\rceil}$, rounding each gain down before averaging or pulling back. Clip and round the averaged pullback down to the same dyadic grid. The endpoint $M/\eta=MC$ is integral. Each extra rounding costs at most $\eta/4$. The total error is at most $3\eta/4$ and leaves the cap intact.

Represent weights by a vector of positive integers starting at all ones. For rounded direction $a_i/Q$ multiply each entry by $MC^2 Q+a_i$ and normalize only when needed. The common factor cancels exactly, so weight rounding is unnecessary. The entries and their sum have $L=O(N\log(MC))$ bits. An exact naive running sum of $N$ rational weighted gains may need $O(NL)$ bits through multiplying the denominators. Using $L$ for that sum without a separate rounding argument would undercount.

Let $B=O(p(W+b_0+L+\log(mM+1)))$. The norm comparison uses exact $p$th powers of common-denominator numbers, with that bit bound also covering each partial sum. The rational upper-endpoint derivative expressions need the same bit order. A single vector costs $O(M^2+(M+b_0)\log p)$ integer operations by direct pair summation and binary powering. Compute the sum of $p$th powers once for each vector at each iterate. A conservative schoolbook upper bound in bits is
$$
O\left(Nm[M^2+(M+b_0)\log p]B^2+N(NL)^2\right)
$$
for arithmetic, with $O(mMW+MB+NL)$ working bits including all vectors. This charges the final weighted sum separately. It assumes a uniform empirical average. Arbitrary exact real weights in the mathematical theorem have no such bit specification.

### A8-R. Exact rational comparisons

The coordinator proposed a separate implementation. In this paragraph set $Q=1/\eta$ integral, $x=u(w)z$ coordinatewise and $S_0=\sum_i x_i^p$. If $H=0$ return zeros. Otherwise $S_0>0$ and each pulled direction before averaging equals
$$
c_i-d_i/S_0^{(p-1)/p},\qquad
c_i=\frac{(1-\eta)z_i+\eta\sum_j z_j/M}{H},\quad
d_i=\frac{(1-\eta)z_i x_i^{p-1}+\eta\sum_j z_j x_j^{p-1}/M}{H}.
$$
These three quantities $S_0,c_i,d_i$ are rational for rational $z,w$. The direction is at least a grid value $s$ precisely if $c_i\ge s$ and $(c_i-s)^p S_0^{p-1}\ge d_i^p$. The sign check is essential at even $p$. Binary search on $s=k/(2Q)$ for $0\le k\le2MQ^2$ gives the lower rounding, including exact equality at both endpoints. Average over $\pi$ exactly and round down again to that grid. Both errors combined are less than $1/Q$ and the cap still holds. The factor in the integer update is now $2MQ^3+k$. There is no approximation of a root in this method.

With $W,L$ as above, use common denominators per vector before forming powers. Each comparison uses $O(p^2(W+L+\log(MQ)))$ bits inclusive of the second powering, and $O(\log p)$ integer operations after the per-vector preparation. There are $O(\log(2MQ^2+1))$ comparisons per coordinate. Rational $\pi$ may add up to the sum of its input bit lengths to the working precision of the weighted sums. The iteration count and polynomial scaling in the cost table still apply with this replacement and the cost of reading $\pi$ included.

### A8-V. Coefficient argument contributed to I10

Let $W,W'$ be independent words of the same law on a finite alphabet of size $q\ge2$. Write
$$
K_i=(q1_{\{W_i=W'_i\}}-1)/(q-1),\qquad
\lambda_S=\mathbb E\prod_{i\in S}K_i .
$$
For one symbol, the map $x\mapsto(\sqrt{q/(q-1)}(1_{\{x=a\}}-1/q))_a$ has Gram matrix $K$. Tensoring gives $\lambda_S\ge0$ as a squared mean norm. A nonempty $S$ of size at most $t$ has $\lambda_S=0$ by uniformity of both projections. For $\lvert S\rvert\ge t$ take $B\subseteq S$ of size $t$. Then
$$
1\ \ge\ \mathbb E\, q^t1_{\{W_B=W'_B\}}\prod_{i\in S\setminus B}K_i
=\sum_{J\subseteq B}(q-1)^{|J|}\lambda_{J\cup(S\setminus B)}
\ \ge\ (q-1)^t\lambda_S.
$$
The first inequality uses $\lvert K_i\rvert\le1$ and $\Pr(W_B=W'_B)=q^{-t}$. The expansion uses $1+(q-1)K_i=q1_{\{W_i=W'_i\}}$. For $2t\le q$, Bernoulli gives $(1-1/q)^t\ge1/2$, hence $(q-1)^{-t}\le2q^{-t}$. No collision restriction on the other coordinates was needed. This argument is now part of [AgreementProjection](../../Statement/AgreementProjection.lean#L130-L174). Its formal law is a uniform seed pushed through a finite map, which need not be injective. A claim about arbitrary real mass functions would require a different type.

For context, [Owen, §3, Eqs. (3.1), (3.5) and (3.7)](https://www3.stat.sinica.edu.tw/statistica/oldpdf/a2n27.pdf#page=8) uses the same independent column permutations to estimate a finite population mean. The index-one array has a variance identity there. The displayed extension to higher index assumes no two rows agree in $t+1$ columns. An arbitrary uniform-through-$t$ law can violate that condition. No priority claim is made for the present inequality.

A separate check of the permutation identity is possible by conditioning on the inputs in a coordinate. Equal inputs give the uniform diagonal pair. Unequal ones give a uniform ordered distinct pair. Relative to the uniform product on outputs, their densities are $q1_{\{u=v\}}$ and $q1_{\{u\ne v\}}/(q-1)$ respectively. Both equal $1+K_i(q1_{\{u=v\}}-1)$. Multiply across independent permutations and expand over subsets. The empty component is the squared mean. This check covers the density expansion only. A8-V still requires a reviewer independent of its authors.

## Tightness and cost

All cells are indexed by a fixed array of experiments, with every $\gamma>0$ evaluated on both ceiling paths. Write $r=e_n^\star$, $S=1-r$, $B_*$ for the frozen full mixture, $y$ for the clipped estimate. The implications for $y$ use the deterministic hypotheses above together with [T9](T9_coord_05.md) and the verified [Synthesis](X2_coord_02.md) comparisons. They carry no unconditional probability claim.

| Test | Full mixture | Conditional estimate and scope |
| --- | --- | --- |
| Finite guarantee | $1-\sqrt S\le B_*\le r$ by F1 | $1-\sqrt S\le y\le r$ and hence $1-\sqrt{1-B_*}\le y\le1-(1-B_*)^2$. I9 and I10 alone supply no risk comparison. |
| Error exponents | Both lower and upper limits preserved on exponential and linear paths | Same on each grid by $r/2\le y\le r$, including simultaneous zeros |
| Success exponents | Exponential paths may lose half by I3, both linear limits vanish | Both lower and upper limits preserved on exponential paths by $S\le1-y\le3S$. Both vanish on linear paths by $S\ge1/M$. |
| Rate sets | Both limit sets preserved separately in both grids | Same, including all boundaries. Random estimates would require simultaneous or eventual guarantees on the relevant cells. |

For I9 take the [L2](L2_lit_01.md) choice $q=\Theta(M^{1/8})$, $t=\lfloor\sqrt{\log q}\rfloor$. The cost for I9 is the arithmetic of its two known probabilities. The T10 rows describe the conditional optimizer once $m$ vectors are available. Dependence on $n$ in vector preparation and precision remains in [T2](T2_coord_01.md).

| Quantity | General $n,M$ | Exponential ceiling | Linear ceiling |
| --- | --- | --- | --- |
| I9 formula and bit cost | $O(t)$ terms, no oracle or optimization. $O(t+\log q)$ integer operations, $O(q\log q)$ bits per register. | $O_\gamma(\sqrt n)$ terms, $O_\gamma(n)$ operations, $O_\gamma(ne^{n\gamma/8})$ bits per register | $O_\gamma(\sqrt{\log n})$ terms, $O_\gamma(\log n)$ operations, $O_\gamma(n^{1/8}\log n)$ bits per register |
| T10 parameters and iterations | One $M$-coordinate simplex, $M$ inequalities and one equality. $N=\Theta(M^{10}\log M)$ averaged directions. | $M=\Theta(e^{n\gamma})$, $N=\Theta_\gamma(ne^{10n\gamma})$ | $M=\Theta_\gamma(n)$, $N=\Theta_\gamma(n^{10}\log n)$ |
| Arithmetic and storage | $Nm$ vector scans, no extra law calls. Bit costs above use $L=O(M^{10}\log^2 M)$ and $b_0=O(W+\log M)$. | $L=O_\gamma(n^2e^{10n\gamma})$, $b_0=O_\gamma(W+n)$. Time and memory $e^{O_\gamma(n)}\operatorname{poly}(m,W)$ | $L=O_\gamma(n^{10}\log^2 n)$, $b_0=O_\gamma(W+\log n)$. Time and memory polynomial in $n,m,W$ |

For the conditional estimate, T2's batch size at failure budget $\delta$ scales as $O(M^7\log M+M^6\log(1/\delta))$. The costs of preparing each vector, positive overlap scale and scalar law queries are additional. A deterministic finite batch of unrestricted size can already be too large. The T10 iteration count cannot by itself bound that size. The algebra of an iteration may be reused, but counting all iterations and samples is necessary for the numerical procedure.

## Impossibility and recovery

I9 separates the no-agreement probabilities of two count laws matching all binomial moments through $t$. The full-agreement statistic distinguishes this particular pair too. The general deterministic access class in L2 admits arbitrary adaptive single-observation scalar integrands. To transfer the gap one still needs the exact correction, legal experiment construction and a quantitative contradiction at the target precision. No failure of a tightness test follows just from this pair. T10 assumes a supplied direction sequence satisfying deterministic conditions. Neither its real-vector version nor the finite-batch cost calculation supplies a deterministic polynomial method of obtaining those inputs.

## Independent computations

No experimental outputs are needed for either theorem. The following separate diagnostics ran under Python 3.14.10, exit 0. They are reproducible from a shell using the code block below. They are checks on the derivations, with no universal inference from the finite examples.

For the fields, divide nonzero polynomials into scalar classes and enumerate monic representatives. At $q=16$ the implementation reduces modulo $x^4+x+1$. The last printed column is the integer floor of $10^5(-1)^t t!(U_0-P_0)$. For variance use a multiset of 27 rows in three ternary coordinates whose two-dimensional projections are uniform. Some rows repeat. Average over all 216 independent column-permutation choices. For MW use $F(v)=\min(2v_0,2v_1,3v_2)$, whose supremum is $3/4$ at $(3/8,3/8,1/4)$. Choose an active slope with alternating error $0$ or $-1/8$. Every gain is at most $3$. The horizon meets $\log3\le4/3$ since $1+4/3+(4/3)^2/2>3$. The printed lower and upper integers divided by $256\cdot2^{20}$ enclose the weighted score by rounding each term down.

The last test computes a dyadic lower root bound by integer bisection. It gives an upper bound for the score and lower bounds for all gains, after clipping negatives to zero. A dyadic error of $2^{-40}$ covers the tested support inequalities. The final large coordinate reproduces the boundary challenge.

```bash
python3 - <<'PY'
from fractions import Fraction as R
from itertools import product, permutations, combinations
from math import comb, factorial

# Enumerate one monic representative of every nonzero scalar class.
for q,t in ((16,2),(17,2),(37,3),(3,3)):
    def step(v,x,a):
        if q != 16:
            return (v*x+a)%q
        u = a
        for k in range(4):
            if x & 1:
                u ^= v
            x >>= 1
            v = (v<<1) ^ (19 if v&8 else 0)
        return u
    roots = [0]*(q+1)
    roots[q] += 1
    for d in range(t):
        for coeff in product(range(q), repeat=d):
            r = 0
            for x in range(q):
                y = 1
                for a in coeff:
                    y = step(y,x,a)
                r += (y==0)
            roots[r] += q-1
    assert sum(roots)==q**t and sum(roots[t:])==1
    assert all(sum(b*comb(k,j) for k,b in enumerate(roots)) ==
               comb(q,j)*q**(t-j) for j in range(t+1))
    predicted = sum((-1)**j * comb(q,j)*(q**(t-j)-1) for j in range(t))
    assert predicted == roots[0]
    gap = (R(q-1,q)**q - R(roots[0],q**t))*(-1)**t * factorial(t)
    if q>=4*t*t:
        assert R(1,4)<=gap<=1
    print(q,t,roots[:t],(100000*gap)//1)

# Test an array formed by appending two shifted copies.
A = [(x,y,(x+y+c)%3) for c in [0,1,1] for x in range(3) for y in range(3)]
U = list(product(range(3),repeat=3))
def f(x,y,z):
    return x**2-8*y*z+3*x*y*z
mean = R(sum(f(*a) for a in U),27)
var = sum((f(*a)-mean)**2 for a in U)/27
sq = 0
for perm in product(permutations(range(3)),repeat=3):
    m = R(sum(f(*(p[i] for i,p in zip(a,perm))) for a in A),27)
    sq += (m-mean)**2
print(mean,var,sq/216)
assert 4*sq/216 <= var

# Optimize F(v)=min(2v0,2v1,3v2), with sup F = 3/4.
# eta = 1/8, alpha = 1/24, N = 256.
D = 2**20
sums = [0,0,0]
lo = 0
u = [1,1,1]
for k in range(256):
    z = [2*u[0],2*u[1],3*u[2]]
    i = z.index(min(z))
    h = [0,0,0]
    h[i] = 8*[2,2,3][i]-(k%2)
    sums[i] += h[i]
    lo += D*u[i]*h[i]//(8*sum(u))
    u = [x*(192+y) for x,y in zip(u,h)]
assert R(7,8)*R(max(sums),8) - R(lo,D) <= 24*R(4,3)
assert 3*D//8 <= lo//256 and (lo+256) <= 256*7*D//8
print(sums,lo,lo+256,256*D,max(u).bit_length())


def support(w,z):
    m = len(z)
    p = m+2
    H = sum(min(i,j) for i,j in combinations(z,2))
    if H==0:
        return R(0),[R(0)]*m
    x = [a*b for a,b in zip(w,z)]
    if sum(x)==0:
        return R(0),[R(i,H) for i in z]
    Q = 2**96
    T = int(Q**p * sum(a**p for a in x))
    a,b = 0,1 << (T.bit_length()//p+1)
    while b-a>1:
        c = (a+b)//2
        if c**p<=T:
            a = c
        else:
            b = c
    assert a**p<=T<b**p
    G = [R(y,H)*max(0,1-(u*Q/a)**(p-1)) for y,u in zip(z,x)]
    return (sum(x)-R(a,Q))/H,G
for m in [2,3]:
    W = [tuple(R(x,5) for x in v) for v in product(range(6),repeat=m) if sum(v)==5]
    count = 0
    for z in product([0,1,2**20],repeat=m):
        data = [(w,*support(w,z)) for w in W]
        for w,h,g in data:
            for v,k,_ in data:
                diff = k-sum(a*b for a,b in zip(v,g))
                assert diff<=R(1,2**40)
                if v==w:
                    assert diff>=0
                count += 1
    print(m,count)
print(support([R(0),R(1)],(2**20,1)))
PY
```

```text
16 2 [15, 240] 59496
17 2 [16, 272] 60284
37 3 [24012, 2664, 23976] 66718
3 3 [8, 12, 6] 0
-10/3 72 2/9
[1506, 1497, 1461] 189440948 189441204 268435456 1953
2 324
3 11907
(Fraction(0, 1), [Fraction(1048576, 1), Fraction(0, 1)])
```

## Formal verification

Source and mathematical review only. Lean 4.37.0-rc1 and Mathlib `31ce06ea` from the [pinned environment](../ENVIRONMENT.md). Run each command at its source revision. The coordinator handles the formal checks. No axiom lists, kernel outcomes or exit statuses are inferred here. The A8-C and A8-R cost derivations have no Lean declarations.

| ID | Exact Lean type | Revision | Command giving module and declaration | Axiom and replays, exit status | Reviewer |
| --- | --- | --- | --- | --- | --- |
| A8-W | [Agreement.polynomial_separation](../../Statement/AgreementWords.lean#L210-L221) | `902ac74` | `bash scripts/verify.sh theorem Statement.AgreementWords MinimaxTesting.Agreement.polynomial_separation` | Pending | A8 |
| A8-M | [MW.regret](../../Statement/Multiplicative.lean#L81-L87) | `059c43f` | `bash scripts/verify.sh theorem Statement.Multiplicative MinimaxTesting.MW.regret` | Pending | A8 |
| A8-M | [MW.estimate_bound](../../Statement/Optimization.lean#L19-L28) | `059c43f` | `bash scripts/verify.sh theorem Statement.Optimization MinimaxTesting.MW.estimate_bound` | Pending | A8 |
| A8-G | [Power.normal_bounds](../../Statement/PowerSupport.lean#L15-L19) | `2ca0063` | `bash scripts/verify.sh theorem Statement.PowerSupport MinimaxTesting.Power.normal_bounds` | Pending | A8 |
| A8-G | [Power.gain_support](../../Statement/PowerSupport.lean#L64-L67) | `2ca0063` | `bash scripts/verify.sh theorem Statement.PowerSupport MinimaxTesting.Power.gain_support` | Pending | A8 |
| A8-F | [MW.mix_support](../../Statement/NormalizedOptimization.lean#L32-L38) | `f95664e` | `bash scripts/verify.sh theorem Statement.NormalizedOptimization MinimaxTesting.MW.mix_support` | Pending | A8 |
| A8-F | [MW.direction_props](../../Statement/FiniteOptimizer.lean#L36-L43) | `d375286` | `bash scripts/verify.sh theorem Statement.FiniteOptimizer MinimaxTesting.MW.direction_props` | Pending | A8 |
| A8-F | [MW.optimize](../../Statement/FiniteOptimizer.lean#L69-L78) | `d375286` | `bash scripts/verify.sh theorem Statement.FiniteOptimizer MinimaxTesting.MW.optimize` | Pending | A8 |
| A8-F and T9 | [proposalOptimizer](../../Statement/ProposalOptimizer.lean#L13-L51) | `f47941a` | `bash scripts/verify.sh theorem Statement.ProposalOptimizer MinimaxTesting.proposalOptimizer` | Pending | A8 |
| A8-V | [Agreement.coefficient_bound](../../Statement/AgreementProjection.lean#L163-L165) | `31d7d6a` | `bash scripts/verify.sh theorem Statement.AgreementProjection MinimaxTesting.Agreement.coefficient_bound` | Pending | Separate review required |
| A8-V | [Agreement.permute_second](../../Statement/AgreementPermutation.lean#L115-L117) | `f95664e` | `bash scripts/verify.sh theorem Statement.AgreementPermutation MinimaxTesting.Agreement.permute_second` | Pending | Separate review required |
| A8-V | [Agreement.permute_variance](../../Statement/AgreementPermutation.lean#L147-L150) | `f95664e` | `bash scripts/verify.sh theorem Statement.AgreementPermutation MinimaxTesting.Agreement.permute_variance` | Pending | Separate review required |
| A8-V | [Agreement.code_variance](../../Statement/AgreementLaw.lean#L65-L69) | `f47941a` | `bash scripts/verify.sh theorem Statement.AgreementLaw MinimaxTesting.Agreement.code_variance` | Pending | Separate review required |
| A8-W | [Agreement.code_gap](../../Statement/AgreementLaw.lean#L80-L83) | `f47941a` | `bash scripts/verify.sh theorem Statement.AgreementLaw MinimaxTesting.Agreement.code_gap` | Pending | A8 |

The [joint type](../../Statement/ProposalOptimizer.lean#L13-L52) at `f47941a` is a conjunction of Experiment.proposal, MW.direction_props and MW.optimize. The experiment clause requires domination after the first two assertions. The other two clauses quantify separately over finite inputs. The nonnegativity hypotheses are present even when the binders are named `_hz`. Replay of this conjunction would check the declared implications. No clause constructs the finite distribution from the observation laws or bounds the error of that construction.

## Outcome

No open mathematical objection to the stated I9-W, T10 or joint deterministic types through `f47941a`. Formal status remains pending. [I10](I10_agree_02.md) needs independent review because its projection bound adopts A8-V. I suggested taking a fresh sample at each update and controlling two sums of bounded scores, one at a fixed population comparator and one at the current iterate chosen from past outcomes. This is tracked in [T11](T11_coord_07.md) and also needs another reviewer. A8 gives no independent verdict on T11. The next algorithmic check is the single-observation simulation with its actual precision, probability and work guarantees. The [board](../BOARD.md#research-avenues) tracks this gap.
