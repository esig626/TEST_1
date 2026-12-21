# A26. Independent source and formula audit

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [L3](L3_sources_01.md) · [Bibliography](../LITERATURE.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A26_sourcecheck_01 / A26 |
| Agent and date claimed | sourcecheck, 2026-12-21 |
| Starting revision | 935a2e7058d5d47cecc38f5b526c925d5b8b7bbafe3e8d6c02dfa8fd46df414a |
| Exact question and method | Check the L3 references and challenge the three optional deductions, separating prior results from sketches and assessing any consequence for the brief. |
| Dependencies and their verification status | L3 is a literature report with three unverified sketches. W1–12 have passed both kernels. |

## Claims

I audited [L3](L3_sources_01.md) at the assignment revision above, published with A26 at `26f6c2e`. The [source guide](../LITERATURE.md) is a bibliography. None of these deductions is used to validate a manuscript. All deductions and challenges below remain **sketches**.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| A26-N | L3-N holds on a finite sample alphabet for every real $p>1$. The loss comparison itself gives no uniform finite success ratio as $M$ increases. | sketch | Pointwise loss and independent norm calculation | Mazuelas et al., Bondugula et al. |
| A26-F | For every frozen experiment, L3-F recovers $r=e_n^\star$. Restricting to one $\delta>0$ and weights at least $\eta/M$ loses at most $(1+M\delta)^n-1+\eta$ for $0<\delta,\eta\le1$. | sketch | Independent density calculation and perturbation bound | F1, Fourier inversion, Young and Hölder |
| A26-A | At each $n,M$, allowing arbitrary spaces and laws, both L3-A envelopes are attained at every $0\le A\le\binom M2$. A method using only $(n,M,A)$ cannot satisfy the four tests jointly. | sketch | Ordered coordinates and exact witnesses | F1 |
| A26-C | The quoted sharpness of the Bayes bounds needs only existence. The converse equality condition in Pinelis v4, Proposition 4, fails in a three-label example. | sketch | Explicit posterior calculation below | Pinelis (3)–(5), (17) |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `26f6c2e` | Read the frozen question, brief, board, guide and L3. Checked the cited passages and challenged each deduction including singular laws. | All three sketches survived. | Two qualifications to the source texts appear below. | L3 uses neither disputed detail. |
| 2026-12-21, `68d2f35` | Reviewed the guide changes and independently checked small instances. | Both source qualifications addressed in substance. | Algorithm 3 has different line numbers in HTML and PDF. | The draw line is unambiguous. |
| 2026-12-21, `d0e0325` | Rechecked the draw-line reference. | The guide uses an edition-independent description. | No open citation objection. | The two source details are documented below. |

## Independent audit

### A26-N. Which statement follows from the loss comparison?

[Mazuelas, Shen and Pérez, Table II and Theorem 1 (6), pp. 3–5](https://arxiv.org/pdf/2007.05447v3#page=4) allow the whole convex compact image of the closed weight simplex. For a finite alphabet with a coarser sigma algebra, first work on its measurable atoms. A randomized rule is a simplex vector at each atom, even on null atoms. At a correct-label probability $q\in[0,1]$ and $\beta=p/(p-1)$, the inequalities
$$1-q^{1/\beta}\le1-q\le\beta(1-q^{1/\beta})$$
follow from $q^{1/\beta}\ge q$ and the tangent line at one. These are [Bondugula et al., (4) and Theorem 2 (18), pp. 3, 5](https://arxiv.org/pdf/2603.19874v3#page=5). Their training uncertainty set (9) fixes the instance marginal, which can vary here. Only the loss inequalities are needed from that paper.

For each rule the worst joint risk over $w_iP_i$ equals the largest label risk, including labels that receive zero weight at another $w$. Both losses are continuous convex functions of the rule. Taking the worst risk and minimizing preserves the inequalities. For the scaled loss the Bayes value is $\beta T_p$ after maximizing over priors. Indeed, with $y_i=w_iP_i(x)$, maximizing $\sum_i y_i h_i^{1/\beta}$ over simplex vectors $h$ gives $\|y\|_p$ by Hölder, attained at $h_i\propto y_i^p$ unless the whole row vanishes, when every rule works. This gives $T_p\le r\le\beta T_p$ without assuming a common optimizer.

As a cross-check, for $m=\max y_i$ and $q=\sum_i y_i$, $\|y\|_p\le m^{1-1/p}q^{1/p}$. Integration and Hölder at a dual minimizer give $1-T_p\le(1-r)^{1-1/p}$. The tangent bound at one recovers L3-N. Also $\|y\|_p\le M^{1/p}m$. These are the inequalities used in [W2](../manuscripts/moments.md) and [W4](../manuscripts/fourier.md) with their specified choice $p=M+2$. The arbitrary-space integral argument uses F1 separately. [Falk, pp. 1–2 and §2, pp. 5–6](https://arxiv.org/pdf/1303.1284v3#page=5) confirms the independent product of generators and the Fréchet normalization $\Gamma(1-1/p)$. A mean-one likelihood vector qualifies, and conditioning on its copies gives the claimed norm. This representation still needs the joint generator.

### A26-F. Inverting the rational kernel independently

[Eberlein, Glau and Papapantoleon, Example 5.7 (5.11), pp. 16–17](https://arxiv.org/pdf/0809.3405v4#page=17) give the maximum payoff transform. For their convention take $K=1$ and $z_i=-t_i-\mathrm i$, so $\mathrm i z_i=1-\mathrm i t_i$ and each imaginary part is negative. [Remarks 3.1 and 3.3 around Theorem 3.2 (3.3), pp. 10–11](https://arxiv.org/pdf/0809.3405v4#page=11) explain how integrability of the payoff transform can replace integrability on the law side. No density for the log likelihood vector is assumed here.

Let $E_0,E_1,\ldots,E_M$ be independent exponentials with rates $M+1,1,\ldots,1$. For $Z_i=E_i+E_0$, the characteristic function divided by $M+1$ is
$$K(t)=\frac1{(M+1-\mathrm i\sum_i t_i)\prod_i(1-\mathrm i t_i)}.$$
The density divided by $M+1$ at $z$ is zero if any coordinate is negative. Otherwise conditioning on $E_0$ gives
$$e^{-\sum_i z_i}\int_0^{\min_i z_i} e^{-u}\,du.$$
This density is continuous at ties and at zero coordinates. To invert, let $h(s)=(1+s^2)^{-1/2}$ and $b=(M+1)/M$. The majorant $h(\sum t_i)\prod h(t_i)$ has integral at most $\|h\|_b^{M+1}$. Indeed $h^{*j}$ has reciprocal norm exponent $1-j/(M+1)$ by Young for $1\le j\le M$, followed by Hölder. The majorant is finite since $b>1$.

With $w_i>0$, put $Y_i=\log w_i+\sum_{j=1}^n\log v_i(X_j)$ as in L3-F. Inverting at $-Y$ and multiplying by $e^{-\sum_iY_i}$ yields $1-\max_i e^{Y_i}$ because all $Y_i\le0$. The multiplier is bounded by $\delta^{-nM}/\prod_i w_i$, so taking expectations under independent $\mu$ draws is valid. Independence gives exactly the factor $L_\delta(t)^n\prod_i w_i^{-(1-\mathrm i t_i)}$. This checks the exponent signs, normalization and power of $M$.

For a quantitative boundary check let $I(w)$ be the dual integral and $I_\delta(w)$ the same expression with each density $f_i$ replaced by $M v_i=\max(f_i,M\delta)$. The average law gives versions $0\le f_i\le M$ even for singular laws. Bounding the difference of maxima by a sum and factoring the integrals gives
$$0\le I_\delta(w)-I(w)\le\sum_iw_i\left[\left(\int Mv_i\,d\mu\right)^n-1\right]\le (1+M\delta)^n-1.$$
Mix a dual minimizer with uniform weights in proportion $\eta$. Convexity and $I\le1$ imply $I(w_\eta)\le1-r+\eta$. Thus for $F_{\delta,\eta}=1-M^n+M^n\sup_{w_i\ge\eta/M}J_\delta(w)$ on the simplex,
$$0\le r-F_{\delta,\eta}\le (1+M\delta)^n-1+\eta.$$
This yields the claimed supremum, without interchanging a limit and an integral over unbounded frequencies uniformly in the parameters. A fixed cutoff can give a negative value. For two disjoint point masses and $n=2$, symmetry makes uniform weights optimal for $I_\delta$ and $F_{\delta,\eta}=-\delta$ although $r=0$. The exact identity survives.

### A26-A. Both envelopes, with an independent upper-bound calculation

Use the sample densities $x_i$ under a common dominating probability $\nu$. At each sample sort the $x_i$ in decreasing order. Their sum of pair minima is $\sum_{j=2}^M(j-1)x_{(j)}$. The factors $j-1$ increase and the densities decrease, so this is at most $(M/2)\sum_{j=2}^M x_{(j)}$ by the reversed sum inequality. Integrate and use uniform prior error to obtain $2A/M^2\le r$. Equivalently, the total variation norm sum in [Pinelis, Theorem 3 (3)–(5), pp. 2–3](https://arxiv.org/pdf/1712.00812v4#page=3) is $(1/M)\sum_{i<j}\int|x_i-x_j|\,d\nu=M-1-2A/M$. This uses the full variation norm.

Fix dual optimal weights $w$ with success $S=1-r\ge1/M$. Write $a_{(j)}$ for the descending order of the $w_ix_i$ at each sample. Each $w_i\le S$, hence
$$S A\ge \int\sum_{j=1}^M(j-1)a_{(j)}\,d\nu.$$
For each integer $1\le k\le M-1$, the integrand is at least $k\sum_j a_{(j)}-\binom{k+1}2 a_{(1)}$. This follows by summing the positive deficits $k-(j-1)$ for $j\le k$. Divide after integration by $S$ and take the maximum over $k$. The result is exactly $A\ge \psi(1/S)$ since the affine functions $kz-\binom{k+1}2$ support the interpolant on $[k,k+1]$. This also verifies the direction of L3's random-threshold argument at zero weights and ties.

* Lower attainment uses blank probability $b$ per draw and a private atom per label. All pair overlaps equal $b^n$, and a uniform draw on an all-blank sample gives risk $b^n(1-1/M)$.
* Upper attainment uses **one-observation** law $P$ for the first $k$ labels where $k+\theta=\psi^{-1}(A)$, $0\le\theta<1$. For $\theta>0$ the extra label uses $P$ conditioned on an event of probability $\theta^{1/n}$. The extra sample law is $P^{\otimes n}$ conditioned on all draws in that event, of probability $\theta$. Its overlap with each repeated law is $\theta$. Private atoms give no other overlap. Putting weights $1/(k+\theta)$ on the repeated laws and $\theta/(k+\theta)$ on the extra one makes the latter weighted density equal to the former on the event and zero elsewhere. The integral of the maximum is $1/(k+\theta)$. At $\theta=0$ omit the extra label, also covering $k=1$ and $k=M$.

Both constructions are available at **every** sample size. They use freely chosen finite alphabets. The upper envelope concerns the unweighted total and minimax risk, distinct from the Bayes problem in Pinelis.

### A26-C. Scope of the primary sources

I found two source details worth isolating. The [guide](../LITERATURE.md) at `68d2f35` addresses both.

* [Pinelis v4, Proposition 4, p. 3](https://arxiv.org/pdf/1712.00812v4#page=3) contains a necessity assertion in addition to existence. For three equally weighted labels and one draw, let each law be half common blank and half private. Then $A=3/2$, $\Delta=1$, and the Bayes error is $1/3=L(1)$. The posterior is uniform or a point mass, never a permutation of $(2/3,1/6,1/6)$ as [equation (17), p. 12](https://arxiv.org/pdf/1712.00812v4#page=12) would require with $d=\Delta$. Pointwise equality can occur at different $d$ since $L$ is affine. The revised guide restricts Proposition 4 to existence.
* [Saad et al. v2, §4, Algorithm 3, PDF p. 5](https://arxiv.org/pdf/2003.03830v2#page=5) have an exponent grouping error on the draw line. The [§4 discussion](https://arxiv.org/html/2003.03830v2#S4) gives $0\le W\le2^k-1$ for $k$ fair bits. The algorithm prints $2^{k-1}$ as the upper endpoint. This is line 6 in HTML, line 4 in the PDF. The revised guide states the correct range. [W12, Theorem 2](../manuscripts/tapes.md) already uses the half-open interval and counts rejection exhaustion.

I also checked the remaining primary passages for the scope described in L3.

| Sources and locations | What the citations support |
| --- | --- |
| [Polyanskiy and Verdú, (34)–(35), p. 5](https://arxiv.org/pdf/1309.0141v1#page=5) and [Bruno et al. v2, Theorem 1 (5), p. 3](https://arxiv.org/pdf/2601.09550#page=3) | Summing tests against one auxiliary law and the binary two-direction bound under mutual absolute continuity. The unversioned Bruno PDF identifies itself as v2. The singular-law extension in W1 needs its own argument. |
| [Routtenberg and Tabrikian, (21), (27)–(28), (33), pp. 6–9](https://arxiv.org/pdf/1005.2880v1#page=6) and [Sason and Verdú, (15), (21), p. 5](https://arxiv.org/pdf/1701.01974v5#page=5), [(165)–(167), Theorem 11, pp. 21–22](https://arxiv.org/pdf/1701.01974v5#page=21), [(206)–(208), Theorem 14, p. 26](https://arxiv.org/pdf/1701.01974v5#page=26) | Fixed-prior posterior norms, maximum limit, entropy comparison and posterior pair minima. The order in the first paper is conjugate to the norm order. |
| [Torgersen, report 3, June 1974, PDF p. 8](https://fileserver-az.core.ac.uk/download/pdf/30906902.pdf#page=8) and [Guţă and Jenčová, §2.2, Theorem 2.8 and following paragraph, p. 8](https://arxiv.org/pdf/quant-ph/0606213v2#page=8) | The indexed scan confirms the Hellinger transform paragraph on equivalence and products. Direct PDF access failed, and I could not independently read the section heading. The latter paper gives the canonical measure criterion and simplex transform. |
| [Owen et al., (4)–(7), Theorem 1, pp. 5–6](https://arxiv.org/pdf/1710.06965v4#page=5) and [Gupta et al., Theorem 3.1 and Corollary 3.2, pp. 11–12](https://arxiv.org/pdf/2006.11430v1#page=11) | Conditional event sampling with inverse multiplicity and approximate minimax optimization with compact parameters, Lipschitz risk and optimization oracles. |
| [Cesa-Bianchi, Mansour and Stoltz, §3, Lemma 2, (6)–(7), pp. 8–9](https://arxiv.org/pdf/math/0602629v1#page=8) and [Cesa-Bianchi, Conconi and Gentile, §2, Lemma 1, p. 3](https://papers.nips.cc/paper_files/paper/2001/file/01931a6925d3de09e5f87419d9d55055-Paper.pdf#page=3) | Multiplicative weights with a quadratic correction and bounded online loss concentration. The guide uses no numerical constant from the second paper. |
| [Bhattacharyya et al., Theorem 5, Definition 7, Algorithm 1, pp. 4–6](https://arxiv.org/pdf/2502.10527v3#page=4) and [Heng, Jacob and Ju, Appendix A, (8)–(11), pp. 9–10](https://arxiv.org/pdf/2012.03103v1#page=9) | Relative approximation from two explicit finite product laws and a recursion for Bernoulli draws conditional on a sum. Additional work is needed for the multivariate likelihood oracle and capped program. |

## Tightness and cost

Fix an arbitrary array of experiments indexed by admissible $(n,M)$ before varying $\gamma>0$. The full mixture $B$ keeps all optimizations. Its column follows [W1](../manuscripts/mixture.md), [W3](../manuscripts/mixture-gap.md) and [W4](../manuscripts/fourier.md). In the sketch columns use fixed $p>1$ and $D=2A/M^2$. The exact L3-F value equals $r\in[B,1-(1-B)^2]$ in the sketch, so both finite sample predicates, including equality, and all lower and upper limits would coincide cell by cell.

| Test | Full mixture | A26-N on finite alphabets | A26-A |
| --- | --- | --- | --- |
| Finite accuracy | $1-\sqrt{1-r}\le B\le r$ | Holds for $p\ge2$ by the independent norm calculation. For $p<2$ identical laws violate it. | At $M\ge3$, $A=1$, the lower envelope $2/M^2$ is below $1-1/\sqrt2$ required at the upper envelope. |
| Error exponent, exponential | Both limits match | Both match since $T_p\ge r/\beta$ | The two witnesses below give different limits. |
| Error exponent, linear | Both limits match | Both match, including zeros | $D\le r\le A=M^2D/2$ since $\psi(z)\ge z-1$. Both limits match, including zeros. |
| Success exponent, exponential | Can lose a factor of two | Identical laws give $1-T_p=M^{1/p-1}$ and exponent $(1-1/p)\gamma$ versus $\gamma$. | Witnesses give different limits. |
| Success exponent, linear | Both limits zero | Both zero | Both zero by $1-D\ge1/M$. |
| Both rate sets, exponential | Coincide including boundaries | Coincide by $r/\beta\le T_p\le r$ and $1-T_p\le(1-r)^{1-1/p}$ | Neither set is determined. |
| Both rate sets, linear | Coincide including boundaries | Same squeeze, including boundaries | Neither set is determined. |

For L3-F the input is a parameterized exact one-observation integral. Dimensions and displayed terms are $O(M)$, hence $O(e^{n\gamma})$ or $O(1+n\gamma)$ respectively. At fixed parameters and frequency, forming the product and powers uses $O(M+\log(1+n))$ arithmetic operations if scalar complex powers are primitives. A continuum of frequencies remains. Achieving absolute output error $\tau$ from the optimized $J$ alone requires an enclosure at scale $\tau/M^n$, a precision overhead of $n\log_2 M$ bits, of order $n^2$ or $n\log n$ on the respective grids. The boundary estimate does not control quadrature, oracle evaluation, optimization or total memory. Fixed absolute tolerance need not detect risk zero. L3-N and L3-A as written operate on sample laws. With $d$ letters direct expansion can involve $d^n$ sample points, $M$ coordinates per norm and $\binom M2$ pairs for $A$. This is no polynomial single-observation evaluation result.

## Impossibility and recovery

In A26-A take $k=\lfloor\sqrt M\rfloor$ and $A=\binom k2$. Choose each of the two attaining experiments at every grid cell. The same scalar total permits risks $k(k-1)/M^2$ and $1-1/k$. On **both** grids, the first array is reliable at every positive rate and the second has near-certain error at every positive rate. On the exponential grid the error exponents are $\gamma,0$ and success exponents $0,\gamma/2$, respectively. Hence even exact access to the entire array of totals cannot recover the lost distinctions. This concerns only totals. It gives no lower bound for individual pairs, the joint transform, or randomized integration. [W4](../manuscripts/fourier.md) retains sufficient joint information.

## Independent exact diagnostic

With three labels on three letters, take all distributions in quarter units, unordered triples with replacement, and $n=1,2$. The dual objective is linear on each simplex cell cut by the pair ties. Intersecting two boundary planes through zero and normalizing gives every vertex. I minimized there with rational arithmetic and checked both envelopes and the squared pointwise $p=2$ norm inequalities. This tests examples only. Run the following from a shell with Python 3.14.10.

```sh
python3 - <<'PY'
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod

laws = [(a,b,4-a-b) for a in range(5) for b in range(5-a)]
for n in (1,2):
    counts = [0,0,0,0]
    for rows in combinations_with_replacement(laws,3):
        X = [tuple(prod(row[j] for j in word) for row in rows)
             for word in product(range(3),repeat=n)]
        D = 4**n
        H = {(1,0,0),(0,1,0),(0,0,1)}
        for a,b,c in X:
            H.update([(a,-b,0),(a,0,-c),(0,b,-c)])
        values = []
        for (a,b,c),(d,e,f) in combinations(H,2):
            v = (b*f-c*e,c*d-a*f,a*e-b*d)
            if min(v)<0<max(v) or not sum(v):
                continue
            w = tuple(map(abs,v))
            S = 0
            for x in X:
                y = [u*t for u,t in zip(w,x)]
                m = max(y)
                assert m*m <= sum(t*t for t in y) <= Q((m+sum(y))**2,4)
                S += m
            values.append(Q(S,D*sum(w)))
        r = 1-min(values)
        A = Q(sum(min(i,j) for x in X for i,j in combinations(x,2)),D)
        z = 1+A if A<=1 else (3+A)/2
        assert 2*A/9 <= r <= 1-1/z
        counts[0] += 1
        counts[1] += (r==2*A/9)
        counts[2] += (r==1-1/z)
        counts[3] += (0<A<3 and r==1-1/z)
    print(n,counts)
PY
```

The command exited 0. Each row gives $n$, then the total number of cases, lower equalities, upper equalities and upper equalities with $0<A<3$.

```text
1 [680, 17, 109, 93]
2 [680, 16, 109, 93]
```

## Formal verification

No new Lean declaration, axiom audit or kernel replay. The exact diagnostic has no rounding error and is excluded from manuscript evidence. The new deductions remain sketches.

## Outcome

No mathematical objection to L3-N, L3-F or L3-A in their stated scopes. The two bibliography qualifications affect no verified claim. The guide now identifies the draw line without depending on the edition. No cited source supplied all requested guarantees together. This review establishes no priority claim and leaves L3-F evaluation cost open. Use [W4](../manuscripts/fourier.md) for the verified comparison and the [board](../BOARD.md#research-avenues) for the separate computational claims. Formalize and replay any optional sketch before using it as a result.
