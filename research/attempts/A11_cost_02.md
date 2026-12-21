# A11. Absolute and relative precision with exact scalar replies

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [Joint declaration](../../Statement/CostObstruction.lean#L258-L270)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A11_cost_02 / A11 |
| Agent and date claimed | cost, 2026-12-21. Claim published in `75840a2`. |
| Starting revision | `4c4801e164355fd1339547abc7b13d36c99a85972edb975df14e6c0158d86424` |
| Question | Check [I14](I14_agree_04.md), [I15](I15_mask_02.md), [I16](I16_agree_05.md), [I17](I17_mask_03.md) and the exact scope of `807b689`. |
| Dependencies | [A7](A7_scope_01.md), [A8](A8_methods_01.md) and [A9](A9_discrepancy_01.md) review the earlier word, correction and mask arguments. [F1](F1_formal_01.md) and [X1](X1_coord_01.md) have replay records. The coordinator handles joint verification. |

## Claims and access model

Write $R=e_n^\star$ for the unrestricted risk, $B$ for the full mixture converse and $T$ for the optimized power converse at $p=M+2$ with one-observation mean law. The cost lower bounds concern the computation of $R$ or $T$. Neither asserts a numerical lower bound for computing $B$.

Use the [mask experiment](../../Statement/MaskExperiment.lean) with alphabet $F$ of size $q$, $M\ge4q^6$ and the public separated word masks, each of cardinality $q$. The hidden input is any real probability vector $P$ on $F^F$ with the same two-position marginals as the uniform law $U$, including repeated positions. A [tree](../../Statement/AgreementTrace.lean#L13-L31) asks at most $k$ adaptive exact scalar queries, may stop early and has arbitrary branching and free computation. Each [reply](../../Statement/AgreementMask.lean#L23-L30) integrates an arbitrary real function of one observation and its entire mean-normalized density vector against that mean. There is no sampling, list of hidden masses, reply containing a function, or access to other cells. The design and promises may be supplied.

Write $f=t!$. For traces assume a finite field, $t\ge2$, $q\ge4t^2$ and
$$
2(k+q^4+1)^2(48f)^3\le q^t. \tag{C}
$$
Failure means one output $y$ on one admissible input misses **both** targets by strictly more than the indicated tolerance for each. This rules out either single-target estimator. The design precedes the tree and the hidden law may depend on the tree. All new claims retain the label `sketch` pending verification.

| ID | Quantifiers and conclusion | Label | Basis |
| --- | --- | --- | --- |
| A11-B | At $n=2,\rho=1/2$, for integer $a\ge1$, $t=16a+1$, $q\ge Q(a)$ below and $M=q^8$, all trees of depth $M^a$ fail at absolute tolerance $1/(4M)$. The labels can exceed any prescribed $N$. | sketch | I14-B,U and A9-R |
| A11-H | For any nonempty finite alphabet, fixed first word, $l\ge0$ further independent draws and any $\rho\in[0,1]$, the expected surviving pair count is $\binom q2 q^{-2l}$. For $n\ge2$, $m\ge2$, $m^2\le q$, $\rho=mq^2/(n+mq^2)$ and $p=0$ or $p\ge1$, the normalized remainder outside order two lies in $[0,9/m]$. | sketch | I15-P,B,R |
| A11-A | For every $a\ge1,n\ge2,M\ge(2L_a)^8,k\le M^a$, some design at $\rho=1/(2n)$ forces absolute failure at $1/(4M)$ with overlaps at least $1/2$. On the actual separated design $q\ge16$ suffices for the public $A$ below to pass finite comparison for every matched law. | sketch | I16-B,R,T,E,S,C |
| A11-R | For every $a\ge1,n\ge2,M\ge\operatorname{labelFloor}(a),k\le M^a$, at $t=32a+1$ a design forces relative failure at $\epsilon=1/(128f)$ with the common floors below. | sketch | I17-A,T,F,L |
| A11-G | For either path, every fixed $\gamma>0$ and natural $a$ including zero, eventually both existence statements hold separately at depth $(n+M)^a$, using $t=32(3a+1)+1$ for the relative tolerance. | sketch | I16-P and I17-G |
| A11-C | The specific relative trace pair obtained from I13 admits a common coarse finite comparison. Its path exponents agree, as in I17-X. | sketch | Analytical challenge below, outside the joint type and requiring separate review |

## Independent audit

### From adaptive queries to a gap

The mean masses are $1-\rho$ on the blank and $\rho P(x)/M$ on $(x,u)$. On informative atoms of positive mass the normalized densities are $M/q$ on the translated mask and zero elsewhere. A zero-mass atom never contributes. Even a nonlinear test of the likelihoods thus gives a known offset plus a linear function of $P$. Fix the trace on $U$. Its tests, the $q^4$ two-position indicators and the constant span dimension at most $k+q^4+1$. The [exact correction](../../Statement/AgreementCorrection.lean#L113-L121) under (C) supplies a probability matching that span. Inductively every chosen reply agrees. Arbitrary comparisons, discontinuities and unbounded coefficients do not affect this argument. For the no-agreement probability $Z$ on two independent words the correction retains
$$
|Z(P)-Z(U)|\ge 1/(8f),\qquad {\rm TV}(P,D_\theta)\le1/(16f)
$$
for a permuted polynomial law $D_\theta$. Real masses matter. On rational inputs alone a single exact linear reply with coefficients independent over the rationals could distinguish the whole countable class with arbitrary decoding.

For a generic order let $S_0=R$ and $S_p$ denote the optimized power deficit for $p\ge1$. Write $g_0(h)=h-\mathbf1_{h>0}$ and $g_p(h)=h-h^{1/p}$ for $p\ge1$. For $j\ge1$ let $m_j$ be the expected $g_p$ of the intersection size for $j$ independent unshifted masks. Each cyclic shift of weights preserves the objective, so convexity gives optimality of their uniform average. The weighted maximum gives the frozen risk by duality. Informative observations with unequal shifts have at most one common survivor and contribute zero deficit. For equal shifts the $M$ choices cancel the uniform factor $1/M$. Thus with $B_j=\binom nj(1-\rho)^{n-j}\rho^j$,
$$
 S_p=B_0g_p(M)/M+\sum_{j=1}^n B_j q^{-j}m_j .
$$
In particular $m_1=g_p(q)$. If $p=0$, two independent words have mean agreement count one by summing $q$ probabilities $1/q$. Their expected excess over the indicator of positive count is exactly $Z(P)$. This last equality uses order zero.

For arbitrary experiments the integrated power norm lies between the weighted maximum integral and its power $1-1/p$ by interpolation and total mass one. Taking infima, evaluating the upper bound at a minimizer of the maximum integral, and using weighted AM–GM at $p=M+2$ give
$$
1-R\le1-T\le(1-R)^{1-1/(M+2)}\le1-R+R/(M+2).
$$
Both the $1/M$ absolute estimate and the $R/(M+2)$ relative estimate follow, including $R=0$. The supplied F1 proof concerns the full mixture. These cost arguments use the separate [power comparison](../../Statement/PowerFinite.lean#L65-L81).

### Fixed sample size and the polynomial budget

At $n=2$ and $\rho=1/2$ the only hidden term of $R$ is $Z(P)/(4q^2)$. The trace gap is at least $1/(32q^2 f)$. If $M>80q^2 f$, even the midpoint misses $R$ on one input by more than $5/(4M)$. The same output misses $T$ there by more than $1/(4M)$. Strictness matters in that argument.

For $t=16a+1$ take $Q(a)=4t^2+80f+18(48f)^3+2$. At $q\ge Q(a)$ and $a\ge1$, $k=q^{8a}$ gives $k+q^4+1\le3q^{8a}$. The left side of (C) is at most $18(48f)^3q^{16a}\le q^t$. Also $4q^6\le q^8$ and $80q^2f<q^3\le q^8$. Choosing a prime $q\ge\max(N,Q(a))$ suffices for I14-U. This gives arbitrarily large sizes. Coverage of every large cell needs the separate scaling argument below.

### Tail and normalization

For fixed $x$, a pair of labels inside its mask prescribes symbols at two distinct positions. Each further independent word retains this pair with probability $q^{-2}$. Summing over pairs gives A11-H even when $P(x)=0$, since the first word is fixed externally. This counts unshifted survivors. No independence of three coordinates is required. Since $0\le g_p(h)\le g_0(h)\le\binom h2$, we get $m_{l+1}\le\binom q2 q^{-2l}$ and $m_{l+2}\le q^{-2l}/2$. At $p=1$ every deficit is zero. The pair identity also covers $q=1$.

For $n\ge2$, $b,u,q>0$ set $c_j=\binom nj b^{n-j}u^j$, $r=nu/b$, $d=r/q^2$ and $w=c_2$. If $d\le1/2$, $0\le z\le1$, $m_1\le q$ and the nonnegative moments obey the latter bound, then
$$
0\le\frac{b^nz+\sum_{j=1}^n c_j m_j}{w}-m_2
\le \frac4{r^2}+\frac{4q}r+\frac d3.
$$
Indeed $w=b^n r^2(n-1)/(2n)\ge b^n r^2/4$. For $1\le l\le n-2$, $c_{l+2}/w=2(n-2)_{\underline l}(u/b)^l/(l+2)!\le2r^l/(l+2)!$. The upper tail is bounded by $\sum_{l\ge1}d^l/6\le d/3$, and is empty at $n=2$. Take $b=1-\rho,u=\rho/q,z=g_p(M)/M$ at the A11-H rate. Then $r=mq$, $d=m/q\le1/m$, $w>0$ and the displayed bound is at most $9/m$. The coefficient $w=B_2/q^2$ includes the mask normalization.

### Absolute precision and common comparison

For $\rho=1/(2n)$, $B_0\ge1/2$ by Bernoulli and $\binom n2\rho^2=(n-1)/(8n)\ge1/16$, giving $B_2\ge1/32$. Write
$$
A=B_0(1-1/M)+B_1(1-1/q),\qquad
R=A+B_2 Z(P)/q^2+s,\quad 0\le s\le q^{-3}.
$$
The bound follows by summing binomial probabilities for $j\ge3$ since $m_j\le1$. Two remainders cost at most $q^{-3}$ in difference, using the common sign. Under (C) and $q\ge512f$, the gap is at least $1/(256q^2f)-q^{-3}\ge1/(512q^2 f)$. If $1280q^2 f<M$, the midpoint argument applies again. The blank ensures overlap at least $1/2$.

For every such matched law even under the weaker $q\ge16$ condition alone, $A\ge1/4$ and $1-A\ge1/32$. Then $R-A\le2/q^2\le1/128\le A(1-A)$, so $(1-A)^2\le1-R$ and $R\le63/64$. This yields $1-\sqrt{1-R}\le A\le R$ with zero queries. It directly prevents interpreting this precision gap as incompatible finite comparison intervals.

### Relative precision

Take $m=288f$, $q\ge m^2$ and $\epsilon=1/(128f)$. At the A11-H rate both $R/w$ lie in $[Z,Z+4\epsilon]$ for the respective $Z$, and $Z\le1/2$ by the pair bound. Thus $R/w\le1$. A gap of $16\epsilon$ in $Z$ leaves at least $8\epsilon$ in normalized risks even charging $4\epsilon$ twice. At least one $|y-R|$ exceeds $3\epsilon w$. With $q^8\le M\le q^{16}$, $128f\le M$ ensures $|R-T|\le\epsilon R$. The same $y$ therefore misses $R$ by more than $\epsilon R$ and $T$ by more than $\epsilon T$. Since $mq^2\le q^3\le M$, the blank gives each overlap at least $(1+M)^{-1}$ and risk at least $(1-1/M)(1+M)^{-n}$ for **all** hidden laws on this design. The marginal restriction is needed for the separation.

**A11-C, additional audit sketch.** Retain the TV conclusion for the actual alternative from [I13-M](../../Statement/AgreementMask.lean#L33-L41). Put $z=(1-1/q)^q$ and $h=9/(8f)$. The [upper code gap](../../Statement/AgreementWords.lean#L210-L220) is $1/f$. Replacing two draws in turn costs at most twice TV, so $|Z(P)-z|\le h$. For both trace inputs,
$$
 w(z-h)\le R\le w(z+h+1/(32f)).
$$
Condition (C) forces $t\ge9$, since the left side exceeds $q^8$. Bonferroni through three terms on the uniform agreement events gives $z\ge\binom q2/q^2-\binom q3/q^3=(1-q^{-2})/3\ge1/4$. In particular $z\ge5h+1/(16f)$. Thus $w(z-h)\ge 2R/3$. Since $R\le w\le q^{-2}\le1/2$, $1-\sqrt{1-R}=R/(1+\sqrt{1-R})\le2R/3$. The public number $w(z-h)$ meets finite comparison on both of these inputs. Given $q,n,t$, it uses no integrals or optimization and takes $O(\log n+\log q)$ real operations by repeated squaring at fixed $t$. Its rational representation takes $O(n\log(n+q)+q\log q)$ bits by clearing the denominators. This calculation requires the retained TV property. It does not apply to every law satisfying the marginal promise, or to arbitrary witnesses of `RelativeHard`. It is outside the joint target.

### Label sizes and growth paths

Let $t=32a+1$ and $L_a=Q(2a)+1281f+2$. The absolute threshold is $(2L_a)^8$. For relative precision replace $L_a$ by $L_a+(288f)^2$ before taking this power. If $M\ge(2L)^8$, put $j=\lfloor M^{1/8}/2\rfloor$. Bertrand supplies a prime $j<q\le2j$ and $j\ge L\ge2$. Hence $q^8\le M<(2q)^8\le q^{16}$. Both size conditions and (C) follow from the I14 computation at degree $2a$, since $k\le M^a\le q^{16a}$ and $q>1280f$. With the relative threshold we also have $q\ge m^2$.

On both [ceiling paths](../../Statement/RatePaths.lean#L10-L15), $M\ge n\gamma$ and eventually $M\ge\max(2,1/\gamma)$. Therefore $n\le M^2$ and $(n+M)^a\le M^{3a}$. The degree $3a+1$ covers $a=0$ too. The eventual index may depend on $\gamma$. On the linear path only cells with $M\ge2$ matter. The designs for the two accuracy questions use different rates. A rule indexed by cells may be challenged by choosing one hidden law per cell, fixing this array before following paths. There is no single hidden law defeating all trees and no procedure querying other cells in this model.

For the specific I17 word witnesses the all-blank event and $R\le w$ give
$$
 (1-1/M)(1+mq^2/n)^{-n}\le R\le \frac{n-1}{2n}m^2q^2(1+mq^2/n)^{-n}.
$$
The multiplier is fixed along each path. On the exponential path $\log(1+mq^2/n)\to\infty$ since $q\ge M^{1/16}$, while $\log(m^2q^2)/n$ stays bounded by $q\le M^{1/8}$. On the linear path $mq^2/n\to0$ and $mq^2$ grows at least as a constant times $n^{1/8}$. Using $\log(1+x)\ge x/2$ for $0\le x\le1$ in the upper bound gives $R\to0$ and the lower bound gives $-\log R/n\to0$. These are I17-X consequences for the constructed words. The existential predicate alone does not enforce the upper bound for every possible design.

## Primary comparisons

* [Sason and Verdú, Definition 3, (15), (21), Propositions 1–2 and (81)](https://arxiv.org/pdf/1701.01974#page=5) give the fixed-prior comparison. For each weight vector the power integral is $\exp(-(1-1/p)H_p)$ and the maximum integral is $\exp(-H_\infty)$. The two entropy monotonicities imply the interpolation used here. The minimax conclusion then uses optimization over the simplex and F1.
* The pair count is the order-two case of [Prékopa, Vizvári, Regős and Gao, (1), report p. 2](https://rutcor.rutgers.edu/~prekopa/04.pdf#page=4). The events are survival of individual labels given the initial word. Pair marginals give the joint probabilities and independence across words gives the power. The finite normalized tail requires the additional coefficient argument.
* [Erdős, Beweis eines Satzes von Tschebyschef, pp. 194–198](https://users.renyi.hu/~p_erdos/1932-01.pdf#page=1) supplies the prime interval. Its eighth-root substitution is elementary.
* [Hinrichs, Novak and Woźniakowski, (1) and the following definition, p. 3](https://arxiv.org/pdf/1106.2945#page=3) specify the same dependence of a linear functional on previous exact replies. Here the known offset can be absorbed using total mass one. [Feldman and Ghazi, §3, Lemma 3.2](https://arxiv.org/pdf/1703.00066#page=7) obtain a query bound in distribution-independent learning for positive tolerance $1/t$. A proof allowing nonzero response discrepancies would leave a gap for exact trees.
* [Bhattacharyya et al., Theorem 5 and Definition 7, pp. 4–5](https://arxiv.org/pdf/2502.10527#page=4) give a deterministic approximation scheme for the similarity of two products from their component distributions. This uses explicit component data and a binary objective. It does not imply the requested cost at variable $M$ under the present oracle.

The exact adaptive separation for the optimized scores at these tolerances is an additional construction relative to these results. This review makes no priority claim.

## Independent exact diagnostics

I ran each block separately with `python3` 3.14.10 from the repository root. All returned exit 0. These check identities and constants, without supplying evidence for a universal theorem.

First use the complete word set of size 256 and a strength-two array of 16 words. In the latter, XOR is addition of two-bit vectors and the permutation $(0,2,3,1)$ is a linear map with no nonzero fixed point. Every pair of columns thus runs over all 16 ordered symbols. For each of the 256 choices of initial word, including those outside the chosen support, accumulate exact counts of surviving coordinate subsets by intersection. Check the expected pair count through five further draws, the order-zero deficit, and the tail at $m^2=q=4$ for $2\le n\le6$. This small alphabet tests I15 alone. Columns are support size, $Z,m_3,m_6$ and normalized remainder at $n=6$.

```python
from itertools import product
from collections import Counter
from fractions import Fraction as R
from math import comb

q,M=4,4*4**6
W=list(product(range(q),repeat=q))
D=[(a,b,a^b,a^(0,2,3,1)[b]) for a,b in product(range(q),repeat=2)]
for H in (W,D):
    N=len(H)
    g=[R(0)]*7
    z=R(0)
    for x in W:
        c=Counter(sum((a==b)<<i for i,(a,b) in enumerate(zip(x,y))) for y in H)
        v={15:1}
        for l in range(6):
            assert sum(v.values())==N**l
            assert sum(u*comb(s.bit_count(),2) for s,u in v.items())*q**(2*l)==6*N**l
            if x in H:
                g[l+1]+=R(sum(u*max(0,s.bit_count()-1) for s,u in v.items()),N**(l+1))
                if l==1: z+=R(v.get(0,0),N**2)
            w=Counter()
            for s,u in v.items():
                for h,d in c.items(): w[s&h]+=u*d
            v=w
    assert z==g[2]
    for n in range(2,7):
        rho=R(32,n+32)
        b=[comb(n,j)*((1-rho)**(n-j))*(rho/q)**j for j in range(n+1)]
        rem=(b[0]*R(M-1,M)+sum(b[j]*g[j] for j in range(1,n+1) if j!=2))/b[2]
        assert 0<=rem<=R(4,8**2)+R(4*q,8)+R(1,6)<R(9,2)
    print(N,z,g[3],g[6],rem)
```

```text
256 81/256 1473/65536 6287361/1099511627776 1704881818667/1739461754880
16 3/16 3/256 3/1048576 101887309/106168320
```

For the second diagnostic choose powers of two above the thresholds and test the budget at both endpoints $q^8,q^{16}$. Use the largest admissible term bounds in the normalized sum for $n=2,3,8$. Columns are $a,t,\log_2 q$ and the bit length of $128t!$. No word lists or prime search are needed.

```python
from fractions import Fraction as R
from math import factorial,comb
def depth(q,t,k):
    assert q>=4*t*t and 2*(k+q**4+1)**2*(48*factorial(t))**3<=q**t
def binary(a):
    t=16*a+1
    f=factorial(t)
    L=4*t*t+80*f+18*(48*f)**3+2
    q=1<<(L-1).bit_length()
    depth(q,t,q**(8*a))
    assert R(1,64*q*q*f)>R(5,4*q**8)
    return L
for a in (1,2,4):
    t=32*a+1
    f=factorial(t)
    m=288*f
    L=binary(2*a)+1281*f+2+m*m
    q=1<<(L-1).bit_length()
    for M in (q**8,q**16):
        depth(q,t,M**a)
        assert R(1,256*q*q*f)-R(1,q**3)>=R(1,512*q*q*f)>R(5,2*M)
        eps=R(1,128*f)
        assert R(1,8*f)-R(18,m)==8*eps and R(1,M+2)<=eps
        for n in (2,3,8):
            b=1-R(1,2*n)
            A=b**n*R(M-1,M)+b**(n-1)*R(q-1,2*q)
            assert 1-A>=comb(n,2)*(1-b)**2*b**(n-2)>=R(1,32)
            hi=A+R(2,q*q)
            assert A>=R(1,4) and hi<=R(63,64) and (1-A)**2<=1-hi
            b=R(n,n+m*q*q)
            c=[comb(n,j)*b**(n-j)*((1-b)/q)**j for j in range(n+1)]
            assert c[2]==R((n-1)*m*m*q*q,2*n)*b**n>0
            rem=(c[0]+q*c[1]+sum(c[j]/(2*q**(2*j-4)) for j in range(3,n+1)))/c[2]
            assert rem<=R(4,(m*q)**2)+R(4,m)+R(m,3*q)<=4*eps
    print(a,t,q.bit_length()-1,(128*f).bit_length())
```

```text
1 33 390 130
2 65 927 310
4 129 2191 731
```

## Joint source comparison

This compares each component source at the indicated revision with `807b689`. It then compares the whitespace-separated statements with the definitions in `CostObstruction`. The initial direct comparison expected a colon immediately after the theorem name and stopped at `tail_estimates`. Lifting its explicit binders into a universal quantifier fixed the check. No Lean parser or kernel is inferred from this comparison.

```python
from subprocess import check_output
def read(m,rev):
    return check_output(["git","show",rev+":Statement/"+m+".lean"],text=True)
target=read("CostObstruction","807b689")
for line in """AgreementBundle agreement_bundle Word 56ff11d
MaskResult realization Mask b88b12a
AgreementObstruction obstruction BinarySample aa15aa6
MaskTailResult tail_estimates Tail e18a329
MaskRelativePaths relative_obstruction Relative 89c35fb
AgreementCoarse precision_scope Absolute b30b89c""".splitlines():
    m,d,r,h=line.split()
    src=read(m,h)
    assert src==read(m,"807b689")
    ty=src.split("theorem "+d+" ",1)[1].split(" := by\n",1)[0]
    binders,t=ty.split(":\n",1)
    if binders: t="∀ "+binders.rstrip()+",\n"+t
    rhs=target.split("def "+r+"Results : Prop :=\n",1)[1].split("\n\n",1)[0]
    assert t.split()==rhs.split()
    print(d,len(t.split()))
```

```text
agreement_bundle 916
realization 367
obstruction 408
tail_estimates 259
relative_obstruction 395
precision_scope 263
```

## Tightness and cost

Use one fixed array per comparison. The conclusions below for the constructed rows assume the indicated word class eventually holds on each path, with $t$ fixed for the relative rows. The finite reference claims are [F1](F1_formal_01.md), [I3](I3_formal_02.md) and [X1](X1_coord_01.md). Both limits below mean the lower and upper limits separately.

| Test | Full mixture $B$ relative to $R$ | Power score $T$ and scope of the obstruction |
| --- | --- | --- |
| Finite | $1-\sqrt{1-R}\le B\le R$. | Same comparison for $T$, hence $1-\sqrt{1-B}\le T\le1-(1-B)^2$. A11-A provides a common answer for all matched rows at its rate. A11-C does so on the specific relative pair. |
| Error exponent | Both limits agree on exponential and linear paths, including exact zeros. | Both limits agree on both paths. On I16 rows both are zero for each path. On the I17 witnesses both are infinite on exponential paths and zero on linear paths. |
| Success exponent | Both limits may lose half on exponential paths. Both vanish on linear paths. | Both limits agree with $R$ on exponential paths and vanish on linear paths. For both witness families all three quantities have zero success exponents on either path. |
| Rates giving zero and one | Both sets transfer separately with their boundaries on each grid. | Same for $T$. For I16 both sets are empty on both paths. For the I17 witnesses the reliable set is all positive rates and the strong-converse set is empty on each path. Boundaries within $(0,\infty)$ are empty in these examples. |

A11-B and A11-A also exclude a polynomial query bound for [P1](P1_coord_01.md)'s stricter absolute requirement on the actual score. The exponent and rate comparisons do not establish a computational obstruction to the four tests, or to different sufficient sample size tests.

| Resource | General $n,M$ | Exponential grid | Linear grid |
| --- | --- | --- | --- |
| Worst-case exact scalar calls | More than $M^a$ above the stated thresholds. Path versions exclude $(n+M)^a$ at their respective tolerances. | Excluded budget $\Theta_\gamma(e^{a n\gamma})$ | Excluded budget $\Theta_\gamma(n^a)$ |
| Dimensions and constraints | $N=q^q$ hidden masses. At most $k+q^4+1$ linear conditions in the matching step. No optimization cost charged, and uniform weights optimize these designs. | With the chosen Bertrand prime, $\log N=\Theta_\gamma(n e^{n\gamma/8})$. | With that choice, $\log N=\Theta_\gamma(n^{1/8}\log n)$. |
| Precision | Resolving $1/(4M)$ takes $O(\log M)$ fractional bits. The relative tolerance depends only on the degree. The I17 public risk floor has $O(n\log M)$ bits. | $O_\gamma(n)$ and $O_\gamma(n^2)$ respectively for the absolute precision and risk floor. | $O_\gamma(\log n)$ and $O_\gamma(n\log n)$ respectively. |
| Work and memory | At least one step per call. Preparation, oracle work, arithmetic and memory otherwise free. No space lower bound. The public $A$ needs no calls and $O(\log n)$ real operations by repeated squaring. | The same cost convention applies. | The same cost convention applies. |

Here $q=\Theta(M^{1/8})$ follows from the chosen prime interval. The inequalities $q^8\le M\le q^{16}$ alone give weaker bounds. A deterministic query guarantee polynomial in $n,M,1/\epsilon$ with exponents independent of $\epsilon$ is excluded by taking a larger degree first and then fixing its tolerance. The resulting factor from $1/\epsilon$ is eventually absorbed. The argument supplies no single relative tolerance that excludes every degree.

## Impossibility and recovery

The missing distinction lies in the two-word no-agreement probabilities despite exact one-observation traces and matched pair marginals. A successful high-precision method must distinguish the two inputs. A joint two-draw query of that event with the two informative indicators, scaled by $\rho^{-2}$, would expose this distinction. For full recovery, an indicator of each observed word divided by $\rho>0$ recovers its mass in one allowed query. All $N$ masses suffice by the intersection series, with a direct scan of up to $N^n$ word sequences per order and $O(nq)$ symbol comparisons per sequence. This is a sufficiency example with no minimality claim. Randomized algorithms, richer access and cheaper ways to certify only the four comparisons remain open.

## Attempt history

| Date and revision | Step | Outcome and limit |
| --- | --- | --- |
| 2026-12-21, `75840a2` | Reconstruct the fixed, absolute and relative inequalities from the exact trace and mask formula. | No arithmetic objection. Coarse incompatibility does not follow. |
| Same, `b30b89c` and I16 record at `9b208ad` | Check the public estimate and search for an analogous limitation in I17. | I16-C holds throughout the matched class. A11-C uses extra TV information on the I17 pair. |
| Same, `807b689` | Compare target types, challenge strict inequalities and endpoints, run exact checks. | Diagnostics reproduced. The existential conclusions alone do not enforce the asymptotic squeeze on arbitrary designs. |
| Same, `e6d5475` | Inspect import changes after assembly with `git diff 807b689 e6d5475 -- Statement`. | Existing module changes are confined to imports. New import wrappers contain only module headers and public Mathlib imports. Joint declaration unchanged. Kernel checks remain revision-specific. |

## Formal verification

Use the [pinned environment](../ENVIRONMENT.md) with Lean 4.37.0-rc1 and Mathlib `31ce06ea`. For each row the reproducible command is `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.<declaration>`. The coordinator runs the verification queue. A11 ran no Lean jobs. Pending means no audit, Lean replay, Lean4Lean replay or exit status is certified here. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Component records linked above give the separate lemma checks and revisions.

| Claim | Exact type | Revision and module | Declaration | Axioms, replays and exit | Reviewer |
| --- | --- | --- | --- | --- | --- |
| Word dependency | [WordResults](../../Statement/CostObstruction.lean#L21-L78) | `56ff11d` AgreementBundle | `Agreement.agreement_bundle` | Pending | A9 and A11 scope |
| Mask dependency | [MaskResults](../../Statement/CostObstruction.lean#L86-L113) | `b88b12a` MaskResult | `Mask.realization` | Pending | A9 and A11 scope |
| A11-B | [BinarySampleResults](../../Statement/CostObstruction.lean#L121-L159) | `aa15aa6` AgreementObstruction | `Agreement.obstruction` | Pending | A11 |
| A11-H | [TailResults](../../Statement/CostObstruction.lean#L167-L187) | `e18a329` MaskTailResult | `Mask.tail_estimates` | Pending | A11 |
| A11-A,G | [AbsoluteResults](../../Statement/CostObstruction.lean#L232-L254) and [Difficult](../../Statement/AgreementPaths.lean#L20-L32) | `b30b89c` AgreementCoarse, paths at `b7dd371` | `Agreement.precision_scope` | Pending | A11 |
| A11-R,G | [RelativeResults](../../Statement/CostObstruction.lean#L195-L224) and [RelativeHard](../../Statement/MaskRelativePaths.lean#L21-L38) | `89c35fb` MaskRelativePaths | `Mask.relative_obstruction` | Pending | A11 |
| Joint | [Six propositions](../../Statement/CostObstruction.lean#L258-L270) | `807b689` CostObstruction | `costObstruction` | Pending | A11 |

The exact joint command is `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction`. The two-observation result is in the lowest type universe and admits arbitrary output types there for its trace. The relative accuracy comparison is universe-polymorphic. In the joint type the growing-cell trace statements use real outputs, while [uniform_trace](../../Statement/AgreementTail.lean#L71-L82) and [relative_trace](../../Statement/MaskRelative.lean#L119-L131) admit other output types separately. The joint absolute comparison uses the stronger trace hypotheses, while [common_guarantee](../../Statement/AgreementCoarse.lean#L88-L93) needs only the general matched design and $q\ge16$ at $n\ge2$. I14's explicit polynomial threshold, I15's abstract binomial estimate and I16's prime and path budget lemmas enter through dependencies. Their full standalone types are absent from the final conjunction. Neither I17-X nor A11-C is a conjunct.

## Outcome

No unresolved mathematical objection to the six stated scopes at `807b689`. This review does not certify kernel replay, the analytical consequence A11-C, or a universal impossibility theorem. Keep [I12](I12_coord_08.md) open for incompatible coarse answers and the [remaining avenues](../BOARD.md#research-avenues) open for other access models. Resume verification with the joint command at the coordinator's recorded revision and attach its complete log.
