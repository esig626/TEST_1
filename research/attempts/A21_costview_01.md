# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A21_costview_01 / A21 |
| Agent and date claimed | costview, 2026-12-21 |
| Starting revision | 0420859ab9199a1727c9512a9b6260439b2719c2d5852614bb98ca066827d788 |
| Exact question and method | Challenge the radix schedule and polynomial claims of T35–36 including the distinction between modeled counters, external oracle costs and actual execution. |
| Dependencies and their verification status | T35 and T36 in progress, T33 compiled and audited. |

## Scope and claims

This independent review covers [T35](T35_radix_01.md), [T36](T36_coord_21.md) and the short-row extension [T37](T37_scans_01.md) requested by the coordinator. I read the frozen [risk and mixture](../../Statement.lean), [brief](../BRIEF.md), [board](../BOARD.md), [T34](T34_register_01.md) and sources. I use [A19](A19_runtime_01.md) and [A20](A20_runtime_02.md) to identify the adjacent obligations.

Fix one family of experiments for all admissible integer cells $(n,M)$. Changing $\gamma>0$ selects a different path through this same array. Use $n\ge1$, $M\ge2$, the uniform mean law and the pair-specific radix order below. The positive branch takes $K>0$, $Q\ge440M^3$ and one distinct pair with individual overlap at least $2^{-b}$. Assume a fixed one-observation oracle independent of the tape. Each prefix answer is a dyadic numerator in $[0,2^s]$ at denominator $2^s$, with absolute probability error at most $2^{-s}$ and exact endpoints. The model allows lookup by pair and index. It assumes no enumeration of the entire answer table. For the pilot I assume the analogous dyadic interface for overlap probabilities. Work on integers uses indexed arrays and binary schoolbook arithmetic. Oracle computation and storage are external.

| Claim | Statement and scope | Label |
| --- | --- | --- |
| A21-D | For all $M\ge2$, $d,n,J\ge0$, pairs and legal words, the specified radix evaluation produces the required vector with the stated partial-product bounds. The eager charge is exactly $n[M(d+21)+M(M-1)/2]$. | sketch |
| A21-M | The T36 numerical polynomial, preparation and limit inequalities hold for all five natural parameters, including zero. Preparation counts are independent of the reply values. | sketch |
| A21-P | For positive $M,n,Q,N$, successful program execution and input pool mass at most $2^B$, the payout denominator is positive and the displayed integers fit `operandBits`. | sketch |
| A21-S | On every tape with the given lengths, short-row and letter charges including failed prefixes fit the draw and iteration schedule. No valid-oracle premise is required for these counters. | sketch |
| A21-B | Under the preceding positive-branch and implementation hypotheses the displayed work and storage functions give asymptotic upper bounds outside the oracle. The two path substitutions below concern the functions themselves. | sketch |
| A21-G | The resource substitutions preserve the conditional statistical comparisons, including the distinction between a finite estimate and a screened asymptotic estimate. | sketch |

## Attempt history

| Date and source | Challenge | Outcome and surviving scope |
| --- | --- | --- |
| 2026-12-21, `bf2d1d0` | Reverse the pair, collapse to two labels, insert late zeros and test $J=d=0$. | The deletion formula agrees with packing in both orders. The eager cost includes the discarded branch. |
| 2026-12-21, `764983a` | Look for uncharged preprocessing, repeated prefix sums, hidden precision and adaptive replies. | The two scans of the total matter. Alphabet-wide tables, oracle evaluation and storing all intermediate traces would require separate budgets. |
| 2026-12-21, draft then `d6675dd` | Challenge additive accounting for the pilot count and response length. | The published `allBudgets` uses $M^2(\operatorname{Pilot.bits}+2)$, accounting for a scan of fixed dyadic overlap replies. |
| 2026-12-21, `d6675dd` | Attempt to order all three schedules by size on every input. | At $(n,M,b,K,Q)=(0,0,0,1,1)$ the iteration budget drops from 2 to 0. When $nM=0$, simultaneous confidence can set a positive $K$ to zero. Apply this monotonicity argument only at $n,M>0$. The polynomial proof uses composition independently for each tuple. |
| 2026-12-21, `41e65db` | Challenge the payout at the safety bounds, including $T_0=0$ and truncation. | The mass, score and denominator bounds suffice for completed runs. The first joint declaration separates conditional per-cell execution from eventual screening. |
| 2026-12-21, `3830617` and `33ce96d` | Check failed rows, repeated totals, arbitrary tape widths and composition of the resource conjuncts. | The counter covers visited rows. Use the prescribed tape width for the bit estimate. The extension includes the short-row and joint pilot results. |

## Independent derivation and challenges

### A21-D. Radix order and arithmetic

Put $D_0=d+2$. List coordinates from least to most significant. On the diagonal list $0,\ldots,M-1$. Off diagonal, list the ascending coordinates other than $i,j$, then $j,i$. For $k$ outside the selected pair its rank is

$$k-\mathbf1_{i<k}-\mathbf1_{j<k}.$$

Deleting $i$ preserves the order of the survivors. This proves equivalence to the two deletions in [position](../../Statement/Radix.lean#L18), including $j<i$. Each list permutes all positions $0,\ldots,M-1$. Packing digits $t_k$ by $x=\sum_k t_kD_0^{r_k}$ therefore gives a bijection with $0\le x<D_0^M$. The inverse uses $\lfloor x/D_0^{r_k}\rfloor\bmod D_0$. On a distinct pair the high quotient is $D_0 t_i+t_j$, leaving all lower digits free. A retained bin $(u,v)$ fixes $t_i=u+1$ and $t_j=v+1$. Its block has length $D_0^{M-2}$ and left endpoint that length times $D_0(u+1)+v+1$, exactly [Ordered](../../Statement/ConvolutionPair.lean#L47). At $M=2$ the remaining tuple is empty and the block is a singleton. Arbitrary permutations within a block also satisfy Ordered. Only the specific family here earns this decoder budget.

The [eager evaluator](../../Statement/RadixCost.lean#L18) does three deletions with a subtraction and comparison each, two high-position subtractions and three equality tests. The base addition, quotient and remainder add three operations. A left-to-right product from one takes $r_k$ multiplications for the power. For $t=t_k$ put $a=\max(0,t-1)$. The second stage uses two subtractions, one addition, $d$ power multiplications, two more multiplications and one zero test. It computes $MJ^a(J+1)^{d-a}$ even when $t=0$ and then selects zero there. Multiplying by the running product adds one. Summing $r_k+d+21$ gives A21-D. The Lean statement uses the upper bound $Mn(d+M+20)$. Branch routing, indexing, read/write traffic and maintaining the instrumentation have no charge in this arithmetic model.

The quotient is at most $x$ and each decoding power is at most $D_0^M$. Since $0\le a\le d$, the individual powers, their prefixes and their product are at most $(J+1)^d$. This uses $0^0=1$ even at $J=0$. With $C=M(J+1)^d\ge1$, any subset of the $n$ factors has product at most $C^n$. For $n=0$ the products are one and the arithmetic charge is zero. The real-level interpretation [component_eq](../../Statement/WorkData.lean#L21) separately needs positive $J$. A final product of zero alone would give no information about earlier temporaries.

### A21-M. Polynomial closure and schedule

Write $\ell(t)$ for binary length with $\ell(0)=1$. On the current input let

$$
\begin{aligned}
J&=nQ,& a&=\ell(Q)+(n+2)\ell(M)+bn,& d&=Ja,\\
h&=M\ell(d+2),& s&=\ell(6n)+h+a,& U&=(d+1)^2,\\
N&=Q^2(M^2Q+2K),& H&=N(2n+2),& V&=(nd+1)^2,\\
R&=\ell(KH),& L&=\ell(2M^2Q^4),&
B&=1+n(s+2+h+d\ell(J+1))+(n+2)\ell(M).
\end{aligned}
$$

The inputs to [Poly](../../Statement/ResourcePoly.lean) are numerical. For $z=n+M+b+K+Q+2\ge2$, a sum of two bounded functions with powers $i,j$ fits $z^{1+\max(i,j)}$, products add exponents, and fixed powers multiply them. Constants and $\ell(t)\le t+1$ require no new operation. If the substituted size is polynomial, so is that size plus two raised to a fixed exponent. This proves closure under both [transformations](../../Statement/ResourceShape.lean#L64). The confidence parameter becomes $2K n(n+1)M(M+1)$, the new precision parameter is $440M^3+Q$, and the pilot additionally replaces $b$ by $\ell(4M)+n^2+b$. Neither the value $2^B$ nor the cardinality $2^{HBR}$ occurs as a resource count. The polynomial quantifier precedes the choices of $\gamma$ and grid. [growth](../../Statement/ResourceBounds.lean#L30) follows by substitution alone.

For $q=M(M-1)$ with natural subtraction, the two endpoint fetches, three bin arrays and padded rows give $(c,w,v)=(2qU,q[3U+(n+1)V],qnVU)$ for calls, writes and multiply-adds. The shared terminal powers and scales, terminal arrays, scans and final pool add $4nd+n+2+2qV+M^2$ integer multiplications and additions. Substituting $q\le M^2$ bounds $w+M^2(V+1)$ by `slots` and $2v$ plus those extra operations by `setup`. In detail `slots` funds the $2qV+M^2$ term since $n+2\ge2$, and `setup` contains the leading $2M^2 nVU$ separately. This checks the two inequalities individually. They do not give a single exact tally of all writes and arithmetic. The count

$$\mathrm{calls}=2qU+Nn\ell(d+2)(M-2)$$

is a worst-case budget for all preparation and interior CDF requests, including repeated endpoints. Earlier rejection can reduce the second term. The full fair tape contains $HBR$ bits including unused padding.

Put $Z=\max\{LN,\ell(J+1)nd+\ell(M)n\}$. By the displayed $B$, $Z\le L(N+1)+B$, hence $4(M+2)^2 Z$ is strictly less than `trialBits`. The extra one bit matters for an inclusive power of two. Replacing the register exponent $N(N+1)/2$ by $N(N+1)$ in [width](../../Statement/RegisterSpace.lean#L12) gives `accumulatorBits`. The [step count](../../Statement/RegisterCost.lean#L157) uses $\ell(MQ^2)$, which agrees with `gain`. The arbitrary functions allowed in [preparation](../../Statement/ResourceBounds.lean#L76) could return integers of any length. Width claims for table entries require the bounded valid replies from [Table.Assembly](../../Statement/TableAssembly.lean).

### A21-P. Final arithmetic

For successful execution write $T_0$ for the integer pool mass and $(u,v)$ for the final score registers. The [payment](../../Statement/ResourcePay.lean#L53) is

$\frac{T_0\max(0,Qu-44Nv)}{2WNQv}.$

A successful tape with $M,n,Q,N>0$ has $v>0$ by [loop_positive](../../Statement/RegisterLoop.lean#L84). Write $A=$ `accumulatorBits`. The stored register bounds give $u,Nv\le2^A$. Since $Q\le2^L$, $2W\le2^B$ and $T_0\le2^B$, the two subtraction inputs are at most $2^{A+L}$ and $2^{A+6}$. The output integers are at most $2^{B+A+L}$. All bounds are strictly below $2^P$ and include unreduced fractions. Before the subtraction, intermediate factors of positive products are bounded by their products. Vanishing factors are covered separately by the register, mass and parameter bounds. The constant number of final operations fits the work order. Payment permits arbitrary reply functions, decoders and pools satisfying its mass bound. Accuracy still requires valid input.

### A21-S. Short rows

For a row of length $c$ let $T_0$ here denote its total, and put $\sigma(c)=c(2+\ell(c))$. A direct prefix of length $j\le c$ reads $j$ summands. For intermediate length $k\le j$, summing the pairs $(w_i,1)$ gives the prefix at $k$ and the counter $k$. Nonnegativity bounds the prefix by the total. The width test reads the total once. If $\lceil\log_2 T_0\rceil>B$ the row rejects before sampling, with the convention of zero width at total zero. Otherwise charge a second read for [sample](../../Statement/RandomSampler.lean#L19). Read up to $R$ blocks and reject if none succeeds. A valid threshold $t<T_0$ leads to bisection, with at most $\lceil\log_2 c\rceil$ probes, each strictly interior. Equality goes right, skipping zero increments. Thus each row costs at most $\sigma(c)$ summands plus $R+1$ units for attempts and the width test. At $R=0$ the second total can still be charged eagerly. A zero total rejects even if the retained block width is zero. Width overflow, zero-length rows and rejection need no positivity premise for the cost.

Use this rule on lengths $M^2,V$ and at most $n$ further rows of length $U$. Each completed increment also tries a cached letter row with at most $R+1$ trial and width units and $\lceil\log_2((d+2)^{M-2})\rceil\le h$ interior requests. This last count follows from the search fuel even for a malformed reply. Each rejection preserves all charges so far, including those of the rejecting row. The total per draw is bounded by

$\sigma(M^2)+\sigma(V)+n\sigma(U)+nh+(2n+2)(R+1).$

The recursive branches return the same option and query count as [raw](../../Statement/WorkPool.lean#L17). Induction on the remaining iterations gives at most $N$ times this budget for [program](../../Statement/WorkProgram.lean#L16). Equality of results includes failures. A missing selected pair entry also terminates without child charges. Arbitrary input tables permit no corresponding bound on the bit length of their weights. This scan counter includes each interior request once. The separate `calls` term in `units` budgets access to the reply. Combining the terms conservatively is valid. Random-bit ingestion, preparation, decoding and updates remain separate contributions.

### A21-B. Bit model and growth

Take $P=$ `operandBits`, $D=2^s+2(d+2)^M$ and $W=D^n(J+1)^{nd}$. Corrected endpoints are $A_j+2j\le D$. A difference of adjacent replies can be $-2$ in numerator units, so omitting $2j$ can create a negative mass. The corrected prefixes are nondecreasing, with total $D$. Index arithmetic including midpoint sums fits $h+O(1)$ bits. [Counts.bits](../../Statement/CountsBits.lean) gives $2WM^{n+2}\le2^B$ for valid $M,n$. This covers each forward subtotal and each pooled integer. Use $B+1$ bits for an inclusive bound. Compute the fixed powers and denominators once, including $D^n$ and the radix block length. Repeated multiplication needs $O(s+M+n+nd+1)$ elementary steps within the setup order.

Use preallocated arrays, shared table entries, iterative traversal, a cursor into the tape, one materialized word and optimizer register, and discard per-word query logs after counting them. Each local summand reads a constant number of entries, checks a guard if necessary and performs bounded arithmetic. A prefix request carries a pair and threshold once the common radix parameters are set. The oracle supplies the integer numerator. Converting an arbitrary real to such an integer has no uniform cost here. Overlap, density access, threshold decisions inside the integrand and evaluating the integral remain external. The mathematical mean over all tapes, the set of good tapes and the dense alphabet law are proof objects. Computing any of them by enumeration would lose the displayed guarantee.

Elementary operations on $O(P)$ bits take $O(P^2)$ bit work with linear scratch space. Index and loop counters fit $O(P)$ bits because every range is a fixed polynomial in the displayed small bounds and $\ell(J)$, $\ell(N)$, $\ell(R)$ and $\ell(\mathrm{slots})$ are included. The word and its active trace take $O(n(h+2)P)$ bits, short rows can be scanned with $O((U+V+M^2)P)$ bits, and successive weight arrays take $O(MP)$ bits. The schedule also allows $O(NP)$ bookkeeping and a full tape. The resulting estimates are $O(\mathrm{units}\,P^2)$ work and $O(\mathrm{store})$ bits of memory. This is an indexed implementation argument. It gives no bound on stack usage, closure allocation or evaluation order of compiled Lean.

For all three schedules the transformed $b,K,Q$ are respectively $O(z^2),O(z^5),O(z^3)$. Consequently $J=O(z^4)$, $a=O(z^3)$, $d=O(z^7)$, $N=O(z^{11})$, $h=O(z\log z)$, $U=O(z^{14})$ and $V=O(z^{16})$. The setup term is $O(z^{33})$. The draw, decode and gain terms per stage are respectively $O(z^{16}\log z)$, $O(z^9)$ and $O(z^4\log z)$. The accumulator gives $P=O(z^{22}\log z)$. This yields an explicit refinement of the existential polynomial for the schedules. Only their projected orders are claimed.

For the last two columns hold the initial $b,K$ fixed with $K>0$, allow additional $Q=O(M^3)$ and use the simultaneous pilot schedule. Let $E=\lceil\exp(n\gamma)\rceil$, $F=\lceil n\gamma\rceil$ and use $F\ge2$. Entries omit $O(\cdot)$ in the general column and $\Theta(\cdot)$ for the numerical schedules on the two paths. A pilot returning zero can stop much earlier.

| Budget | General upper order | Exponential $M=E$ | Linear $M=F$ |
| --- | --- | --- | --- |
| Simplex coordinates and constraints | $M,\ M+1$ | $E,\ E+1$ | $F,\ F+1$ |
| Additional pilot overlap calls | $M^2$ | $E^2$ | $F^2$ |
| Level count $d$ | $z^7$ | $n^4 E^3$ | $n^7$ |
| CDF precision $s$ | $z^3$ | $nE$ | $n^3$ |
| CDF request budget | $z^{16}$ | $n^2 E^{12}$ | $n^{16}$ |
| Iterations $N$ | $z^{11}$ | $E^{11}$ | $n^{11}$ |
| Block bits $B$ | $z^8\log z$ | $n^6 E^3$ | $n^8\log n$ |
| Tape bits | $z^{20}\log^2 z$ | $n^8 E^{14}$ | $n^{20}\log^2 n$ |
| Table slots | $z^{19}$ | $n^{11}E^8$ | $n^{19}$ |
| Units | $z^{33}$ | $n E^{22}$ | $n^{33}$ |
| Operand bits $P$ | $z^{22}\log z$ | $n E^{22}$ | $n^{22}\log n$ |
| Work function | $z^{77}\log^2 z$ | $n^3 E^{66}$ | $n^{77}\log^2 n$ |
| Store function | $z^{41}\log z$ | $n E^{33}$ | $n^{41}\log n$ |

On the exponential path $a$ has order $n^3$, $R$ has order $n$, $U$ and $V$ have orders $n^8E^6$ and $n^{10}E^6$. **Correction after [A27](A27_coverage_01.md), sketch.** The first estimate missed the final $+P$ in [units](../../Statement/ResourceSchedule.lean). With $N$ of order $E^{11}$ and $L$ of order $n$, the accumulator term in $P$ has order $nE^{22}$. This dominates the repeated scan of $V$ of order $n^{11}E^{17}$. In turn the scan dominates the setup term $n^{19}E^{14}$ eventually. The $N$ term dominates the slots in `store`. On the linear path $U,V$ have orders $n^{14},n^{16}$, so setup dominates the units and slots dominate the memory factor. The pilot dominates both other schedules on admissible cells by coordinatewise monotonicity. For arbitrary extra precision or confidence use the general bound. A positive-scale input $b$ has no uniform bound in $n,M$ over all experiments.

### A21-G. Accuracy and cost exclusions

For the same cell let $r$ be minimax risk, $B_*$ the full mixture, $T$ the Fourier score of order $M+2$, and $y$ the corrected estimate. The [direct](../../Statement/DirectScore.lean#L14) and [good](../../Statement/SamplingRisk.lean#L13) predicates hold together only on the accuracy event, with failure probability bounded by $2/K$ including rejected runs. This bound may be vacuous for $K\le2$. An unflagged output can still be inaccurate. For relative tolerance $\zeta>0$ require $Q\ge\max(440M^3,\lceil220M^2/\zeta\rceil)$ for $0\le T-y\le\zeta T$. The schedule is polynomial in numerical $Q,K$, which can grow exponentially in their binary lengths. For asymptotics use the simultaneous allocation and a common coupling as in [AllCells.confidence](../../Statement/AllCells.lean). A sum of the cell failure budgets is $1/(2K)$ for the original $K$, and the tail starting at row $m$ is $1/(2Km)$. This suffices for eventual success uniformly across labels almost surely. Cross-cell independence is unnecessary.

| Test | Full mixture against $r$ | Conditional execution and pilot |
| --- | --- | --- |
| Finite | [F1](F1_formal_01.md) gives $1-\sqrt{1-r}\le B_*\le r$. | On the positive good branch the same bracket holds for $y$, hence $B_*/2\le y\le2B_*$. Quiet output zero can miss the lower endpoint for positive $r$. |
| Error exponent | Both lower and upper limits match $r$ for every positive exponential and linear rate by $r/2\le B_*\le r$. | The same argument works on good positive cells. At quiet cells $r<2^{-n^2-b}$ so both exponents there exceed any fixed cutoff eventually, including exact zero by convention. Both limits survive on both paths. |
| Success exponent | [I3](I3_formal_02.md) allows a factor two gap on exponential paths. Both limits vanish on linear paths by the $1/M$ success floor. | On good positive cells $1-r\le1-y\le3(1-r)$. On quiet cells $1-y=1\le2(1-r)$. Thus both limits agree with $r$ on exponential and linear paths. |
| Rate sets | Both endpoint sets agree with those of $r$, including every boundary on both grids. | The comparisons and the vanishing quiet-cell error give both agreements on both grids. The same eventual event handles all positive rates. |

The expanded numerical procedure grows with $n$ even at fixed $M$. [W4](../manuscripts/fourier.md) supplies the separate bounded-size analytical expression. [T30](T30_coord_18.md) uses countably many orders to handle exact threshold equality. These resource bounds apply to a single finite randomized evaluation. No exact finite-time threshold decider, uniform finite relative guarantee without scale information or lower bound against other algorithms follows.

## Primary literature

* [Brackett-Rozinsky and Lemire, §3, p. 4, displayed positional expansion and paragraph immediately before Lemma 2](https://arxiv.org/pdf/2408.06213#page=4) give the mixed-radix expansion and recovery by successive quotients and remainders. The digit formula here is the common-base consequence after permuting coordinates. Lemma 2 concerns uniform random integers. Its independence conclusion is unnecessary and would not apply to general sampled words.
* [Saad, Freer, Rinard and Mansinghka, §4, equation (1) and Algorithm 3, lines 1–5](https://arxiv.org/pdf/2003.03830#page=5) give the dyadic rejection proposal and strict upper cumulative search with saved prefixes. The finite cap, repeated local summation, corrected replies and tape-specific charges require separate arguments.
* [Shoup, §3.3.3–3.3.5, pp. 57–62, Theorem 3.3(i)–(iii)](https://shoup.net/ntb/ntb-v2.pdf#page=80) states the elementary arithmetic costs for bounded-base digits. The $O(P^2)$ conversion is a direct consequence for $O(P)$-bit operands. It does not bound the work of an integral oracle.

The pair-specific construction and the combined resource accounting are applications to this evaluator. I found no statement of the joint schedule in those sources and make no priority claim.

## Independent exact diagnostics

I ran each block as a separate standard-input script with `python3 -B`, Python 3.14.10, assertions enabled. The final scripts exited 0. All values use integers and rational arithmetic. These finite checks cannot establish a general theorem.

### Radix

Pack all tuples by Horner evaluation in an independently listed coordinate order. Check the digit, its exact rational factor, subset products of a three-factor word ending in zero and the eager charge. The output gives $M$, one-letter evaluations across parameters and total charged units.

```python
from itertools import product, combinations
from math import prod
from fractions import Fraction

def counted(i,j,k,x,m,d,J):
    c = 0
    def op(a):
        nonlocal c
        c += 1
        return a
    def erase(a,b):
        low = op(max(b-1,0))
        return b if op(b<a) else low
    def power(b,t,cap):
        v = 1
        for _ in range(t):
            v = op(v*b)
            assert v <= cap
        return v
    r = erase(erase(i,j),erase(i,k))
    hi,lo = op(m-1),op(m-2)
    r = lo if op(k==j) else r
    r = hi if op(k==i) else r
    r = k if op(i==j) else r
    b = op(d+2)
    q = op(x//power(b,r,b**m))
    y = op(q%b)
    assert q < b**m and c==r+14
    a = op(max(y-1,0))
    z = op(d-a)
    cap = (J+1)**d
    f = op(power(J,a,cap)*power(op(J+1),z,cap))
    assert f <= cap
    v = op(m*f)
    v = 0 if op(y==0) else v
    return y,v,c+1

for m in range(2,6):
    words = ops = 0
    I = range(m)
    for i,j,d in product(I,I,range(3)):
        b = d+2
        order = list(reversed(I))
        if i!=j:
            order = [i,j]+[k for k in order if k not in (i,j)]
        seen = set()
        for t in product(range(b),repeat=m):
            x = 0
            for k in order:
                x = x*b+t[k]
            seen.add(x)
            if i!=j:
                assert x//b**(m-2)==b*t[i]+t[j]
            for J in (0,1,7):
                words += 1
                cost = 0
                for k in I:
                    y,v,c = counted(i,j,k,x,m,d,J)
                    f = Fraction(J,J+1)**(t[k]-1) if t[k] else 0
                    assert y==t[k] and v==m*(J+1)**d*f
                    cost += c
                    w = [v,m*(J+1)**d,0]
                    for size in range(4):
                        assert max(map(prod,combinations(w,size))) <= (m*(J+1)**d)**3
                assert cost==m*(d+21)+m*(m-1)//2 <= m*(d+m+20)
                ops += cost
        assert seen == set(range(b**m))
    print(m,words,ops)
```

```text
2 348 15948
3 2673 188973
4 16944 1638816
5 97425 12063000
```

### Numerical schedules and payout

Check the small parameter box, then evaluate budgets alone on exact grids $M=n$ and $M=2^n$. The first line gives $(d,s,N,B,\mathrm{slots},\mathrm{calls},HBR,P)$ on one admissible direct input. In particular $M=2$ already incurs over sixteen billion scheduled endpoint requests, including repeated or known endpoints. This illustrates the scale of an upper schedule. It is no lower bound on alternative methods. The grid lines give $n,M$ and the floor binary logarithms of slots, requests, tape, operand width, work and storage. The last line gives payout fixtures, strictly positive payouts and largest observed output bit length. These fixtures use the upper register bounds, including cases outside the statistical hypotheses, without asserting reachability.

```python
from itertools import product

def l(t):
    return max(1,t.bit_length())

def audit(n,m,b,k,q):
    a = l(q)+(n+2)*l(m)+b*n
    j = n*q
    d = j*a
    h = l(d+2)*m
    s = l(6*n)+h+a
    U,V = (d+1)**2,(n*d+1)**2
    N = q*q*(m*m*q+2*k)
    H = 2*(n+1)*N
    R = l(k*H)
    B = 1+n*(s+2+h+l(j+1)*d)+(n+2)*l(m)
    L = l(2*(m*q*q)**2)
    trial = 1+4*(m+2)**2*(L*(N+1)+B)
    acc = 1+L*(N+1)**2
    assert 4*(m+2)**2*max(L*N,n*(d*l(j+1)+l(m))) < trial
    assert 1+L*(N*(N+1)//2+N+1) <= acc
    pairs = m*max(0,m-1)
    c,w,v = 2*pairs*U,pairs*(3*U+(n+1)*V),pairs*n*U*V
    ext = 4*n*d+n+2+2*pairs*V+m*m
    slots = m*m*(3*U+(n+2)*V+1)+4*(n*d+1)+n+1
    setup = slots+2*m*m*n*V*U+4*(n*d+1)+n+s+m+2
    assert 2*v+ext <= setup and w+m*m*(V+1) <= slots
    g = 100*(m+1)**4*(l(m*q*q)+1)
    p = m+2
    one = 2*m*(2*max(0,m-1)+1)+m*(p+6)+p*(p-1)+3*p-1+20
    ticks = l(m*q*q)*(one+2)+5
    num = ticks+m*(ticks+1)+4
    assert m+8+m*(2*num+11) <= g
    scan = lambda y: y*(l(y)+2)
    draw = scan(m*m)+scan(V)+n*(scan(U)+h)+(2*n+2)*(R+1)
    calls = c+N*n*l(d+2)*max(m-2,0)
    tape = H*B*R
    P = trial+acc+B+h+s+L+l(j)+l(N)+l(R)+l(slots)+16
    units = setup+calls+N*(draw+m*n*(d+m+20)+g+1)+tape+P
    work = units*P**2
    store = (slots+n*(h+2)+m+U+V+N+1)*P+tape
    if m>=2 and n and q and k:
        assert B+acc+l(q)+l(N)+7 <= P
        if m<1000:
            assert calls >= c+N*n*((d+2)**(m-2)-1).bit_length()
    return (d,s,N,B,slots,calls,tape,P,work,store)

for n,m,b,k,q in product(range(3),range(5),(0,1,3),(0,1,2),(0,1,4)):
    raw = audit(n,m,b,k,q)
    K,Q = 2*k*n*(n+1)*m*(m+1),440*m**3+q
    sim = audit(n,m,b,K,Q)
    pilot = audit(n,m,l(4*m)+n*n+b,K,Q)
    assert all(y<=z for y,z in zip(sim,pilot))
    if n and m:
        assert all(x<=y for x,y in zip(raw,sim))

print(audit(1,2,0,3,3520)[:8])
for n in (4,8,16,32,64):
    for m in (n,2**n):
        t = audit(n,m,l(4*m)+n*n,4*n*(n+1)*m*(m+1),440*m**3)
        print(n,m,*(l(x)-1 for x in t[4:]))

from fractions import Fraction
cases = positive = highbit = 0
for n,m,b,k,q in product((1,2),(1,2),(0,2),(0,2),(1,2,5)):
    d,s,N,B,_,_,_,P,_,_ = audit(n,m,b,k,q)
    W = ((1<<s)+2*(d+2)**m)**n*(n*q+1)**(n*d)
    assert 2*W*m**(n+2) <= 1<<B
    v = (2*m*m*q**4)**(N*(N+1)//2)
    for T in (0,1,1<<B):
        for u in (0,N*m*q*v):
            a,c = q*u,44*N*v
            num,den = T*max(0,a-c),2*W*N*q*v
            assert den>0 and max(a,c,num,den).bit_length()<=P
            assert Fraction(num,den)==Fraction(T,2*W)*max(
                0,Fraction(u,N*v)-Fraction(44,q))
            highbit = max(highbit,num.bit_length(),den.bit_length())
            cases += 1
            positive += int(num>0)
print(cases,positive,highbit)
```

```text
(63360, 53, 174531174400, 760414, 96351045154, 16058465284, 21765415545833062400, 1553517673297075965820872)
4 4 57 56 87 102 312 160
4 16 74 81 116 147 441 221
8 8 75 70 107 125 386 200
8 256 115 130 179 235 707 352
16 16 93 84 127 147 462 241
16 65536 190 228 298 412 1238 615
32 32 112 98 147 169 540 282
32 4294967296 328 422 529 765 2296 1143
64 64 131 114 168 191 617 323
64 18446744073709551616 595 808 985 1470 4411 2200
288 16 2216802
```

### Short rows

Compare the bisection against the linear list containing each index as many times as its weight. Enumerate ternary weights and all padded tapes for each displayed row length, including $R=0$, width overflow and zero total. The output gives row length, tapes across all parameters, accepted results, total prefix summands and maximum interior probes.

```python
from itertools import product
from collections import Counter

def one(w,B,tape):
    c = len(w)
    calls = []
    def prefix(k):
        calls.append(k)
        return sum(w[:k])
    b = max(0,prefix(c)-1).bit_length()
    if b>B:
        return None,0,calls
    total = prefix(c)
    for a,block in enumerate(tape,1):
        t = block%(1<<b)
        if t>=total:
            continue
        l,r = 0,c
        while r-l>1:
            m = (l+r)//2
            if t<prefix(m):
                r = m
            else:
                l = m
        return l,a,calls
    return None,len(tape),calls

for c in range(6):
    paths = charged = maxprobes = wins = 0
    for w in product(range(3),repeat=c):
        line = [i for i,v in enumerate(w) for _ in range(v)]
        T = len(line)
        b = max(0,T-1).bit_length()
        for B,R in product(range(4),range(3)):
            observed = Counter()
            for x in product(range(1<<B),repeat=R):
                i,a,L = one(w,B,x)
                paths += 1
                charged += sum(L)
                maxprobes = max(maxprobes,len(L)-2)
                wins += int(i!=None)
                observed[i] += 1
                assert a<=R and sum(L)<=c*(2+max(1,c.bit_length()))
                if b>B:
                    assert (i,a,L)==(None,0,[c])
                    continue
                assert L[:2]==[c,c] and all(0<j<c for j in L[2:])
                starts = [(r,line[t]) for r,k in enumerate(x,1)
                          if (t:=k%(1<<b))<T]
                assert (a,i)==(starts[0] if starts else (R,None))
                if i is None:
                    assert len(L)==2
            if b<=B:
                accepted = ((1<<b)**R-((1<<b)-T)**R)*(1<<(R*(B-b)))
                assert observed[None]+accepted==1<<(B*R)
                assert all(observed[i]*T==v*accepted for i,v in enumerate(w))
    print(c,paths,wins,charged,maxprobes)
```

```text
0 104 0 0 0
1 312 198 621 0
2 936 754 4420 1
3 2808 2274 21338 2
4 8424 6444 87804 2
5 25272 17840 327242 3
```

## Formal verification and outcome

The [verification setup](../ENVIRONMENT.md) pins Lean 4.37.0-rc1 and Mathlib `31ce06ea`. The links give exact types or the defining propositions for the replay targets. All declarations lie under `MinimaxTesting`. I performed source review and independent Python diagnostics only. For every row the coordinator retains the transitive axiom check, both kernels, exact logs, exit statuses and clean repeat. No independent formal proof is claimed for the sharper eager count, the bit-cost interpretation or the explicit growth orders.

| Claim | Module and declaration | Revision |
| --- | --- | --- |
| A21-D | [Radix · Work.Radix.ordered](../../Statement/Radix.lean#L50) | `bf2d1d0` |
| A21-D | [Radix · Work.Radix.digit_formula](../../Statement/Radix.lean#L98) | `bf2d1d0` |
| A21-D | [RadixCost · Work.Radix.readDigit_spec](../../Statement/RadixCost.lean#L44) | `bf2d1d0` |
| A21-D | [RadixCost · Work.Radix.evaluate_spec](../../Statement/RadixCost.lean#L82) | `bf2d1d0` |
| A21-D | [RadixCost · Work.Radix.space](../../Statement/RadixCost.lean#L112) | `bf2d1d0` |
| A21-D | [RadixCost · Work.Radix.guarantees](../../Statement/RadixCost.lean#L150-L161) | `bf2d1d0` |
| A21-M | [ResourcePoly · Resource.Poly.comp](../../Statement/ResourcePoly.lean#L48) | `1f24cdb` |
| A21-M | [ResourceShape · Resource.Input.pSimultaneous](../../Statement/ResourceShape.lean#L77) | `1f24cdb` |
| A21-M | [ResourceShape · Resource.Input.pPilot](../../Statement/ResourceShape.lean#L80) | `1f24cdb` |
| A21-M | [ResourceSchedule · Resource.Input.pWork](../../Statement/ResourceSchedule.lean#L93) | `764983a` |
| A21-M | [ResourceSchedule · Resource.Input.pStore](../../Statement/ResourceSchedule.lean#L94) | `764983a` |
| A21-M | [ResourceBounds · Resource.Input.growth](../../Statement/ResourceBounds.lean#L30) | `d6675dd` |
| A21-M | [ResourceBounds · Resource.Input.limits](../../Statement/ResourceBounds.lean#L46) | `d6675dd` |
| A21-M | [ResourceBounds · Resource.Input.preparation](../../Statement/ResourceBounds.lean#L76) | `d6675dd` |
| A21-M | [ResourceBounds · Resource.Input.measured](../../Statement/ResourceBounds.lean#L95-L102) | `d6675dd` |
| A21-P | [ResourcePay · Resource.Input.paid](../../Statement/ResourcePay.lean#L22) | `41e65db` |
| A21-P | [ResourcePay · Resource.Input.payment](../../Statement/ResourcePay.lean#L53-L60) | `41e65db` |
| A21-S | [ShortScan · Work.Short.scan_spec](../../Statement/ShortScan.lean#L47) | `3830617` |
| A21-S | [ShortCount · Work.Short.accounting](../../Statement/ShortCount.lean#L32) | `3830617` |
| A21-S | [ShortStep · Work.Short.call_cost](../../Statement/ShortStep.lean#L52) | `3830617` |
| A21-S | [ShortStep · Work.Short.one_spec](../../Statement/ShortStep.lean#L83) | `3830617` |
| A21-S | [ShortWalk · Work.Short.path_spec](../../Statement/ShortWalk.lean#L25) | `3830617` |
| A21-S | [ShortDraw · Work.Short.draw_spec](../../Statement/ShortDraw.lean#L65) | `3830617` |
| A21-S | [ShortLoop · Work.Short.program_spec](../../Statement/ShortLoop.lean#L45) | `3830617` |
| A21-S | [Short · Work.Short.guarantees](../../Statement/Short.lean#L12-L29) | `3830617` |
| A21-D,M,P,S,G | [Execution · execution](../../Statement/Execution.lean#L164) | `41e65db` then `33ce96d` |

The combined replay command is `bash scripts/verify.sh theorem Statement.Execution MinimaxTesting.execution`. For the extension at `33ce96d` I reviewed `Statement/Execution.lean` at SHA-256 `fc423907db20fbc3218815527c76094f7f35b012d66334a0e9f59cc3de4655b2`. I checked the conjunction against the component types. Instantiate the code family in `Work.ProgramClaims` by `Work.Radix.codes`. Its [reply premise](../../Statement/Execution.lean#L117) asks for closeness even on the diagonal, where exact CDFs can be supplied in the specification. Only distinct pairs require dyadic answers and are accessed by the prepared program. [digits_eq](../../Statement/IntervalRow.lean) identifies the supplied numerators without a real-number computation. Apply `Table.Assembly` at the same replies for the pool bound, then `Payment` on successful tapes. Apply `Work.Short.Guarantees` at the prescribed block width and compose with the vector and register equalities. The short-row counts alone permit arbitrary widths, for which the indicated tape storage can fail. The extended [Pilot.Joint](../../Statement/PilotJoint.lean) uses the same program when active. Its $Q$ is the full granularity plus the chosen extra precision when matching `Input.pilot`. The finite law reindexing in [pack](../../Statement/PilotArray.lean) serves the probability argument. [A23](A23_screenaudit_01.md) reviews the screened confidence details.

**Verdict.** No outstanding objection to the stated decoder, short-row, polynomial and payout claims in their documented models. All A21 claims remain sketches. The joint target gives specific counters, equalities, widths and polynomial expressions. It does not certify an implementation's total bit time, memory allocator, oracle costs, or a deterministic exact decision at a tolerance boundary. Next run the combined verification on the recorded extension and review the residual scope against the [board](../BOARD.md#research-avenues).
