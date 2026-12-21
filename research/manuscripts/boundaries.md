# Independent threshold and boundary behavior on two identification grids

## Abstract

For any finite list of positive cuts, one can prescribe a sequence in $[0,1]$ on each interval and at each cut. A single array of identification experiments realizes those sequences as minimax errors up to the factor $1-1/M$, eventually along each fixed growth path. Exponential and linear growth can have independent prescriptions. The result includes coincident or separated transitions and endpoints with no limiting error.

## Theorem 1. Simultaneous realization

For $n\ge1$ and $M\ge2$, let $r(n,M)$ be the infimum of the worst-case probability of error over all measurable randomized rules outputting a single label. Each label supplies n independent draws from its law. The choices of the M laws may vary arbitrarily between cells. Use the paths
$$m_{E,\gamma}(n)=\lceil e^{n\gamma}\rceil,\qquad
m_{L,\gamma}(n)=\lceil n\gamma\rceil,\qquad \gamma>0.$$
Ignore inadmissible initial indices.

Fix a finite index set I. For each regime e choose positive cuts $c_{e,i}$, $i\in I$. Assign a sequence $u_{e,s}(n)\in[0,1]$ to each regime and each vector s of three-way comparisons with the cuts. Then there is **one array** of experiments on the natural numbers such that for both regimes and every positive rate, eventually
$$r(n,m_{e,\gamma}(n))=u_{e,s}(n)\left(1-\frac{1}{m_{e,\gamma}(n)}\right),\qquad
s_i=\operatorname{compare}(\gamma,c_{e,i}).$$
For every real x the risk tends to x if and only if the indicated sequence tends to x. The index after which the equality holds may depend on the rate.

**Proof.** For each cell choose the exponential prescription if $M>n^2$ and the linear prescription otherwise. In the selected regime compare M to the integer sizes at the cuts at that n. Apply the verified [single-cell range theorem](../../Statement/Realization.lean#L114) to the resulting prescribed value multiplied by $1-1/M$. The product is in the attainable interval $[0,1-1/M]$. This fixes the entire array before a rate is selected.

For any fixed positive rate the comparison with $n^2$ eventually selects its regime. Distinct positive rates in a given regime eventually have strictly ordered integer sizes. Equality at a cut gives equal integer sizes for every n. Finiteness makes the comparisons correct simultaneously after some index. This proves the equality. The factor tends to one and is eventually positive, so multiplication and division give the equivalence of limits.

## Theorem 2. Boundaries

In each regime independently choose $0<a\le b$, $p\in[0,1]$ and sequences $u_n,v_n\in[0,1]$. Require the sequences to agree if $a=b$. For one common array the risk tends to x exactly under the corresponding condition below.

| Rate | Condition for the limit x |
| --- | --- |
| $0<\gamma<a$ | $x=0$ |
| $\gamma=a$ | $u_n\to x$ |
| $a<\gamma<b$ | $x=p$ |
| $\gamma=b$ | $v_n\to x$ |
| $b<\gamma$ | $x=1$ |

**Proof.** Apply Theorem 1 with two cuts and the five displayed prescriptions. If the cuts coincide the open middle interval is empty and the two endpoint rows agree.

For $0<p<1$, the reliable set consists of $(0,a)$ together with a if $u_n\to0$ and b if $v_n\to0$. The strong-converse set consists of $(b,\infty)$ together with a if $u_n\to1$ and b if $v_n\to1$. When $a<b$, the usual initial and final intervals with respective thresholds a and b occur together exactly when u does not tend to one and v does not tend to zero. For instance, $u_n=1$ and $v_n=0$ give an isolated point in each set. For $a=b$ the common sequence decides the membership of the single cut. At any cut a sequence without a limit precludes convergence there. More general finite prescriptions allow multiple disjoint intervals in either region. The result does not impose any nesting on the cell laws. For a criterion applied to a given array and the associated finite sample tests, see the [Fourier result](fourier.md).

## Verification

Both results are in the first conjunct of [MinimaxTesting.rateAndOracle](../../Statement/RateAndOracle.lean#L12-L31), source `4a2bb88`, [replay at f2b5fa1](../logs/rate-oracle-f2b5fa1.log). The construction is [Realization.prescribe_regions](../../Statement/Boundary.lean#L78) and [Realization.boundary](../../Statement/Boundary.lean#L116). The exact meaning of the eventual equality and all limit assertions is [Realization.Follows](../../Statement/Boundary.lean#L17). The single-cell input is `MinimaxTesting.Realization.exact_range` from the same replay graph.
