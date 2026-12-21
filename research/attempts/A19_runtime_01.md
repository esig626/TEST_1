# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A19_runtime_01 / A19 |
| Agent and date claimed | runtime, 2026-12-21 |
| Starting revision | dd40e7fd87f3502ef0ecb6abc77a402196b7aa9a82675f86b07fb5795016bc01 |
| Exact question and method | Independently audit counted queries and integer table execution in T28–29, T32 and T33. Test pathwise costs against the numerical precision and access assumptions. |
| Dependencies and their verification status | IntervalPair, TableAssembly and Work modules at `dd40e7f` and later. Joint verification pending. |

## Disposition and claims

The coordinator published the review assignment at `dcb58f8`. I reviewed the source independently. All mathematical claims here have label **sketch** pending the project's verification procedure.

| Claim | Reviewed statement | Verdict |
| --- | --- | --- |
| A19-I | [T28-Q/R/B](T28_interval_01.md), for fixed replies and every tape in their stated domains | The interval restriction, trace bound and capped word law agree with the dense specification. A row of zero total is never required to supply a successful draw. |
| A19-T | [T29-S/F](T29_table_01.md), [T32-A/P/E/W](T32_table_02.md) under their individual sign and input hypotheses | The integer recurrences, scan bounds and specified counters agree. Raw work counters alone require no probability assumptions. |
| A19-P | [T33](T33_coord_20.md), for a positive finite proposal with the stated table specification, decoding, positive $n,M,J,Q$ and any $R,N$ | Exact equality for all real terminal tests, with the failure branch assigned zero reward. The bound covers external prefix calls on every tape. |
| A19-C | [T28-W](T28_interval_01.md), [T29-C](T29_table_01.md) and the path costs below | Indexed implementation estimates. They require sharing as stated below and an efficient code representation. Machine time, compiler behavior and integral evaluation remain separate. |

## Independent reconstruction and attempted disproof

### A19-I. Prefix information

Write $C=(d+2)^M$, $D=2^s+2C$. For one fixed order let $F$ be the one-observation CDF, $A_j$ its reply in units $2^{-s}$ and $N_j=A_j+2j$. Assume the correct two global endpoints, $0\le A_j\le2^s$ and $|A_j-2^s F(j)|\le1$. Even the worst downward discrepancy of two units between successive replies gives

$$N_{j+1}-N_j\ \ge\ 2^s(F(j+1)-F(j))\ \ge\ 0.$$

The corrected prefix can have flat segments. Since $N_C-N_0=D$, the corrected letters are exactly $(N_{j+1}-N_j)/D$. The assumptions are pointwise in the index, with replies fixed before reading any sampling bits. [Counts.replies_spec](../../Statement/CountsRounding.lean) provides one way to supply these integers by clipping and rounding sufficiently accurate rational replies, with error at most $2^{-(s+1)}$ before rounding. An adaptive source that changes a reply during sampling is outside the theorem. Even memoizing its first answer need not make the result independent of the tape.

For a block $[l,r)$ the total is $T=N_r-N_l$. An accepted threshold $0\le t<T$ starts with $N_l\le N_l+t<N_r$. When bisecting, go left only if the midpoint value strictly exceeds the fixed target $N_l+t$. Equality must go right to skip flat segments. A positive interval of length $a$ shrinks to at most $\lceil a/2\rceil$, hence takes at most $h(a)=\lceil\log_2 a\rceil$ comparisons. Set $h(0)=0$. All probes are strictly interior. At exit $N_x\le N_l+t<N_{x+1}$ selects a unique positive cell, identical to lookup on the dense clipped prefix. Rejection uses no interior query, including for zero length and $R=0$. With $T=1$ a single available trial accepts with no random bits. [`draw_spec`](../../Statement/Interval.lean#L115) even allows trial widths too small to sample the desired law because its comparison is pointwise. The distributional step uses the correct width.

When $T>0$, put $a=2^{h(T)}$. Each new trial assigns a given accepted threshold probability $1/a$ after $j$ rejected trials with probability $((a-T)/a)^j$. Thus an index with integer mass $m$ receives unconditional probability

$$m\sum_{j=0}^{R-1}\frac{(a-T)^j}{a^{j+1}}
=\frac{m}{T}\left[1-(1-T/a)^R\right].$$

Unused padding leaves this unchanged. Denote the bracket by $\rho(T)$ for positive $T$ only. For $M\ge2$ the pair order puts the two selected digits first. Its retained bin $k$ starts at $l=L((d+2)(k_1+1)+k_2+1)$ with $L=(d+2)^{M-2}$, so $r=l+L\le C$. This follows directly from the second digit being least significant in `finProdFinEquiv`. With $M=2$ the search needs zero probes. I checked zero bins and the possibility of losing all mass. In an actual ordered dyadic input with distinct labels, the last bin ends at $C$ and therefore has at least $2L$ units by the upper bound on $A_{C-L}$. Complete discard can occur for more general convolution inputs. The algorithm uses positivity only where established.

### A19-T. Table and pooling

Let $U=(d+1)^2$, $r=nd$, $V=(r+1)^2$, $q=M(M-1)$. A fixed off-diagonal pair has integer increments $g_k=N_{l_k+L}-N_{l_k}$. Let $H_0$ be the unit mass at $(0,0)$, and $H_{m+1}(t)=\sum_{k\le t}g_k H_m(t-k)$, with coordinatewise comparison. A guard that adds $k$ back after truncated subtraction excludes exactly the underflows. The coefficient of $X^{t_1}Y^{t_2}$ in $(\sum_k g_k X^{k_1}Y^{k_2})^m$ is $H_m(t)$. This independent representation verifies both the zero extension outside $[0,md]^2$ and the bound $H_m(t)\le(\sum_k g_k)^m\le D^m$. Every nonnegative product and every subtotal obeys that same bound at its own layer. Dividing by $D^m$ gives the real convolution, which permits the ratio transition only on positive cells. At zero the formal real division convention carries no sampling interpretation.

A scan writes two endpoint arrays and one difference array, then $n+1$ padded layers. The ordered-pair totals are $2qU$ endpoint requests, $q(3U+(n+1)V)$ scalar writes and $qnVU$ multiply-adds. The first layer has no dot products. The scan counts both endpoints of adjacent bins even if the numerical indices agree. Its order is all lower endpoints followed by all upper endpoints. T28's two-entry trace per bin checks the same data, without prescribing this global order.

Put $W=D^n(J+1)^r$, $Z_i=M^nJ^i(J+1)^{r-i}$. Shared powers take $2r+n$ multiplications, then the $r+1$ scales take two each. State $t$ has integer terminal weight $H_n(t)\min(Z_{t_1},Z_{t_2})$. The common positive factor in the minimum is $M^n(J+1)^r$. Thus each array represents $W$ times its real terminal law before normalization. Each pair total is bounded by $WM^n$. Each orientation contributes half of its own real terminal total, so the pooled integer mass is $2W$ times `P.mass` even when the orientations have unequal corrections. The diagonal contributes zero. Multiplying the tiles and scanning them costs $qV$ multiplications and $qV$ additions. A further $M^2$ additions include the zero diagonal slots. In particular the **additional** counters are $n+4r+2+qV$ and $qV+M^2$. All relevant nonnegative subtotals are bounded by $2WM^{n+2}\le2^B$, where $B$ is [`Counts.bitBound`](../../Statement/CountsBits.lean#L10). Use $B+1$ bits for an inclusive endpoint. The input $J$ itself needs separate space when $d=0$. The counters exclude address, comparison, allocation and loop overhead and all operations internal to an integral oracle.

### A19-P. Actual draws and terminal execution

At a positive pooled mass the first row samples the off-diagonal pair, using total $2W\,P.\mathrm{mass}$. The second uses its terminal total. A positive terminal weight implies $H_n(t)>0$. From $H_{m+1}(t)>0$ the increment $k$ has weight $g_k H_m(t-k)$ with the guard above. Every positive choice has $g_k>0$ and $H_m(t-k)>0$. The letter row then has weight $N_{x+1}-N_x$ in that block. At each stage the actual code indexes the saved vectors and extends earlier layers by zero. No enumeration of all $C$ letters occurs in a draw.

As a cross-check, fix a successful pair and word. Ignoring retention, the ratios telescope to the product of the letter numerators times the terminal minimum divided by the total pooled integer mass. The actual successful probability additionally contains the product of $\rho$ over the pooled total, pair terminal total and all $2n$ increment and letter totals along this path. They can vary from word to word. Conditioning the whole program on acceptance and then dropping these factors would generally give a different law. The test of the constant one determines the omitted failure mass. Finite summation over disjoint tape blocks now gives [`Cap.draw`](../../Statement/CapProposal.lean#L27) for any signed test.

For accepted data the nonzero component of digit $a+1$ is $M J^a(J+1)^{d-a}$, and digit zero gives zero. Products over the word represent `P.z` on denominator $(J+1)^{nd}$. Every partial product is bounded by $M^n(J+1)^{nd}$, even when a later factor vanishes. Write $d_t$ for the current integer weight sum, $c_i$ for the [T17](T17_gain_01.md) rounded gain numerator, $G=M Q^2$ and $D_t=d_tG$. The weights $a_i(G^2+c_i)$ normalize to the required multiplicative update. If the running register is $(u,v)$, replacing it by $(uD_t+v\sum_i a_i c_i,vD_t)$ exactly adds the stage reward. In particular the terminal ratio is a **sum**. The estimate uses its average for $N>0$.

The zero-iteration law is a point at the initial sum zero. For the induction, test the result of one draw with the expected terminal test on the remaining suffix from the updated register. Independent finite tapes and zero reward at failure give exactly [`Cap.terminal`](../../Statement/OutputRun.lean#L15). The bound on each external trace is $n h(L)$, and the loop includes the prefix already read on the first failed draw. Hence there are at most $Nn h(L)$ external probes after preparation. A full tape has $N(2n+2)BR$ bits, including unused ones. When $R=0$ and $N>0$ the run rejects in the first row. The number of possible tapes is exponential in this bit count. Evaluating the exact mean by enumeration would exceed the claimed implementation cost.

### A19-P. Correction and probability

For the frozen experiment the extra assumptions are a distinct pair with individual overlap at least $2^{-b}$, $K>0$, $Q\ge440M^3$, [T27's parameters](../../Statement/DirectBudget.lean), fixed close cumulative answers for every pair, ordered codes and dyadic answers off diagonal. The formal `deliver` bound uses $h(L)\le(M-2)\ell(d+2)$, with $\ell(x)=1+\lfloor\log_2 x\rfloor$. The diagonal CDF can be completed in the specification by its exact value. No diagonal integral is used in execution. Write $T$ for the integer pool mass in this paragraph. For $N>0$, a reachable successful register has $v>0$, initially one and then multiplied by positive $D_t$. The rational output is

$$\frac{T\max(0,Qu-44Nv)}{2WNQv}
=\max\left(0,P.\mathrm{mass}\left(\frac{u}{Nv}-\frac{44}{Q}\right)\right).$$

This checks the factor two as well as the sign of the subtraction. The equality with real division in `payout_value` extends to arbitrary zero denominators by Lean's division convention. For an ordinary rational interpretation one needs the positive-denominator invariant. The good set tests `Prefix.precise` on the average and excludes rejection. By the indicator identity, its probability equals the same `Cap.terminal` expectation that [`accurate_tree`](../../Statement/DirectBudget.lean#L18) bounds from below by $1-2/K$. No identification of tapes between the two programs is required. Counting valid tapes uses a mathematical predicate involving the true score. It supplies no procedure to recognize an inaccurate successful result.

### A19-C. Cost and corrections

I challenged sharing at three places.

1. At `dd40e7f` [`Work.observe`](../../Statement/WorkRow.lean#L54) projected `a x` twice. In a strict interpreter without sharing, even a deterministic one-probe child could be run twice while reporting one. The change at `533f12e` to bind the result first resolves the discrepancy in the indexed evaluation order. The extensional Lean identity is unaffected.
2. [`Interval.pick`](../../Statement/IntervalPick.lean) uses the right endpoint for its digit width, then [`Random.sample`](../../Statement/RandomSampler.lean#L19) uses that endpoint as its total. For a short row of length $a$, budget $2+h(a)$ local prefix sums if implemented directly. T28-W's $1+h(a)$ assumes reuse of the total. These are local sums of at most $a$ terms each and never external CDF calls. The asymptotic estimate survives either way.
3. [`Work.advance`](../../Statement/WorkState.lean#L22) uses `numerator` in both score and weight updates. Each use can rescan every tick, and each digit can recompute the pair mass. Without extra caching, $O(M^4\ell(G))$ integer operations per advance suffice with binary powers. There are $2M$ calls of `numerator`, each with $M+1$ tick evaluations of $\ell(G)$ trials. Each test needs $O(M^2+M\log(2M))$ operations including its mass. T17-C's faster estimate presupposes sharing. The explicit register avoids re-expanding the entire prior trajectory.

Numerical work below assumes preallocated indexed arrays, iterative traversal, schoolbook arithmetic and the specific [radix order](../../Statement/ConvolutionPair.lean#L54) or an equally efficient decoder. `Ordered` alone permits any permutation within a bin and gives no such decoder complexity. In radix order a division by $L$ separates the first two digits and the rest. Successive divisions decode all remaining digits from least to most significant. This agrees with `finFunctionFinEquiv` at Mathlib `31ce06ea`, `Mathlib/Algebra/BigOperators/Fin.lean` lines 577–608. The predicate for a query is a comparison of that one-observation encoded index with its threshold. A fixed oracle providing the answer in $O(s+1)$ bits can receive the pair and threshold after shared setup. Supplying arbitrary exact measures, evaluating their densities, computing the integral or obtaining the overlap scale are external costs.

For $M\ge2$, $n,J,Q,N\ge1$ put $K_0=2G^2$. From $c_i\le M^2Q^3$ follow $d_t\le M K_0^t$, $D_t\le K_0^{t+1}$, $v_t\le K_0^{t(t+1)/2}$ and $u_t\le t M Q v_t$. These hold up to the first abort. The two nonnegative summands of the unreduced numerator fit the same bound as their sum. With $p=M+2$ and any $Y\ge\max(2,M,Q,d_t,\max_i b_i)$, where $b_i$ are the vector entries, the test's scaled coordinates are $\le Y^4$ and the sum of their $p$th powers is $\le Y^{4p+1}$. Its two powered products are bounded by $Y^{4p^2}$ via the exponents $3p+4p(p-1)$ and $3p+(4p+1)(p-1)$. Even a trial above the tick cap has $k<2G$ and $k\cdot\mathrm{mass}(b)\le Y^7$. One conservative bit size, up to constants, is

$$P_0=B+1+\ell(J+1)+\ell(2+nMUVNR),\qquad
P=p^2(P_0+(N+1)\ell(K_0))+(N+1)^2\ell(K_0).$$

This also covers the final payout. Each draw incurs at most

$$S=M^2(2+h(M^2))+V(2+h(V))+nU(2+h(U))+n h(L)+(2n+2)(R+1)$$

units up to a constant factor for elementary integer loops and bit-block processing. Each unit costs $O(P^2)$ bit operations. Precompute width and radix constants, and prepare one table of the $d+1$ digit numerators for the decoder in $O(d+1)$ operations. Decoding and multiplying the $nM$ components costs $O(nM)$ per successful draw. The denominator $2W$ needs only $O(M+n+r+s+1)$ additional elementary operations. A bound outside the oracle, including a full tape but discarding each word's trace after counting it, is

$$\begin{aligned}
\mathcal C &= 2qU+Nn h(L),\qquad \mathcal B=N(2n+2)BR,\\
\mathcal W&=\left(qnVU+M+n+r+s+N(S+nM+M^4\ell(G))\right)P^2,\\
\mathcal S&=\left(q(U+nV)+n(1+h(L))+M+r+1\right)P+\mathcal B .
\end{aligned}$$

The first quantity counts requests including repeated or locally known endpoints. The bit-work and storage estimates apply to the stated implementation order. The Lean result counts specific operations and requests. It does not verify a compiler, stack bound, memory allocation pattern or whole-program bit cost. The proof's full law and dense words are used only in its specification.

In the positive-scale application set $J=nQ$, $a=\ell(Q)+(n+2)\ell(M)+bn$, $d=Ja$, $s=\ell(6n)+M\ell(d+2)+a$, $N=M^2 Q^3+2KQ^2$ and $R=\ell(K N(2n+2))$. For relative accuracy $\zeta>0$ one may take $Q=\max(440M^3,\lceil220 M^2/\zeta\rceil)$. With $E=\lceil e^{n\gamma}\rceil$ and $F=\lceil n\gamma\rceil$, subscripts replace $M$ throughout, including its dependent parameters. Only $F\ge2$ cells matter.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| One-observation requests with scale supplied | $\le\mathcal C$ | $\le\mathcal C_E$ | $\le\mathcal C_F$ |
| CDF accuracy | $2^{-s}$ | $2^{-s_E}$ | $2^{-s_F}$ |
| Bit operations and memory outside oracle | $O(\mathcal W), O(\mathcal S)$ | $O(\mathcal W_E), O(\mathcal S_E)$ | $O(\mathcal W_F), O(\mathcal S_F)$ |
| Optimization | One simplex of $M$ weights | $E$ nonnegativity constraints and one normalization | $F$ nonnegativity constraints and one normalization |
| Expanded preparation, fixed relative accuracy | $\Theta(n^3 M^2 d^4)$ multiply-adds for $d\ge1$ | $\Theta(n^3 E^2 d_E^4)$ | $\Theta(n^3 F^2 d_F^4)$ |

At fixed $\gamma,\zeta$ with polynomial $b,K$ in $n,M$, these are polynomial bounds in $n,M$ and therefore polynomial along the linear grid. Preparation alone grows exponentially in $n$ on the exponential grid. The simultaneous choice $K=2L_0 n(n+1)M(M+1)$ for fixed positive integer $L_0$ has the required growth. The scale term $b$ has no uniform bound here. [T31](T31_coord_19.md) offers a separate pilot for limits. The expanded computation grows with $n$ at fixed $M$. The bounded-size analytical criterion is [W4](../manuscripts/fourier.md).

## Scope against the four tests

Let $r_*$ denote the frozen minimax risk and $y$ a successful corrected output on the good event. These comparisons rely on the separate accuracy results. No modification of the common mixture, orders or directions is used.

| Test | Full mixture | Effect of the counted execution |
| --- | --- | --- |
| Finite sample | [F1](F1_formal_01.md) gives the square-root lower bound and upper bound $r_*$. | The same comparison for $y$ on the event from [T27](T27_coord_17.md). The zero-overlap branch uses the separate zero test. |
| Error exponent | Both lower and upper limits agree with those for $r_*$ on each grid. | For eventual good outputs $r_*/2\le y\le r_*$, preserving both limits including zeros on both grids. |
| Success exponent | Both limits vanish on the linear grid. [I3](I3_formal_02.md) permits a gap on the exponential grid. | For eventual good outputs $1-r_*\le1-y\le3(1-r_*)$ gives both limits on either grid. |
| Rate sets | Both endpoint sets and all their boundaries on each grid agree by F1. | Eventual good comparisons for every path give both sets with all boundary memberships on both grids. |

Single-cell confidence alone cannot assert simultaneous accuracy. That requires a joint construction and a summable allocation as in [A15](A15_coupling_01.md) and [A16](A16_execution_01.md). The execution analysis establishes no deterministic polynomial-time decision of exact sample membership and no lower bound on other methods.

## Comparison with primary sources

* [Saad, Freer, Rinard and Mansinghka, section 4, Algorithm 3, lines 1–5](https://arxiv.org/pdf/2003.03830#page=5) give the uncapped dyadic rejection sampler with strict upper cumulative lookup. Restricting bisection to a known occupied block follows directly from the prefix invariant. The consistent correction, finite cap and adaptive product of retention probabilities require the calculations above.
* [Heng, Jacob and Ju, Appendix A, equations (8)–(11)](https://arxiv.org/pdf/2012.03103#page=9) give a fixed-sum Bernoulli table and conditional ratios. The table argument here extends the conditioning calculation to paired sums, lost mass, terminal tilting and integer counters.
* [Bhattacharyya et al., Theorem 5 and Definition 7](https://arxiv.org/pdf/2502.10527#page=4) estimate a two-product similarity in the explicit component model using likelihood-ratio sparsification. This leaves open the operations required to access a joint decoded vector via one-observation prefix integrals.
* [Bagnall, Stewart and Banerjee, Lemma 3.6 and Theorems 3.8–3.9](https://arxiv.org/pdf/2211.06747#page=10) obtain uniform choices and expectation preservation with fair bits. Their formulation allows infinite paths. Here each branch has a finite cap, a failure flag and a pathwise query bound.
* [Cesa-Bianchi, Mansour and Stoltz, Lemma 2](https://arxiv.org/pdf/math/0602629#page=8) analyze the product update. Carrying the normalizer in integers is an algebraic consequence for rational gains. The end-to-end accounting for this particular oracle and estimator is specific to this project. No priority claim is made.

## Formal scope and history

2026-12-21. Began at `dd40e7f`, reviewed T28–29 and T32 there, then checked the T33 register materialization at `4d845d3` and the remaining T33 changes at `001f03c791a4505521597525f67ce26e4ff984c0bfb632c744d72b04971012e9`. I reported the duplicated projection, the short-row total and the difference between shared and repeated tick work to the coordinator. The duplication in `observe` was corrected. A19-C records both arithmetic conventions. The attempt introduces no new Lean declaration.

For every row the link gives the exact type. Use `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.<declaration>` in the [pinned setup](../ENVIRONMENT.md), Lean 4.37.0-rc1 and Mathlib `31ce06ea`. These are reproduction instructions. No Lean jobs were run for this independent review. The coordinator owns the transitive axiom audit, kernel replays, logs, exit status and clean repeats. Each remains pending here.

| Claim | Module and exact declaration | Revision |
| --- | --- | --- |
| A19-I | [Interval · Interval.draw_spec](../../Statement/Interval.lean#L115) | `dd40e7f` |
| A19-I | [IntervalRow · Interval.implements](../../Statement/IntervalRow.lean#L62) | `dd40e7f` |
| A19-I | [IntervalPair · Interval.pair_law](../../Statement/IntervalPair.lean#L69) | `dd40e7f` |
| A19-T | [TableResult · Table.guarantees](../../Statement/TableResult.lean#L26) | `dd40e7f` |
| A19-T | [TableAssembly · Table.assembly](../../Statement/TableAssembly.lean#L53) | `dd40e7f` |
| A19-P | [WorkRow · Work.pick_then](../../Statement/WorkRow.lean#L26) | `001f03c` |
| A19-P | [WorkWord · Work.word_runs](../../Statement/WorkWord.lean#L23) | `001f03c` |
| A19-P | [WorkPool · Work.draw_runs](../../Statement/WorkPool.lean#L27) | `001f03c` |
| A19-P | [WorkData · Work.vector_eq](../../Statement/WorkData.lean#L31) | `001f03c` |
| A19-P | [WorkState · Work.represents_step](../../Statement/WorkState.lean#L48) | `001f03c` |
| A19-P | [WorkLoop · Work.loop_runs](../../Statement/WorkLoop.lean#L36) | `001f03c` |
| A19-P | [WorkProgram · Work.input_size](../../Statement/WorkProgram.lean#L22) | `001f03c` |
| A19-P | [WorkProgram · Work.program_runs](../../Statement/WorkProgram.lean#L29) | `001f03c` |
| A19-P | [WorkPay · Work.payout_value](../../Statement/WorkPay.lean#L18) | `001f03c` |
| A19-P | [WorkPay · Work.probability](../../Statement/WorkPay.lean#L44) | `001f03c` |
| A19-P | [WorkDeliver · Work.deliver](../../Statement/WorkDeliver.lean#L18) | `001f03c` |

**Outcome.** I found no counterexample to the mathematical law, the specific counters or the revised pathwise query accounting. The stronger wall-clock and unrestricted integration claims do not follow. A19-C is an independent complexity estimate. [T34](T34_register_01.md) separately targets the register bounds and operation counts. See [A20](A20_runtime_02.md) for the follow-up review. The open items include formal replay, verification of the combined costs against the brief and independent review of the final manuscript.

## Independent exact checks

Python 3.14.10, integer and rational arithmetic only, exit 0. Run the block below with `python3` and assertions enabled. These finite checks are diagnostics, with zero arithmetic rounding error. They supply no proof for general inputs.

* The first line reports intervals, zero-total intervals, accepted thresholds and small padded tapes. I exhaust all monotone corrected prefixes generated by the indicated raw arrays, including some without a closeness witness. The strict lookup test requires only monotonicity. The tape check uses one extra bit per trial.
* For the next nine rows $R=0,1,2$ in turn, the uncorrected truth has half its mass at each extreme code. Alternating perturbations at $s=2$ meet the allowed error even though raw replies decrease. The corrections differ by pair. The script compares the indexed tables and the complete retained paths against explicit dense enumeration. It prints the five counters, pool numerator, positive candidate words counted with their pair, distinct candidate vectors and total success probability. The path test analytically sums the geometric retry probabilities and compares them with the direct product formula.
* Two-step register tests compare integer quantities with exact normalized rationals for all pairs of the last 43 vectors plus the zero vector and a one-coordinate vector. Each row gives $Q$, count, number of distinct terminal sums and extrema. The final two lines exercise both branches of the payout. Small diagnostic grids test arithmetic only. They do not meet the parameter requirements of the confidence theorem.

```python
from itertools import product
from collections import Counter
from math import prod
from fractions import Fraction as F

def h(x):
    return (max(1, x)-1).bit_length()

def locate(N, l, r, t):
    assert 0 <= t < N[r]-N[l]
    target, a, b, probes = t+N[l], l, r, []
    while b-a > 1:
        m = (a+b)//2
        probes.append(m)
        if N[m] <= target:
            a = m
        else:
            b = m
    assert all(l < m < r for m in probes) and len(probes) <= h(r-l)
    assert N[a] <= target < N[a+1]
    return a, len(probes)

intervals = empty = checks = trials = 0
for C in range(1, 6):
    for s in range(3):
        for mid in product(range(2**s+1), repeat=C-1):
            N = [a+2*j for j,a in enumerate((0,*mid,2**s))]
            if N != sorted(N):
                continue
            for l in range(C+1):
                for r in range(l,C+1):
                    intervals += 1
                    empty += N[l] == N[r]
                    ref = [i for i in range(l,r) for _ in range(N[i+1]-N[i])]
                    for t,i in enumerate(ref):
                        assert locate(N,l,r,t)[0] == i
                        checks += 1

for T in range(1,15):
    size = 2**h(T)
    for R in range(3):
        counts = Counter()
        for tape in product(range(size*2), repeat=R):
            trials += 1
            counts[next((x % size for x in tape if x % size < T),None)] += 1
        assert counts[None] == (2*(size-T))**R
        assert all(counts[i]*T == (2*size)**R-counts[None] for i in range(T))
print(intervals, empty, checks, trials)

def square(d):
    return tuple(product(range(d+1), repeat=2))

def powers(b,r):
    a = [1]
    for _ in range(r):
        a.append(a[-1]*b)
    return a

def audit(M,d,n,J,R):
    def chance(T,k):
        a = 2**h(T)
        return sum(F(k*(a-T)**r,a**(r+1)) for r in range(R))
    B, r, q = d+2, n*d, M*(M-1)
    C, L = B**M, B**(M-2)
    K, S = square(d), square(r)
    U, V = len(K), len(S)
    calls = writes = dot = adds = mass = 0
    u,v,w = powers(J,r), powers(J+1,r), powers(M,n)
    muls = len(u)+len(v)+len(w)-3
    z = []
    for a in range(r+1):
        z.append(w[-1]*u[a]*v[r-a])
        muls += 2
    live = []
    for i,j in square(M-1):
        adds += 1
        if i == j:
            continue
        N = [0]+[2*t+2+(-1)**(t+i) for t in range(1,C)]+[2*C+4]
        left = {k:L*((k[0]+1)*B+k[1]+1) for k in K}
        g = {k:N[l+L]-N[l] for k,l in left.items()}
        calls += 2*len(left)
        writes += 2*len(left)+len(g)
        H = [{s:int(s==(0,0)) for s in S}]
        writes += len(H[0])
        for m in range(n):
            layer = Counter()
            for s in S:
                for k in K:
                    a = s[0]-k[0],s[1]-k[1]
                    layer[s] += g[k]*H[m].get(a,0)
                    dot += 1
                writes += 1
            H.append(layer)
        terminal = {}
        total = 0
        for s in S:
            terminal[s] = H[n][s]*min(z[t] for t in s)
            muls += 1
            total += terminal[s]
            adds += 1
        letters = {}
        for x in range(C):
            a,b = divmod(x//L,B)
            if a*b*(N[x+1]-N[x]):
                digs = {i:a,j:b}
                val = x%L
                for t in range(M):
                    if t not in digs:
                        val,digs[t] = divmod(val,B)
                letters[x] = tuple(digs[t] for t in range(M))
        def state(X):
            return tuple(sum(letters[x][t]-1 for x in X) for t in (i,j))
        def freq(X):
            return prod(N[x+1]-N[x] for x in X)
        dense = []
        for m in range(n+1):
            direct = Counter()
            for X in product(letters, repeat=m):
                direct[state(X)] += freq(X)
            assert all(H[m][s] == direct[s] for s in S)
            dense.append(direct)
        gold = Counter()
        for X in product(letters, repeat=n):
            def component(t):
                D = [letters[x][t] for x in X]
                return 0 if 0 in D else prod(M*J**(a-1)*(J+1)**(d+1-a) for a in D)
            vec = tuple(map(component,range(M)))
            leaf = freq(X)*min(vec[i],vec[j])
            gold[state(X)] += leaf
            P, T, probes = F(1), [], 0
            for m,x in enumerate(X):
                s = state(X[m:])
                k = state((x,))
                a = state(X[m+1:])
                l = left[k]
                probes += locate(N,l,l+L,N[x]-N[l])[1]
                P *= chance(H[n-m][s],g[k]*H[n-m-1][a])
                P *= chance(g[k],N[x+1]-N[x])
                T.extend([dense[n-m][s],sum(N[t+1]-N[t] for t in letters if state((t,))==k)])
            assert probes <= n*h(L)
            live.append((vec,leaf,total,T,P*chance(total,terminal[state(X)])))
        assert all(gold[s]==terminal[s] for s in S)
        mass += total
    assert (calls,writes,dot) == (2*q*U,q*(3*U+(n+1)*V),q*n*V*U)
    assert (muls,adds)==(n+4*r+2+q*V,q*V+M*M)
    assert sum(t[1] for t in live)==mass
    law = Counter()
    for vec,leaf,total,T,P in live:
        path = P*chance(mass,total)
        exact = F(leaf,mass)*prod(1-F(2**h(t)-t,2**h(t))**R for t in [mass,total]+T)
        assert path == exact
        law[vec] += path
    print((calls,writes,dot,muls,adds),mass,len(live),len(law),sum(law.values()))
    return law


for R in [0,1,2]:
    for args in [(2,0,1,1),(2,1,2,1),(3,1,2,2)]:
        law = audit(*args,R)

def advance(a,num,den,b,Q):
    M,d = len(a),sum(a)
    p,H,K = M+2,M*Q**2,2*M**2*Q**4
    X = [(M*(Q-1)*v+d)*t for v,t in zip(a,b)]
    Y = sum(min(i,j) for i in b for j in b)-sum(b)
    S = sum(x**p for x in X)
    def find(x,t):
        k,A = 0,2*Q*t
        for j in reversed(range(H.bit_length())):
            z = k+2**j
            if 0 < z*Y <= A and A**p*x**(p*(p-1)) <= (A-z*Y)**p*S**(p-1):
                k = z
        return k
    ks = [find(x,t) for x,t in zip(X,b)]
    c = [M*(Q-1)*k+sum(ks) for k in ks]
    A = [v*(H**2+i) for v,i in zip(a,c)]
    u = num*d*H+den*sum(v*i for v,i in zip(a,c))
    v = den*d*H
    w = [F(t,d) for t in a]
    x = [t*(z*F(Q-1,Q)+F(1,Q*M)) for t,z in zip(b,w)]
    s = sum(t**p for t in x)
    m = sum(min(b[i],b[j]) for i in range(M) for j in range(i))
    if m:
        for i in range(M):
            def valid(k):
                r = b[i]-m*F(k,Q)
                return r>=0 and (b[i]*x[i]**(p-1))**p <= r**p*s**(p-1)
            assert valid(ks[i]) and not valid(ks[i]+1)
    else:
        assert not any(ks)
    G = [F(Q-1,Q)*F(k,Q)+F(sum(ks),H) for k in ks]
    y = [t*(1+z/H) for t,z in zip(w,G)]
    assert all(F(t,sum(A))==z/sum(y) for t,z in zip(A,y))
    assert F(u,v)==F(num,den)+sum(t*z for t,z in zip(w,G))
    assert 0 < sum(A) <= d*K
    return A,u,v

for Q in [1,3]:
    values = set()
    test = [*law,(0,0,0),(9,0,0)]
    for b in test:
        y = advance([1]*3,0,1,b,Q)
        for c in test:
            a,u,v = advance(*y,c,Q)
            values.add(F(u,v))
            assert v <= (18*Q**4)**3 and u <= 6*Q*v
    print(Q,len(test)**2,len(values),min(values),max(values))

Q = 440*3**3
b = next(v for v in law if v[0] == v[1] and v[0] and not v[2])
a,u,v = advance(*advance([1]*3,0,1,b,Q),b,Q)
A,W = 192024,(4+2*27)**2*3**2
for t in [u,0]:
    ans = F(A*max(0,Q*t-88*v),4*W*Q*v)
    assert ans == max(0,F(A,2*W)*(F(t,2*v)-F(44,Q)))
    print(b,ans)
```

```text
12995 4147 53437 7608
(4, 10, 2, 5, 6) 16 2 1 0
(16, 78, 144, 30, 22) 1288 13 7 0
(48, 234, 432, 66, 63) 192024 268 43 0
(4, 10, 2, 5, 6) 16 2 1 1273/4096
(16, 78, 144, 30, 22) 1288 13 7 565940453/2147483648
(48, 234, 432, 66, 63) 192024 268 43 74665810242369/140737488355328
(4, 10, 2, 5, 6) 16 2 1 1479875/2097152
(16, 78, 144, 30, 22) 1288 13 7 1471427977563690705/2305843009213693952
(48, 234, 432, 66, 63) 192024 268 43 16613902761362134012215014427/19807040628566084398385987584
1 2025 1 0 0
3 2025 6 0 8852/19845
(54, 54, 0) 4613144594105600727538609/5194900113326134745094000
(54, 54, 0) 0
```
