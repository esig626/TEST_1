# Independent audit of path charges and joint confidence

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A24_chargeaudit_01 / A24 |
| Agent and date claimed | chargeaudit, 2026-12-21 |
| Starting revision | ffe02c03cf5c58bc80725342324a28cd6820bf5f2e3737d5082896cf5314bbf6 |
| Exact question and method | Challenge the T39 combined arithmetic implementation and T40 confidence event including finite promised separation, general pilot fallback and array claims. |
| Dependencies and their verification status | T39, T40 and Execution at 33ce96d plus their earlier independent audits. |

## Scope and status

I checked [T39](T39_coord_23.md) and [T40](T40_coord_24.md) against the [brief](../BRIEF.md), [frozen definitions](../../Statement.lean), [T38](T38_coord_22.md), [A21](A21_costview_01.md) and [A23](A23_screenaudit_01.md). The statements below are **sketch** pending formal verification. The diagnostics use exact integers and rational comparisons.

| Claim | Scope |
| --- | --- |
| A24-C | For $M\ge2$ the counted loop preserves the option and interior query count for every draw sequence. Under `Capped`, `execute` returns the prescribed payout option within the stated budgets. |
| A24-D | At admissible positive-scale inputs the cap and payout-width conclusions hold on every tape. A subset of uniform mass at least $1-2/K$ gives completed answers satisfying both accuracy conditions. |
| A24-P | At the promised precision the quiet decision recovers exact zero. Without a promise, only a designated quiet cell can use the small-risk exception. |
| A24-G | One coupling gives simultaneous soundness at confidence at least $1-1/(2L)$, and almost surely eventual soundness uniformly in $M$. The finite sample inclusions apply on paths avoiding the exception. |

### Attempt history

| Date and revision | Challenge and result |
| --- | --- |
| 2026-12-21, `f1c7cd4` | Checked the first bill. The separate sums of projections of `Table.schedule` could trigger repeated preparation under eager execution. The payout also treated $W$ as given. Flagged both. |
| 2026-12-21, `025314a` | Checked the substituted closed counts and scale construction. Recomputed the charges for first rejection, final-letter rejection and completion. The failed path can cost more than the completed one. |
| 2026-12-21, `c160180` | Challenged the direct guarantee at a pilot tie and at a rejected active tape that passes the older numerical screen. The option and the quiet predicate separate these cases. Reviewed the finite marginal proof and the two quantifier orders. |
| 2026-12-21, `97fd3c2` | Checked the oracle witnesses and full conjunction. The earlier Execution type is retained unchanged. |

## A24-C. Derivation of the bill

Write $\ell(t)=\lfloor\log_2 t\rfloor+1$ for positive integers, with $\ell(0)=1$. Use the parameters of [Resource.Input](../../Statement/ResourceShape.lean) and the [schedule](../../Statement/ResourceSchedule.lean). Here $s$ denotes the precision of a prefix reply and $b$ the overlap scale.

$$
\begin{aligned}
J&=nQ, & a&=\ell(Q)+(n+2)\ell(M)+bn, & d&=Ja,\\
C&=(d+2)^M, & h&=M\ell(d+2), & s&=\ell(6n)+h+a,\\
D&=2^s+2C, & W&=D^n(J+1)^{nd}, & q&=M(M-1),\\
U&=(d+1)^2, & V&=(nd+1)^2, & N&=Q^2(M^2Q+2K),\\
H&=N(2n+2), & R&=\ell(KH), &
B&=1+n(s+2+h)+nd\ell(J+1)+(n+2)\ell(M).
\end{aligned}
$$

A short row of length $c$ reads its total for the width test. A passing row reads the total again for sampling. If accepted, the inverse prefix search reads at most $\lceil\log_2 c\rceil$ further prefixes at interior indices. A prefix of length $j$ costs $j$ summands. The tests take the recorded attempts plus one per visited row. This gives at most $\sigma(c)+R+1$ with $\sigma(c)=c(2+\ell(c))$, including zero totals, overflow and cap exhaustion. There are two initial short rows of lengths $M^2,V$ and up to $n$ increment rows of length $U$. An increment can lead to one letter search in an interval of length $(d+2)^{M-2}$. It uses cached endpoints, up to $R$ trials, one width test and at most $(M-2)\ell(d+2)$ interior probes. The probe count is also accumulated separately for the oracle budget. Thus the [measured draw](../../Statement/ShortDraw.lean) fits

$$
\sigma(M^2)+\sigma(V)+n\sigma(U)+nh+(2n+2)(R+1).
$$

At a completed draw the [decoder](../../Statement/RadixCost.lean) costs $n\sum_{i=0}^{M-1}(i+d+21)$ because the coordinate positions permute all $M$ places. The [register step](../../Statement/RegisterCost.lean) evaluates two mass sums per trial, all powered comparisons even at zero mass, and recomputes the gain numerators for the score. Per update it costs $M+8+M(f+9)+M(f+2)$ where $f$ is `numOps`. Writing $p=M+2$, I obtain

$$
\begin{aligned}
g &=2M(2(M-1)+1)+M(p+6)+p(p-1)+3p-1+20,\\
j &=5+\ell(MQ^2)(g+2),\qquad f=j+M(j+1)+4.
\end{aligned}
$$

Here $g$ counts one trial and $j$ one digit search. A successful iteration increments both counters by the measured draw contributions, charges one dispatch, decoding and the update, and starts the tail with the updated register. A failed iteration contributes the draw up to failure and one dispatch, with no update or tail. The zero-iteration base case contributes zero. Induction on the remaining length, for every starting register, preserves the option and query count of `Work.loop`. The loop charge $u$ is at most $N(\mathrm{draw}+\mathrm{decode}+\mathrm{gain}+1)$.

The [forward cache](../../Statement/TableSchedule.lean) uses $c=2qU$ endpoint calls, $w=q(3U+(n+1)V)$ scalar writes and $v=qnVU$ multiply-adds. The [terminal stage](../../Statement/TableCost.lean) contributes $4nd+n+2+qV$ multiplications and $qV+M^2$ additions. The power arrays take $2nd+n$ multiplications, each of $nd+1$ scales takes two more, and the remaining terms come from tiles and summing the rows and pool. A diagonal contributes only to the final sum. All three forward counts are substituted by formula in [execute](../../Statement/PathCharge.lean), so the program needs one assembled pool.

For $W$, repeated multiplication from one gives $M+s+n+nd$ operations, with five more for $d+2$, $2C$, adding $2^s$, $J+1$ and multiplying the last powers. This is the declared `scaleCharge` $z$, including on rejected paths, given schedule parameters and exponents. If $(a_0,a_1)$ are the final gain registers and $T_0$ the integer pool mass, the returned pair is

$$
(T_0 (Q a_0 -44N a_1)_+,\ 2WNQ a_1).
$$

Eight multiplications and one natural subtraction give the nine payout units. A rejection retains `none` and incurs no payout. Let $j'$ count interior probes on the actual path. Then the ticket contains $c+j'$ calls and the following unit count.

$$
w+2v+(4nd+n+2+2qV+M^2)+M+z+(c+j')+HBR+u+9\mathbf1_{\rm completed}.
$$

The $M$ term initializes the weight vector. The full tape $HBR$ is charged even on early exit. An interior request pays both its search unit and its oracle-access unit. By [preparation](../../Statement/ResourceBounds.lean), $w+M\le\mathrm{slots}$, $\mathrm{slots}+z\le\mathrm{setup}$ and $2v+4nd+n+2+2qV+M^2\le\mathrm{setup}$. With `Capped` we have $c+j'\le\mathrm{calls}$. Also $9\le P$ for $P=$ `operandBits`. Adding gives the asserted $2\,\mathrm{units}$ bound. Multiplication by $P^2$ gives $2\,\mathrm{work}$ in the same model.

As an independent check, expanding the signed difference of `setup` and $w+2v+4nd+n+2+2qV+M^2+M+z$ gives
$$
3MU + \big(M(n+2)-q+2MnU\big)V+3nd+4-M.
$$
This is nonnegative on actual program inputs with $n\ge1,Q\ge440M^3$, since then $U\ge M$. The formal bound uses the factor two and avoids this extra argument.

## A24-D. Positive-scale input, widths and probability

Fix an experiment with $n\ge1,M\ge2$, $K\ge1,Q\ge440M^3$, and one distinct pair of one-letter overlap at least $2^{-b}$. All natural parameters are numerical inputs. Each [reply function](../../Statement/PilotProgram.lean#L28-L32) is fixed before reading the tape. It approximates the CDF strictly below each index from $0$ through $C$ for the joint rounded density vector under the uniform mean law, with the two designated coordinates most significant in the radix order. Error is at most $2^{-s}$ and both endpoints are exact. For distinct pairs the numerator is integral in $[0,2^s]$ over denominator $2^s$. Diagonal closeness is a proof premise, satisfiable by the true CDF. The algorithm skips the diagonal. The input representation for execution is the dyadic numerator. Picking different replies for a fixed index after viewing random bits is outside this assumption.

A perturbation can make adjacent numerators decrease by two. Adding $2j$ at index $j$ restores monotonicity with total $D$. Corrected endpoints, forward rows, terminal and pooled sums fit the bounds of [Table.Assembly](../../Statement/TableAssembly.lean) and [Counts.bits](../../Statement/CountsBits.lean), with the inclusive bound $2^B$ allowed. [Work.deliver](../../Statement/WorkDeliver.lean) supplies `Capped` on **every** tape. This removes that local premise from [delivered](../../Statement/PathDelivery.lean). Completed runs have positive register denominator by [Register.loop_positive](../../Statement/RegisterLoop.lean), including runs whose estimates are inaccurate. With $A=$ `accumulatorBits` and $l=\ell(2M^2Q^4)$, both $a_0$ and $Na_1$ are at most $2^A$. Also $Q\le2^l$ and $\max(T_0,2W)\le2^B$. The two subtraction operands are at most $2^{A+l}$ and $2^{A+6}$, the returned integers at most $2^{B+A+l}$, strictly below $2^P$. See [payment](../../Statement/ResourcePay.lean). No rational reduction or real quotient evaluation is required.

At a visited positive row of integer total $m$ with weight $w_i$, put $V'=2^{\lceil\log_2m\rceil}$. The chance of selecting $i$ is $(w_i/m)(1-(1-m/V')^R)$. This follows by summing over the first accepted block, including the case $m=1$. The per-row loss is at most $2^{-R}$. The unused suffix remains uniformly distributed since its bits were reserved independently. A path's retention may vary with the drawn values. Bounding the loss unconditionally across at most $H$ rows avoids conditioning on survival. Combining the earlier optimizer allowance and this loss gives

$$
2Q^2/N + H/2^R \le 1/K+1/K.
$$

The denominator in the finite probability is exactly $2^{HBR}$ counting unused bits. The witness $v$ in `Delivered` can be chosen as the original `Cap.valid` filter on the ordinary register output. An element of $v$ cannot reject. Substituting $T_0/(2W)$ for the proposal mass identifies the returned ratio with the corrected score in [precise](../../Statement/DirectRisk.lean). The latter includes approval and [direct](../../Statement/DirectScore.lean) for **this** experiment. Mere approval allows a witness with matching risk and mixture values, which would be insufficient for this identification. Writing $T$ for its Fourier score, $r$ for true minimax risk and $y$ for the ratio, one gets
$$
0\le T-y\le\min\{110M^2r/Q,\ 220M^2T/Q,\ r/(4M)\}.
$$
Only the subset implication $v(x)\Rightarrow\mathrm{Success}(x)$ is needed. The estimate carries no computable flag for inaccuracy on a completed tape. The probability lower bound $1-2/K$ alone can be vacuous at $K\le2$.

## A24-P. Access and pilot branches

For one-letter densities $f_i$ under the mean law $\mu$, $v_{ij}=\int\min(f_i,f_j)\,d\mu$ lies in $[0,1]$. Every CDF value is a [single-event probability](../../Statement/Pushforward.lean#L75) $\mu\{x\mid \operatorname{encode}(x)<j\}$. No enumeration of the $C$ codes is needed under this access model. [Access](../../Statement/JointAccess.lean) witnesses replies at **any** $b,Q$, even zero, since measurability of the finite encoding holds without the grid accuracy hypothesis. Choose $\lfloor 2^t x\rfloor/2^t$ at each exact probability $x$, using $t=b$ for the pilot and $t=s$ for the CDF. This also handles endpoints and atomic laws. Exact flooring does not assert computability. Given fixed dyadic approximations with absolute error at most $2^{-t-1}$, clip to $[0,1]$ and round to nearest at $t$ bits. Each stage then contributes at most half a unit of the target precision. Set the CDF endpoints explicitly. See [digit_spec](../../Statement/CountsRounding.lean).

Consider the [two modes](../../Statement/JointDecision.lean) with pilot tolerance $\delta=2^{-b}$. A reading strictly above $2\delta$ forces $v_{ij}>\delta$. Otherwise all $v_{ij}\le3\delta$ off the diagonal. Selecting a largest density on the first observation, with ties settled by the first label, bounds each error term by the corresponding overlap and gives $r\le3(M-1)\delta$. Conversely for $i\ne j$ the sum of their errors dominates the integral of the smaller sample density, hence $2r\ge v_{ij}^n$ by the product of the one-letter minima. This proves the exact zero test and shows why a small positive overlap matters.

* In the fixed mode suppose all distinct-pair overlaps vanish or at least one is $\ge 2^{-b_0}$. Use $b=b_0+2$. Then a promised positive pair yields a reading $\ge3\delta$, and vanishing overlaps yield readings $\le\delta$. Quiet implies $r=0$ and thus the Fourier score and optimized mixture vanish. The deterministic answer `some (0,1)` satisfies every comparison. In both branches `soft` is false. Only the largest overlap needs a gap.
* In the free mode use $b=\ell(4M)+n^2+s_0$ for arbitrary $s_0\ge0$. Quiet implies $r<2^{-n^2-s_0}$. The deterministic answer remains `some (0,1)`. For $2^{-s_0}\le\min(\varepsilon,1-\varepsilon)$ it gives $r\le\varepsilon$ and $r<1-\varepsilon$. The [pilot lemma](../../Statement/PilotScreen.lean) supplies this stronger fact separately. The exact `soft` parameter in `free` is the pilot's quiet predicate. On a high reading it is false, so direct accuracy is required.

To challenge the strict threshold, take two laws sharing mass $3\delta$ and otherwise supported on different symbols. Replies $2\delta$ in both orientations are admissible. The risk is $(3\delta)^n/2>0$, obtained by guessing uniformly on an entirely common sample. The free branch can legitimately give zero, missing the finite lower bound and direct relative accuracy. A promised gap of only $3\delta$ would also allow this tie. For both modes $Q\ge440M^3$ is required even on quiet inputs, while the CDF accuracy premise is required only if the pilot is active.

## A24-G. What the event certifies

Fix one experiment and one set of choices per admissible $(n,M)$ with arbitrary dependence on those two integers. Keep the whole array fixed as $\gamma$ and the growth law vary. Use one integer $L>0$ and $K=2Ln(n+1)M(M+1)$ in active cells. Precision and pilot mode may vary by cell. Choose dummy laws on inadmissible cells. Use the actual risk $r$, optimized mixture $B_*$, Fourier score $T$ and `soft` just specified. [Works](../../Statement/JointDecision.lean#L30) supplies `Certified` via `Good` and the complete `Delivered` conclusion whenever active.

The [report](../../Statement/JointLaw.lean) uses a bijection from indices onto whole tapes and preserves repeated outputs, retaining `none`. Transport the complement of the witness $v$ to the index set $D$. Uniformity makes its probability exactly $1-\#v/\#\mathrm{Tape}$. A quiet answer has one index and $D=\varnothing$. `Sound` requires a returned pair with positive denominator, `Screened`, and either the full finite and direct comparisons or the designated zero exception. In particular, an active rejection cannot be sound even when `read none` gives zero and the older numerical screen accepts zero. A completed answer can still be inaccurate. The quantified law only requires some $D$ covering all failures. No equality of $D$ with the full set of unsound answers is claimed.

For each law of size $m$ assign consecutive half-open intervals of length $1/m$ on $[0,1)$ to its indices. Extend the map constantly outside. This realizes all subset masses and makes each numerical coordinate measurable. The same uniform real can serve all cells. [JointGrid](../../Statement/JointGrid.lean) chooses the index maps from the array of laws before quantifying over the statistical parameters. The set $G$ may depend on those parameters. The asserted event is for each fixed array, with no union over possible experiments or oracles.

Let $F_{nM}$ be failure of `Sound` on the realized answer. It is contained in the inverse image of $D$. For any coupling with the correct marginals, countable subadditivity gives
$$
\Pr\left(\bigcup_{n\ge d,\ M\ge e} F_{nM}\right)
\le \frac1L\sum_{n\ge d}\left(\frac1n-\frac1{n+1}\right)
\sum_{M\ge e}\left(\frac1M-\frac1{M+1}\right)
=\frac1{Lde},\qquad d\ge1,\ e\ge2.
$$
At $d=1,e=2$ this yields a measurable all-cell success event with probability at least $1-1/(2L)$. Sending $d$ to infinity with $e=2$ gives almost sure eventual soundness uniformly in $M$. [AllCells.confidence](../../Statement/AllCells.lean) also allows outer failure probabilities. The direct comparison and completion both hold on that same event on every active cell. This reasoning uses failure of soundness itself. Equality of the event with the particular internal filter in `Work.deliver` is unnecessary.

### Tightness and sample implications

At any cell with the strong conclusion write $c_M=1-1/(M+2)-1/(4M)>0$. From the Fourier comparison and $r/(4M)$ one-sided loss,
$$
c_M r\le y\le r,\qquad
1-r\le 1-y\le 2(1-r)+r/(4M)\le(9/4)(1-r).
$$
The last inequality uses $1-r\ge1/M$. The strong conclusion also gives the full square-root bound via [margin](../../Statement/ScorePrecision.lean) and [bounds](../../Statement/AllCellsTests.lean). For a path $m$ with no admissible `soft` cell, [Samples](../../Statement/AllCellsTests.lean#L58) gives, on $G$, for $M=m(n)$ and each tolerance $\varepsilon$,
$$
\begin{aligned}
y\le c_M\varepsilon &\ \Rightarrow\ r\le\varepsilon
\ \Rightarrow\ y\le\varepsilon,\\
1-\varepsilon\le y &\ \Rightarrow\ 1-\varepsilon\le r
\ \Rightarrow\ \max(c_M(1-\varepsilon),1-9\varepsilon/4)\le y.
\end{aligned}
$$
These give inclusions for individual admissible sizes and guarantees for every later admissible size. No monotonicity is needed. They do not determine equality at every threshold. [OrderClaims](../../Statement/Execution.lean) is the separate analytical criterion using every order. The free mode with a quiet cell does not satisfy the no-exception premise merely because its particular risk happens to vanish.

For asymptotics, eventually every cell is sound almost surely. On changed cells $y=0$ and $r\le2^{-n^2}$. The error exponent of $r$ is then at least $n\log 2$ and that of $y$ is infinite. After truncation at any fixed finite cap they agree eventually on such cells. On the strong cells the fixed lower factor $c_M\ge5/8$ bounds the difference of finite exponents by $\log(8/5)/n$ and zeros coincide. This proves equality of both extended limits by arbitrary truncation. For success, the changed cells have $1-y=1\le2(1-r)$. Finally $0\le r-y\le1/(M+2)+1/(4M)+2^{-n^2}$ eventually. Both ceiling paths tend to infinity for every fixed positive rate. The all-cell event precedes the choice of rate.

| Test | Full optimized mixture against $r$ | Numerical result |
| --- | --- | --- |
| Finite | [F1](../manuscripts/mixture.md) gives $1-\sqrt{1-r}\le B_*\le r$. | Strong cells have the same bracket and $1-\sqrt{1-B_*}\le y\le1-(1-B_*)^2$. Positive quiet risk can fail the bracket. |
| Error exponent | Both liminf and limsup match $r$ on exponential and linear grids. | Both match almost surely on exponential and linear grids including exact zeros. |
| Success exponent | [W3](../manuscripts/mixture-gap.md) exhibits a possible factor-two loss on the exponential grid. Both limits vanish on the linear grid by $1-r\ge1/M$. | Both limits match true success almost surely on the exponential grid. Both are zero on the linear grid. |
| Rates | Mixture and risk have the same sets for both endpoint limits on each grid. | On both grids, all real limiting values agree with risk almost surely, simultaneously for every positive rate, including boundaries. No interval structure is assumed. |

### Cost model and exclusions

[W4](../manuscripts/fourier.md) uses one parameterized one-observation integral, two $M$-dimensional Euclidean integrals, $M$ weight coordinates, $M$ sign constraints, one normalization and two scalar parameters. Numerical estimation uses $N$ updates in the $M$ coordinates. It adds no continuous optimization variables. Use $Q\ge\max(440M^3,\lceil220M^2/\xi\rceil)$ for relative score accuracy $\xi>0$ on the strong event.

The bill excludes pilot evaluation, computing its comparisons from arbitrary real inputs, computing the requested one-observation integrals, and supplying the schedule parameters. For bounded dyadic pilot numerators charge at most $M(M-1)$ calls and $O(M^2(b+2))$ bit work for reading and comparing with integer 2. For the fixed mode supply $b=b_0+2$ also when instantiating the simultaneous resource schedule. For the free mode instantiate `pilot` with $s_0$ and extra granularity $Q-440M^3$. The bill counts selected operations. Endpoint corrections, bin subtraction, terminal minima, array addressing, terminal and power writes, conversion of tape blocks and instrumentation have no individual arithmetic counters. The reserve $HBR$ accounts for all tape bits.

For an indexed implementation, cache both endpoints and the radix block length, reuse the prepared vectors, stream tape blocks with a cursor, discard completed traces and update one materialized register. All uncharged per-entry and per-trial operations above take boundedly many scalar operations or a linear scan of the charged bit fields. Repeated multiplications for common constants and simple integer schedule calculations fit the setup and operand budgets. Standard binary arithmetic with $O(P)$-bit operands gives $O(P^2)$ work per such operation or charged arithmetic unit. Use [A21](A21_costview_01.md) for the full register and tape storage calculation. This implementation estimate depends on bounded valid replies and sharing. The Lean product inequality in `Billed` counts weighted units. It gives no semantics for machine time, allocator behavior, closure sharing or the cost of evaluating arbitrary inputs.

Let $Z=n+M+s_0+L+(Q-440M^3)+2$ for the free schedule. For the fixed schedule replace $s_0$ by $b_0+2$. The polynomial estimates are in numerical parameters. For the two grid columns hold auxiliary inputs fixed and take $Q=440M^3$, $E=\lceil e^{n\gamma}\rceil$ and $F=\lceil n\gamma\rceil\ge2$. Upper bounds are for the budgets, including preparation.

| Quantity | General active cell | Exponential | Linear |
| --- | --- | --- | --- |
| Pilot calls | $\le M(M-1)$ | $O(E^2)$ | $O_\gamma(n^2)$ |
| CDF calls | $\le 2qU+Nn(M-2)\ell(d+2)$ | $O_\gamma(n^2E^{12})$ | $O_\gamma(n^{16})$ |
| Prefix precision | $s$ bits | $O_\gamma(nE)$ | $O_\gamma(n^3)$ |
| Tape bits | $HBR$ | $O_\gamma(n^8 E^{14})$ | $O_\gamma(n^{20}\log^2 n)$ |
| Work estimate | $O(\mathrm{units}\,P^2)$ | $O_\gamma(n^3 E^{66})$ | $O_\gamma(n^{77}\log^2 n)$ |
| Memory estimate | $O((\mathrm{slots}+n(h+2)+M+U+V+N+1)P+HBR)$ | $O_\gamma(n E^{33})$ | $O_\gamma(n^{41}\log n)$ |

For example $d=O(Z^7)$, $N=O(Z^{11})$, $V=O(Z^{16})$, $P=O(Z^{22}\log Z)$ and setup is $O(Z^{33})$. On the exponential path $d=O_\gamma(n^4E^3)$ and the repeated $V$ scans give $O_\gamma(n^{11}E^{17})$ units. Setup has order at most $n^{19}E^{14}$ there. On the linear path the $nVU$ term per pair dominates. **Correction after [A27](A27_coverage_01.md), sketch.** The first estimate omitted the $+P$ in [units](../../Statement/ResourceSchedule.lean). For the exponential grid, the accumulator width is of order $n E^{22}$ from $\ell(2M^2Q^4)$ and $N^2$. This term dominates the scans in the reserved budget. The revised work estimate includes it and agrees with the revised A21 table. These are upper orders also for fixed $b_0$. A varying promise floor must be charged separately. These are per-cell costs. They do not require an enumerable table of all CDF answers, an explicit tree of every branch, a traversal of all tapes, or realization of the whole infinite coupling in finite time.

## Primary comparisons

* [Nipkow, *Verified Root-Balanced Trees*, Section 4, pp. 3–5](https://www.proof.cit.tum.de/~nipkow/pubs/aplas17.pdf#page=3) gives explicit value and time projections, addition of charges under bind and the sharing issue when eliminating the counter. This is a precedent for the accounting method. The charged operations here are specified separately.
* [Saad, Freer, Rinard and Mansinghka, Algorithm 3, lines 1–5, p. 5](https://arxiv.org/pdf/2003.03830#page=5) give the dyadic proposal and strict cumulative inversion. The cap, repeated prefix charges and propagating the failure option are additional requirements here.
* [Vákár and Ong, Section 10, Lemmas 5 and 6, p. 29](https://arxiv.org/pdf/1810.01837v2#page=29) state randomization by a uniform input and the subprobability version allowing a failed outcome. The finite index partition is elementary. No standard Borel assumption on the observation space is involved.
* [Howard, Ramdas, McAuliffe and Sekhon, Appendix A.1, equation (46) and following paragraph, p. 26](https://arxiv.org/pdf/1810.08240v10#page=26) use a union bound on allocated allowances and restrict it to a tail. Here the countable two-index calculation uses only marginal probabilities. None of these references gives the combined theorem for the current estimator. I make no priority claim.

## Independent diagnostics

Both blocks ran with `python3 -`, Python 3.14.10, exit 0. All checks use integer or rational arithmetic with zero arithmetic rounding error. They evaluate particular branches and finite sums, without enumerating all tapes.

### First and last rejection at actual parameters

I reconstructed the [A23](A23_screenaudit_01.md) binary example at $n=1,M=2,L=1,s_0=0$. The labels share one symbol of mass $1/8$ and each has a private symbol. Both the pilot and exact dyadic CDF are available. The risk is $1/16$ and the Fourier score is $(1-2^{-3/4})/8$ by convexity and symmetry at equal weights. Fourth powers place it strictly between $0.050$ and $0.051$.

For a terminal exponent pair with maximum $i$, the factor is $2J^i(J+1)^{d-i}$. All retained bins have numerator 2 after correction, with an additional $2^{s-3}$ at $(k,k)$ for the common symbol, where $k$ is the first integer with $(J+1)^k\ge2J^k$. There are $2i+1$ pairs at maximum $i$. The code independently sums geometric blocks weighted by $1$ and $2i+1$ using concatenation and shifting indices in the second block. The factor 4 in the pool includes both orientations. Its residue modulo 16 and size rule out a power of two, so all ones in the first pair row cause rejection.

All zeros select pair index 1, then terminal and increment indices 0. Both component values are equal. The register update preserves symmetry and the gain test reduces to $8(Q-k')^4\ge Q^4$ for $0\le k'\le Q$. Each stage contributes the largest admissible $k'$ divided by $Q$. Canceling $N$ in the payout gives the score tested below. For a **last-letter rejection** take $N-1$ such completed iterations. In the final iteration pick pair index 1 and terminal bin $(k,k)$ by choosing the first integer threshold of its positive interval. The increment must then be $(k,k)$ and the last letter has total $2+2^{s-3}$, allowing all $R$ attempts to fail. These visits use flattened index $k(d+2)$ in both short rows. The last rejection costs more than all-zero completion because its larger midpoint indices require more prefix additions. Both rejections fail `Sound` while their numerical zeros would pass `Screened`.

The rows report $(b,K,Q,d,s,N,H,B,R,HBR)$, the exponent, pool width, residue, tick and floored millionths, then preparation calls, preparation units before scale, scale charge, decoder, update, completed iteration, $P$ and `units`. Finally they give charges for first rejection, last rejection and all-zero completion.

```python
from functools import cache
from fractions import Fraction as F
from bisect import bisect_left
w = int.bit_length
M,n,L = 2,1,1
Q,K,b = 440*M**3,2*L*n*(n+1)*M*(M+1),w(4*M)+n*n
J = n*Q
a = w(Q)+(n+2)*w(M)+b*n
d = J*a
U = V = (d+1)**2
h = w(d+2)*M
s = w(6*n)+h+a
N = Q*Q*(M*M*Q+2*K)
H = N*4
R = w(K*H)
B = 1+n*(s+2+h)+w(J+1)*n*d+w(M)*(n+2)
tape = H*R*B
assert F(2*Q*Q,N) + F(H,2**R) < F(2,K)
@cache
def blocks(m):
    if m==1:
        return 1,1
    r = m//2
    x,y = blocks(r)
    u,v = blocks(m-r)
    z,c = J**r,(J+1)**(m-r)
    return x*c+z*u,y*c+z*(v+2*r*u)
for m in range(1,40):
    assert blocks(m)[1] == sum((2*i+1)*J**i*(J+1)**(m-1-i) for i in range(m))
k = bisect_left(range(d+1),True,key=lambda j:(J+1)**j>=2*J**j)
W = (2**s+2*(d+2)**M)*(J+1)**d
extra = 2**(s-3)
pool = 4*(2*blocks(d+1)[1]+extra*J**k*(J+1)**(d-k))
assert w(pool-1)<=B and pool>8 and pool%16==8
q = bisect_left(range(Q+1),True,key=lambda j:8*j**4>=Q**4)
tick = Q-q
score = pool*(tick-44)
den = 2*W*Q
assert score*20<den
assert 8*3**4>5**4 and 8*(1-8*F(51,1000))**4 < 1
assert 49065*den<=10**6*score<49066*den
assert F(51,1000)-F(49065,10**6)<F(1,128)
print(b,K,Q,d,s,N,H,B,R,tape)
print(k,w(pool-1),pool%16,tick,score*10**6//den)

def summands(length,idx):
    i,j = 0,length
    count = 2*length
    while j-i>1:
        a = (i+j)//2
        count += a
        if idx<a:
            j = a
        else:
            i = a
    assert i==idx
    return count
p = M+2
massOps = M*(2*(M-1)+1)
trial = 2*massOps+M*(p+6)+p*(p-1)+3*p-1+20
digit = 5+w(M*Q**2)*(trial+2)
num = digit+4+M*(1+digit)
gain = M+8+M*(num+9)+M*(num+2)
decode = n*sum(i+d+21 for i in range(M))
dispatch = 1
pair = summands(4,1)+2
row0 = summands(U,0)+2
rowk = summands(U,k*(d+2))+2
assert row0==3*U-U.bit_count()+2
draw = pair+2*row0+2
finish = draw+dispatch+decode+gain
prep = 4*U + 2*(3*U+2*V) + 4*V*U + 4*d+3+4*V+4
scale = M+s+n+n*d+5
fixed = prep + M + tape + scale
reject0 = fixed + 8+R+1+dispatch
rejectT = fixed + (N-1)*finish + pair+2*rowk+R+1+dispatch
paid = fixed + N*finish + 9
ell = w(2*M**2*Q**4)
slots = 4*(3*U+3*V+1)+4*(d+1)+2
P = 1+4*(M+2)**2*(ell*(N+1)+B)+ell*(N*(N+1)+N+1)+1
P += B+h+s+ell+w(J)+w(N)+w(R)+w(slots)+16
sigma = lambda c:c*(w(c)+2)
drawBound = sigma(4)+2*sigma(U)+h+4*(R+1)
setup = slots+8*V*U+4*(d+1)+1+s+M+2
gainBound = 100*(M+1)**4*(w(M*Q**2)+1)
units = setup+4*U+N*(drawBound+M*(d+M+20)+gainBound+1)+tape+P
assert reject0 < min(rejectT,paid) and max(paid,rejectT)<=2*units
print(4*U,prep,scale,decode,gain,finish,P,units)
print(reject0,rejectT,paid)
```

```text
5 24 3520 80960 60 175051571200 700206284800 971623 44 29934807366474137600
2441 953911 8 1426 49065
26218734084 171855504359860456989 81028 161963 23216 39328286303 1562795682148245793258267 1643487928658216116294542
201790311726334675673 7086268621680248571435 7086268621669923949228
```

### Nontrivial letter searches, ties and dependent indices

For $M=3,n=L=1$ with three identical laws on one symbol, the first selected pair and terminal bin $(0,0)$ are reached by zeros. The exponent of density one is positive. Thus the CDF is zero on that bin and each corrected code there has mass numerator 2. Both extreme accepted thresholds are possible. The next pair draw can reject on all ones since the pool is six times a common positive integer, hence divisible by three. The earlier letter probes remain charged on that failure. The first printed line gives $d$, interval length, $N,R$, preparation calls and the two pairs of probe counts and total calls.

The second check sweeps both pilot orientations through all eighth-unit perturbations. The third uses 56 synthetic index sets with repeated answer tags to check the probability calculation alone. Both `none` and a returned zero are marked bad in these synthetic cells. No experiment or statistical guarantee for the arbitrary tags is assumed. Permuting elementary outcomes by cyclic shifts preserves each marginal. Nested bad sets attain the largest marginal and disjoint ones attain their sum. Each rectangle is checked against the finite telescoping allowance.

```python
from itertools import product
from fractions import Fraction as F
from collections import Counter
w = int.bit_length
M,n,L = 3,1,1
Q,b,K = 440*M**3,w(4*M)+1,2*L*n*(n+1)*M*(M+1)
d=Q*(w(Q)+(n+2)*w(M)+b)
N=Q**2*(M*M*Q+2*K)
R=w(4*N*K)
length=d+2
left=(length+1)*length
calls=M*(M-1)*2*(d+1)**2
counts=[]
for t in [0,2*length-1]:
    lo,hi=left,left+length
    count=0
    while hi-lo>1:
        j=(lo+hi)//2
        assert left<j<left+length
        count+=1
        if t < 2*j-2*left:
            hi=j
        else:
            lo=j
    assert lo==left+t//2
    assert (lo//length**2,lo//length%length,lo%length)==(1,1,t//2)
    assert count<=w(length)*(M-2)
    counts.append((count,calls+count))
assert (1<<w(2*length-1))>2*length
assert counts[0][0]+1==counts[1][0]
print(d,length,N,R,calls,counts)

# Overlap and perturbations in units of one eighth of pilot tolerance
summary = Counter()
for j,a,c in product(range(49),range(-8,9),range(-8,9)):
    p=j+max(a,c)
    low=p<=16
    if low:
        assert j<=24
    else:
        assert j>8
    if not j or j>=32:
        assert low==(j==0)
        summary["promised"]+=1
    summary["quiet" if low else "active"]+=1
    if low and j==24:
        summary["tie"]+=1
print(dict(summary))

# Common finite uniform source, repeated outcomes, rotations and tail unions
D=2**15
L=2
cells=list(product(range(1,8),range(2,10)))
for rotate in [False,True]:
    failures={}
    offset=0
    for n,M in cells:
        K=2*L*n*(n+1)*M*(M+1)
        size=2**(12+((n+2*M)%4))
        stride=D//size
        count=(2*size)//K
        def answer(j):
            if j<count:
                return None if j%2==0 else (0,1)
            return (1,16)
        bad={j for j in range(size) if answer(j)!=(1,16)}
        assert len(bad)==count and F(count,size)<=F(2,K)
        pts={(offset+i*stride+t)%D for i in bad for t in range(stride)}
        assert F(len(pts),D)==F(count,size)
        failures[n,M]=pts
        if rotate:
            offset+=len(pts)
    for d,e in cells:
        groups=[v for (i,j),v in failures.items() if i>=d and j>=e]
        used=len(set().union(*groups))
        assert used==(sum if rotate else max)(len(v) for v in groups)
        assert F(used,D) <= (F(1,d)-F(1,8))*(F(1,e)-F(1,10))/L
    print(F(len(set().union(*failures.values())),D))
```

```text
297000 297002 15103638950400 52 1058515128012 [(18, 1058515128030), (19, 1058515128031)]
{'promised': 5202, 'quiet': 4097, 'active': 10064, 'tie': 1}
341/8192
5643/32768
```

## Verification and outcome

The links specify exact Lean types and definitions under `MinimaxTesting`. All rows were checked in source through `97fd3c26392c57fd50fde5f48baaf1380e3f7305e47581935da4fcd59d00fb0b`.

| Claim | Declaration and type | Source |
| --- | --- | --- |
| A24-C | [Work.Path.next_spec](../../Statement/PathCounter.lean#L19) | `025314a` |
| A24-C | [Work.Path.run_spec](../../Statement/PathCounter.lean#L39) | `025314a` |
| A24-C | [Work.Path.bill_spec](../../Statement/PathCharge.lean#L21) | `025314a` |
| A24-C | [Work.Path.issue_spec](../../Statement/PathCharge.lean#L28) | `025314a` |
| A24-C | [Work.Path.billed](../../Statement/PathCharge.lean#L61-L69) | `025314a` |
| A24-D | [Work.Path.constrain](../../Statement/PathDelivery.lean#L19-L27) | `025314a` |
| A24-D | [Work.Path.delivered](../../Statement/PathDelivery.lean#L50-L62) | `025314a` |
| A24-G | [Joint.report_ok](../../Statement/JointLaw.lean#L43) | `c160180` |
| A24-G | [Joint.positive_good](../../Statement/JointLaw.lean#L77) | `c160180` |
| A24-P | [Joint.high](../../Statement/JointDecision.lean#L36) | `c160180` |
| A24-P | [Joint.quiet_zero](../../Statement/JointDecision.lean#L51) | `c160180` |
| A24-P | [Joint.fixed](../../Statement/JointDecision.lean#L66) | `c160180` |
| A24-P | [Joint.free](../../Statement/JointDecision.lean#L76) | `c160180` |
| A24-G | [Joint.joint_grid](../../Statement/JointGrid.lean#L14-L34) | `c160180` |
| A24-P | [Joint.access](../../Statement/JointAccess.lean#L15-L21) | `97fd3c2` |
| Earlier components | [execution](../../Statement/Execution.lean#L164) | `33ce96d` |
| Joint target | [resolution](../../Statement/Resolution.lean#L15-L43) | `97fd3c2` |

The [Resolution](../../Statement/Resolution.lean) source SHA-256 is `2823a4c4a7748dc5de580e3097991e6650a57b5f6d56e6ac823821329fd17c83`. Its first conjunct `Components` retains all 13 conjuncts of `execution` unchanged. [Execution](../../Statement/Execution.lean) still has SHA-256 `fc423907db20fbc3218815527c76094f7f35b012d66334a0e9f59cc3de4655b2`. The remaining four assertions supply access, delivery, both decisions and joint transfer. Their combination for an experiment array is by instantiation of the grid premise from the cell results.

Use `bash scripts/verify.sh theorem Statement.Resolution MinimaxTesting.resolution` with the [pinned Lean 4.37.0-rc1 environment](../ENVIRONMENT.md). This source review launched no Lean process. The coordinator retains the transitive axiom check, both kernel replays, exit status, logs and clean repeat. They are pending in this record.

**Verdict.** No unresolved objection to T39–40 in the specified scope. The arithmetic counter, finite events and almost sure comparisons are separate statements. The external oracle, unconditional finite relative accuracy on the unrestricted quiet branch, exact equality decisions at bounded precision and certification of a compiled implementation's bit cost remain outside these claims. See [the board](../BOARD.md#research-avenues) for the remaining verification and review work.
