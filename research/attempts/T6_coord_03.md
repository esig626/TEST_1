# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T6_coord_03 / T6 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 121e6646d7a0307eaa2b737c5131c32189081ccd1d0367dab36ce088fd45e124 |
| Exact question and method | Obtain a priori uniform error and exact call count for truncating the single-observation moment formula. Specify grid and precision losses. |
| Dependencies and their verification status | X1 validated by both kernels. T3 cost open. |

## Claims and dependencies

| Claim | Statement under the frozen assumptions | Label | Declaration and revision |
| --- | --- | --- | --- |
| T6-R | For integer $p>0$, $z\in[0,1]$, $\eta\ge0$ and $k\eta^p\ge p$, the error in the kth root polynomial is in $[0,\eta]$. | sketch | [rootPoly_error](../../Statement/FiniteMoments.lean#L33) with rootPoly_bounds, `1684381` |
| T6-M | The individual-observation polynomial evaluated at $p=M+2$ approximates the weighted score from below to $(M+1)^n\eta$ under the average law. | sketch | [momentValue_error](../../Statement/GridMoments.lean#L23), `1684381`, C1 mean law |
| T6-P | Clipped moment errors at most $\rho$ induce at most $Cn\rho$ error before scaling, where C sums absolute coefficients. | sketch | [evaluate_error](../../Statement/MomentPrecision.lean#L38), `da825b0` |
| T6-F | For $N>M$ the absolute error of the finite formula is at most $M/(N-M)+(M+1)^n(\eta+Cn\rho)$. Every positive target has finite parameters. With a distinct pair of overlap at least $2^{-b}$, take target $2^{-(a+bn)}$, $2^a\ge32M+8$. The lower endpoint then passes P1. | proved | [finite_error, finite_budget and finite_stop](../../Statement/FiniteEvaluation.lean#L64), `2f88be0`, T7 and C1 |
| T6-S | The raw degree-D expansion has $\sum_{j=0}^D M^j$ slots with one scalar integral per slot. | proved | [momentSlots_card](../../Statement/FiniteMoments.lean#L92), `1684381`. Repeated permutations, zero coefficients and the known constant count as slots. |
| T6-C | The rational implementation below has explicit finite resource bounds. | sketch | Cost analysis only, no machine-checked runtime claim |

## Derivation and attempt history

On 2026-12-21, start from the two limits of T3. Infinite terms and an unspecified rate of convergence prevent a finite implementation. With the mean law $\mu=M^{-1}\sum_iR_i$, densities are bounded by M almost everywhere. Thus cap at $M+1$, divide by $M+1$, and undo the scaling by $A=(M+1)^n$. This eliminates the outer limit. Write $g_i=\min(f_i,M+1)/(M+1)$ with $f_i=dR_i/d\mu$.

Start at $P_0=0$ and put $P_{k+1}(z)=P_k(z)+(z-P_k(z)^p)/p$. The residual decreases since $0\le P_k\le P_{k+1}\le z^{1/p}$. Summing the increments gives $k(z-P_k^p)\le pP_k$. Superadditivity of the pth power on nonnegative reals yields $(z^{1/p}-P_k)^p\le z-P_k^p$. Thus the stopping rule is uniform. Integration transfers it under the product probability **in the proof only**. For computation, set $D=\deg P_k$ and read the following single-letter quantities for $0\le j\le D$ and $c\in\{1,\ldots,M\}^j$,

$$m_{jc}=\int\prod_{l=1}^j g_{c_l}(x)^p\,d\mu(x).$$

For clipped estimates $v_{jc}$ of these in $[0,1]$ use

$$z=1-A\min_{w\in\mathcal G_N}\sum_{j=0}^D [X^j]P_k\sum_c\left(\prod_l w_{c_l}^p\right) v_{jc}^n.$$

The [grid](T7_construct_05.md) normalizes each integer vector in $[0,N]^M$, using the uniform weight for all zeros. For fixed j the nonnegative weight products sum to $(\sum_iw_i^p)^j\le1$. The power perturbation is at most $n\rho$, so the entire weighted sum incurs at most $Cn\rho$ even with adversarial errors. Uniform bounds pass through the finite minimum. Add the T7 loss. The two exact grid and truncation errors have opposite signs, so A5's sharper estimate is possible, though the implemented guarantee uses the sum. No numerical experiments are used to infer claims.

## Precision, work and memory

Assume one-letter scalar integration with a requested dyadic error, the mean law and its density vector accessible inside the integrand. Computing these integrals from a representation of the measures is charged separately. The positive branch needs a certified dyadic lower bound on one pair overlap, obtainable by the search in [C1](C1_cert_01.md). At zero it needs a zero decision, which [I4](I4_precision_01.md) investigates. A zero flag followed by a search suffices. There is no bound on b in n and M alone.

Choose $\tau=2^{-(a+bn)}$, $a=\lceil\log_2(32M+8)\rceil$. The following rational choices realize the proof of finite_budget.

* Take $N=M+1+\lceil2M/\tau\rceil$, $\eta=\tau/(4A)$, $k=\lceil p/\eta^p\rceil$. Then $M/(N-M)\le\tau/2$.
* Put $h=(p^k-1)/(p-1)$ and $D=p^{k-1}$. Since $p\ge4$, after degree one each recurrence multiplies the degree by p. Coefficients have denominator dividing $p^h$ by $h_{j+1}=ph_j+1$. The coefficient norm satisfies $1+C_{j+1}\le3(1+C_j)^p$, whence $1+C_k\le3^h$.
* Take $P=\lceil\log_2((n+1)3^h/\eta)\rceil$. Request a dyadic reply on the $2^{-(P+1)}$ grid within $2^{-(P+1)}$ of the integral, with $O(P+1)$ bits. Charge the cost of conversion from longer representations to the oracle. Round to the closest multiple of $2^{-P}$, clipping to the unit interval. Then $\rho=2^{-P}$ suffices. Ceiling logarithms can use integer comparison.

Let $L=\sum_{j=0}^D M^j$ and $G=(N+1)^M$. Stream all G counts, retaining one minimum and storing L dyadic answers, independent of the weights. For a count vector of positive sum s, a common denominator of its objective divides $p^h s^{pD}2^{Pn}$. For uniform weights take $s=M$. Thus a conservative operand length including cross multiplication for comparison is

$$B=O(1+ h\log(3p)+pD\log(2MN)+nP+n\log(M+1)+\log(GL)+\log(k+1)).$$

The sum of the absolute terms is at most $A3^h$. Coefficients can be prepared by naive convolution, clearing denominators at each step. Partial powers up to p also fit this order of bits. Generate individual powers by successive multiplication, including common-denominator padding. This gives an upper estimate $O((kp(D+1)^2+GL(M+pD+n+B))B^2)$ bit operations outside the L integrals and overlap search, with $O((L+D+M+1)B)$ bits of storage. The additive B inside the parenthesis permits repeated comparisons for the bit budgets. Generating one integrand takes $O(j\log M)$ index bits plus p and M, and evaluation uses $O(1+jp)$ real operations on supplied densities before charging integration. No cost is hidden in the minimum. Compilation and replay times are independent of these numerical cost estimates.

For fixed $\gamma>0$ put $m=\lceil e^{n\gamma}\rceil$ or $m=\lceil n\gamma\rceil$, respectively. In all displayed bounds substitute M=m and $p=m+2$. More explicitly, with $H=n(b+\log(m+1))$, $\log N=O(H)$, $\log G=O(mH)$, $\log k=\Theta(mH)$, $\log D=(k-1)\log p$, and $\log L=\Theta(D\log m)$. Thus $\log k=\Theta(e^{n\gamma}n(b+n))$ on the exponential path and $\Theta(n^2(b+\log n))$ on the linear path. Even for fixed b the construction misses the practical and analytical targets. The bounded Fourier formula and sampling investigations remain separate. The alternative polynomial in [A5](A5_oracle_01.md) could reduce one growth order without yielding polynomial work.

## Four tests and review

For $r=e_n^\star$ and $S=1-r$, the exact full mixture B meets $1-\sqrt S\le B\le r$. It preserves error exponents and both endpoint sets under both grids, but [I3](I3_formal_02.md) shows a possible success exponent loss on exponential paths. For certified radius δ from T6-F return $y=\max(0,z-\delta)$ after the C1 stop, with zero on the certified zero branch. P1 gives $1-\sqrt S\le y\le r$ and $S\le1-y\le3S$. Together with F1 this also places y between $1-\sqrt{1-B}$ and $1-(1-B)^2$. The P1 transfer includes equality of both lower and upper error and success exponents with the frozen quantities, zeros allowed, and both endpoint sets including every boundary for both grids. These are implications of pending replay targets. The T6 claim supplies enclosures from certified answers. It supplies no computability assumption on arbitrary measures by itself.

[A5](A5_oracle_01.md) reconstructs the inequalities and reports no objection to the stated scope. The implementation cost sketch still requires A6 review. [Exact replay target](../../Statement/Certified.lean#L13) at `119f6cb`, using the [pinned environment](../ENVIRONMENT.md). Direct development elaboration passed. Official transitive audit and replay pending with `bash scripts/verify.sh theorem Statement.Certified MinimaxTesting.Experiment.certified`. The finite slot and radius claims are part of the target. The degree growth, bit operation bounds and cheaper approximant remain sketches even after this replay.

## Joint verification on 2026-12-21

**Proved** within the [exact type](../../Statement/Certified.lean#L13-L86) of `MinimaxTesting.Experiment.certified` at `18ee791` with source `119f6cb`. The exact slot count, the full radius estimate, existence of finite budgets, and the stated stop. The degree and bit-cost bounds remain sketches. The intermediate lemmas used by this target were replayed transitively.

`bash scripts/verify.sh theorem Statement.Certified MinimaxTesting.Experiment.certified` passed on the [pinned toolchain](../ENVIRONMENT.md). The [log](../logs/certified-18ee791.log) records only `propext`, `Classical.choice` and `Quot.sound`, acceptance by the Lean kernel, Lean4Lean replay of 53,564 declarations and exit 0. Review by [A5](A5_oracle_01.md) and for the cost discussion [A6](A6_exact_01.md). This supersedes the pending status above for this scope. The clean validation and manuscript are tracked on the board.
