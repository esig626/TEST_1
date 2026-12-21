# Attempt record

[T17 board entry](../BOARD.md) published at `8f1e488`.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T17_gain_01 / T17 |
| Agent and date claimed | gain, 2026-12-21 |
| Starting revision | 2908eb5353e3589e4f0a3973918c81d9ab02ad14e96d67811a00fb01d52f16d5 |
| Exact question and method | Derive polynomially sized rational gains for the sequential optimizer using powered comparisons to avoid root evaluation. Formalize the comparison and accuracy guarantees. |
| Dependencies and their verification status | [T10](T10_coord_06.md) supporting coefficients and [T11](T11_coord_07.md) optimizer, subject to joint review. T16 uses the gain bounds conditionally. |

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T17-T | For arbitrary weights $w$, nonnegative $z$, $i$ and real $t$, the threshold condition below is equivalent to $t\le \mathrm{gain}(w,z)_i$. At $w=u(v)=(1-\eta)v+\eta/M$, $M>0$, $0<\eta\le1$, every raw gain is in $[0,M/\eta]$. | sketch | [GainTest](../../Statement/GainTest.lean) | T10 |
| T17-R | At $\eta=1/Q$, $M,Q\ge1$ integral, take the largest tick $k_i\in[0,M Q^2]$ with $k_i/Q\le\mathrm{gain}(u(w),z)_i$. Pull $k/Q$ by T10. The resulting $G$ is nonnegative for all inputs (default tick zero if none pass). For nonnegative $z$ it lies below the true pulled gain with gap at most $1/Q$ and is at most $M Q$. | sketch | [GainRound](../../Statement/GainRound.lean) | T17-T |
| T17-I | Under T17-R let $w_i=a_i/d$, $z_i=b_i/e$ with natural $a_i,b_i$ and positive integers $d,e$. The integer algorithm below returns the exact numerator of $G_i$ on denominator $M Q^2$. | sketch | [GainInteger](../../Statement/GainInteger.lean) | T17-T, T17-R |
| T17-U | With T17-I, the update and score below equal T11's step and cost at $\alpha=1/(M Q^2)$. From integer weights initially one, at step $t$ the sum of integer weights is positive and at most $M(2M^2Q^4)^t$. | sketch | [GainTransition](../../Statement/GainTransition.lean) | T17-I |
| T17-S | If $V\ge\max(2,M,Q,d,\max_i b_i)$ and each $a_i\le d$, the two powered sides for each tested $k$ are bounded by $V^{4p^2}$. The traced search returns the same result, records one test per digit and only tests $k<2^{1+\lfloor\log_2(MQ^2)\rfloor}$. | sketch | [GainSize](../../Statement/GainSize.lean) | Integer definitions from T17-I |
| T17-A | For any sequence of nonnegative rational inputs under T17-U, the accumulated fraction equals the exact mean of the $N\ge1$ stage costs. With $2M^2Q^4\le2^\ell$ both numerator and denominator fit in $\ell(N^2+N+1)+1$ bits. | sketch | [GainAverage](../../Statement/GainAverage.lean) | T17-U |
| T17-C | Given nonnegative rational vectors and a positive integer $Q$, the shared evaluation described below has polynomial work and space in $M,N$, input bits and $\log(2Q)$ outside the sampler. | sketch | Cost analysis below | T17-I, T17-U, T17-S, T17-A |

Put $p=M+2$, $x_j=w_j z_j$, $S=\sum_j x_j^p$, $H=\sum_{i\ne j}\min(z_i,z_j)/2$ and $b=z_i-tH$. For $H=0$ accept exactly $t\le0$. For $H>0$ accept exactly
$$0\le b \quad\text{and}\quad z_i^p x_i^{p(p-1)}\le b^p S^{p-1}.$$
Indeed $t\le \mathrm{gain}(w,z)_i$ compares the nonnegative $z_i(x_i/\Vert x\Vert_p)^{p-1}$ with $b$. For nonzero norm, take powers and multiply by $S^{p-1}$. If the norm vanishes then $x_i=0$ and the two powered terms vanish, so the sign check alone suffices. The upper bound uses $u_i\ge\eta/M$ and $u\cdot\mathrm{gain}(u,z)\le1$ with nonnegative summands.

The raw gain times $Q$ never exceeds the cap $M Q^2$. Thus either the cap itself passes or the tick following the maximum fails. This bounds each rounding error by $1/Q$. The pull $R_i\mapsto(1-\eta)R_i+(\eta/M)\sum_jR_j$ is order-preserving and commutes with constant shifts, so both one-sided estimates persist. For negative input coordinates only the output sign is claimed.

For rational inputs define integers
$$X_i=(M(Q-1)a_i+d)b_i,\qquad Y=\sum_{i\ne j}\min(b_i,b_j),\qquad S_X=\sum_j X_j^p.$$
Thus $X=M Q d e\,x$ with $x_j=u_j(w)z_j$ and $Y=2eH$. If $Y=0$ accept just the zero tick. Otherwise use $A_i=2Q b_i$, $B=kY$ and accept exactly
$$B\le A_i\quad\text{and}\quad A_i^p X_i^{p(p-1)}\le (A_i-B)^p S_X^{p-1}.$$
This multiplies the comparison before powering by $2Q e$ and uses homogeneity of the normal vector. The test therefore accepts precisely $k\le k_i$. Starting with 0, process the $1+\lfloor\log_2(MQ^2)\rfloor$ binary digits in decreasing order, setting each digit if the test passes. The output numerator is $C_i=M(Q-1)k_i+\sum_j k_j$. All integer definitions through `numerator` are executable. The real extension `MW.roundGain` permits the universal quantifier over simplex points in the regret proof.

Given $d=\sum_i a_i$, set $a_i'=a_i(M^2Q^4+C_i)$ and $d'=\sum_i a_i'$. This multiplies $w_i(1+\alpha G_i)$ by $d M^2Q^4$ before renormalization. The stage cost is $\sum_i a_i C_i/(d M Q^2)$. T17-R gives $0\le C_i\le M^2Q^3$, so $0<d'\le 2 d M^2Q^4$. Iterate along any sequence of represented samples, without a distributional hypothesis.

For T17-S, $M(Q-1)+1\le M Q$ implies $X_i\le V^4$. Also $Y\le V^3$, $A_i\le V^3$, $S_X\le V^{4p+1}$ and $kY\le V^7$ because every trial has $k<2 M Q^2$. The larger exponent bound after multiplication is $3p+(4p+1)(p-1)=4p^2-1$. Natural subtraction truncates when the sign check fails, which keeps the upper bound valid on those trials too.

For T17-A write $K_0=2M^2Q^4$ and let the stage fraction be $c_t/D_t$ with $D_t=d_t M Q^2$. Start at $(U_0,V_0)=(0,1)$ and apply
$$(U_{t+1},V_{t+1})=(U_t D_t+V_t c_t,V_t D_t).$$
Return $(U_N,N V_N)$. The stage denominators satisfy $D_t\le K_0^{t+1}$, so $V_N\le K_0^{N^2}$. Each stage cost is at most $M Q$, giving $U_N\le N V_N M Q$. Since $N\le K_0^N$ and $M Q\le K_0$, both integers are below $2^{\ell(N^2+N+1)+1}$.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21 from `8f1e488` | Derived a powered test before the pull in [T10](T10_coord_06.md). | `bash .lake/obj GainTest` exited 0 after removing an unnecessary final `rfl`. | Rounding and integer evaluation pending | Includes zero weighted norm and zero pair mass. |
| 2026-12-21 from `9eb03e5` | Rounded each raw gain down at spacing $1/Q$ and applied the pull. | `bash .lake/obj GainRound` exited 0 after specifying the predicate in `Nat.findGreatest` lemmas and replacing a missing division lemma. | An executable integer formula remains. | All three hypotheses of [online_risk](../../Statement/SamplingRisk.lean) on $G$ obtained. |
| 2026-12-21 from `4c73fef` | Cleared denominators, then replaced the maximum over real comparisons by a binary search using only natural arithmetic. | `bash .lake/obj GainInteger` exited 0 after specifying the rewrites on the right of the threshold equivalence. | Need bounds on integer sizes, including changing weights. | Exact rational evaluation and finite search hold even for one label. |
| 2026-12-21 from `284a23f` | Connected integer update and stage cost to the real recurrence on arbitrary sample paths. | `bash .lake/obj GainTransition` exited 0 after directing the power recurrence rewrite to the step count. | Test operand sizes and joint replay target pending. | Explicit denominator bound. |
| 2026-12-21 from `dfcd81b` | Bounded the test operands and instrumented the number and range of threshold trials. | `bash .lake/obj GainSize` exited 0 after resolving natural-power rewrites and lower-bound arithmetic. | Prepare joint replay. | Explicit search length and product bounds. |
| 2026-12-21 at `bdef00b` | Bundled T17-T/R/I/U/S at `MinimaxTesting.MW.rationalGain`. | `bash .lake/obj GainGuarantees` exited 0 with no diagnostic. | No independent replay or audit yet. | One proposition covers the stated mathematical interfaces. |
| 2026-12-21 at `9bf3ff1` | Added the companion theorem for the exact rational mean. | `bash .lake/obj GainAverage` exited 0 after narrowing three natural-number cast rewrites. | Replay and review pending. | Explicit finite bit bound on both outputs. |

## Tightness and cost

Write $r=e_n^\star$, $B$ for the full mixture converse, and $y$ for the clipped estimate in [T16](../../Statement/SamplingRisk.lean). T17-R supplies the three hypotheses on $G$ for the [T11 optimizer](../../Statement/OnlineOptimizer.lean). All claims about $y$ below are conditional on the remaining T16 hypotheses and the successful event. For asymptotic comparisons assume success eventually along each path being considered. The optimizer can fail on individual executions. T17 gives no unconditional identification or sample-size criterion by itself.

| Test | Full mixture compared with $r$ | Conditional consequence with T17 rounding |
| --- | --- | --- |
| Finite comparison for any admissible $n,M$ | [F1](F1_formal_01.md) gives $1-\sqrt{1-r}\le B\le r$. | On the good event $1-\sqrt{1-r}\le y\le r$, so $B/2\le y\le2B$. |
| Error exponent | Both lower and upper limits agree with $r$ on the exponential and on the linear grid, by $r/2\le B\le r$. | The same holds separately on both grids since $r/2\le y\le r$. Zeros match. |
| Success exponent | The mixture can lose a factor of two on exponential paths by [I3](I3_formal_02.md). Both limits are zero on linear paths since $1-r\ge1/M$. | Both lower and upper limits agree with those of $1-r$ on both grids by $1-r\le1-y\le3(1-r)$. |
| Rate sets | The two endpoint sets and their boundary memberships agree with $r$ on both grids by F1. | When the eventual guarantee holds for every positive $\gamma$, the two endpoint sets and all boundary memberships coincide with those for $r$ on the exponential grid and separately on the linear grid. No interval hypothesis is used. |

### T17-C arithmetic model

Charge $N$ fresh vector calls separately. Take $L$ to bound the binary length of each full rational vector, including all denominators, and the encoded parameters. If coordinates have distinct positive denominators, clear them by their product. This uses $O(M)$ exact multiplications and divisions and gives $e,b_i$ with $O(L)$ bits. T17-I assumes exact values after this operation. It gives no stability estimate for perturbing these vectors. T12–16 handle the choice of the finite input.

Write $h=1+\lfloor\log_2(M Q^2)\rfloor$ and $\ell=1+\lceil\log_2(2M^2Q^4)\rceil$. By T17-U the running integer weights need $O((N+1)\ell)$ bits each. Take $V$ as in T17-S at each step, so $\log V=O(L+N\ell)$ for $N\ge1$. Precompute $Y$ using the $M(M-1)$ ordered off-diagonal entries. Cache $X_i^p$, $S_X^{p-1}$ and each $A_i^p (X_i^p)^{p-1}$. Per tested digit the remaining powered product needs $O(\log(2p))$ operations by binary powering, stopping at the required exponent. T17-S bounds the products by $V^{4p^2}$. The individual factors and intermediate powers fit the same bound because their bases are nonnegative integers with the separate bounds above. The $M$ searches take exactly $M h$ trials. Cache their results and sum the ticks once for all $C_i$. Store the current and next state as arrays. These costs concern a computation sharing common terms. Evaluating the recursive functions from scratch at each index can duplicate work.

For an exact total, add the $N$ stage fractions using the product of the denominators $d_t M Q^2$, then divide by $N$. The denominator takes $O(N^2\ell)$ bits, and the unreduced sum numerator is bounded by the denominator times $N M Q$. The final division introduces at most $O(\log(2N))$ additional bits. Thus put
$$W=p^2(L+N\ell)+N^2\ell.$$
One integer uses $O(W)$ bits. Including reading each sample and elementary parameter setup, an upper bound with schoolbook integer arithmetic is
$$O\big(N(L+M^2+M h\log(2p))W^2\big)\quad\text{bit operations},\qquad O(L+M W)\quad\text{bits of memory}.$$
The asymptotic cost and shared evaluation order are analytic estimates. Lean covers the identities, trial count, and size inequalities listed above. No claim about the runtime of compiled Lean code is used.

### Scaling

For rational $0<\xi<1$ take $Q=440 M^3$ and
$$N=\max\big(M Q^3\max(1,\lceil\log_2 M\rceil),\lceil2Q^2/\xi\rceil\big).$$
The [T11](T11_coord_07.md) horizon condition and failure budget follow since $N/(M Q^3)\ge\log M$ and $2Q^2/N\le\xi$. For the first ceiling one can use the bit length of $M-1$ when $M\ge2$. This choice meets T16's rounding condition. For fixed $\gamma>0$ and large $n$, write
$$N_R=R^{10}\log(2R)+R^6/\xi,\qquad
W_R=(R+2)^2(L+N_R\log(2R))+N_R^2\log(2R).$$

| Quantity | General $M$ at the displayed $Q$ | $M_n=\lceil\exp(n\gamma)\rceil$, $R=\exp(n\gamma)$ | $M_n=\lceil n\gamma\rceil$, $R=n\gamma$ |
| --- | --- | --- | --- |
| Arithmetic terms with sharing | $O(N(L+M^2))$ | $O(N_R(L+R^2))$ | $O(N_R(L+R^2))$ |
| Sampler calls | $N$ | $O(N_R)$ | $O(N_R)$ |
| Optimizer variables and constraints | $M$ weights, one simplex | $O(R)$ | $O(R)$ |
| Bit work outside sampler | $O(N(L+M^2)W^2)$ | $O(N_R(L+R^2)W_R^2)$ | $O(N_R(L+R^2)W_R^2)$ |
| Bits stored outside sampler | $O(L+M W)$ | $O(L+R W_R)$ | $O(L+R W_R)$ |

The [sampler budget](../../Statement/SamplingScale.lean#L41) uses a different sufficient horizon $N=M^2 Q^3+2K Q^2$, with $K$ a positive integer and failure bound $1/K$. For that choice, replace $N_R$ in the table and in $W_R$ by $R^{11}+K R^6$ in both columns. All T17 mathematical assertions hold for either choice of horizon.

The gain and update require zero individual-observation integrals after the sampler supplies its vector. The number and cost of integrals needed to supply the vectors, their encoding length and any sampler failure probability must be added separately. At polynomial $L,1/\xi$ this optimizer bound is exponential in $n$ on the first grid and polynomial on the second. This is a numerical step in the [Fourier computation](T4_construct_03.md), with no independent claim to a bounded analytical formula.

## Independent audit

Pending independent derivation, challenge and source comparison. Suggested checks include the sign condition before subtraction, $H=0$, zero weighted norm with $H>0$, $M=1$, $Q=1$, all-zero and single-coordinate samples, the binary endpoint, and the distinction between sharing arithmetic and repeatedly unfolding a recursion. No numerical evidence is required for the identities.

## Formal verification

Use the [pinned environment](../ENVIRONMENT.md) with Lean 4.37.0-rc1. Direct compilation used `bash .lake/obj MODULE` with the final component of each module in order. Each listed development check exited 0. The official commands for the two replay targets are

```sh
bash scripts/verify.sh theorem Statement.GainGuarantees MinimaxTesting.MW.rationalGain
bash scripts/verify.sh theorem Statement.GainAverage MinimaxTesting.MW.averageGain
```

| Claim | Exact Lean type and declaration | Source revision and module | Verification |
| --- | --- | --- | --- |
| T17-T | [Power.gain_test](../../Statement/GainTest.lean#L53), [MW.raw_bounds](../../Statement/GainTest.lean#L81) | `9eb03e5` Statement.GainTest | Joint replay pending |
| T17-R | [MW.roundGain_nonneg](../../Statement/GainRound.lean#L52), [MW.roundGain_bounds](../../Statement/GainRound.lean#L58), [MW.roundGain_le](../../Statement/GainRound.lean#L67), [MW.roundGain_error](../../Statement/GainRound.lean#L72) | `4c73fef` Statement.GainRound | Joint replay pending |
| T17-I | [MW.GainInt.accepts_iff](../../Statement/GainInteger.lean#L58), [ticks_eq](../../Statement/GainInteger.lean#L137), [numerator_eq](../../Statement/GainInteger.lean#L148) | `284a23f` Statement.GainInteger | Joint replay pending |
| T17-U | [MW.GainInt.transition](../../Statement/GainTransition.lean#L35), [trajectory](../../Statement/GainTransition.lean#L94) | `dfcd81b` Statement.GainTransition | Joint replay pending |
| T17-S | [MW.GainInt.sizes](../../Statement/GainSize.lean#L82), [traced_spec](../../Statement/GainSize.lean#L108) | `8287f10` Statement.GainSize | Joint replay pending |
| T17-T/R/I/U/S | [MinimaxTesting.MW.rationalGain](../../Statement/GainGuarantees.lean#L63) of type [MinimaxTesting.MW.GainGuarantees](../../Statement/GainGuarantees.lean#L11) | `bdef00b` Statement.GainGuarantees | Axiom audit, both kernels, logs, exit status and independent review pending |
| T17-A | [MinimaxTesting.MW.averageGain](../../Statement/GainAverage.lean#L128) of type [MinimaxTesting.MW.AverageGuarantees](../../Statement/GainAverage.lean#L116) | `9bf3ff1` Statement.GainAverage | Axiom audit, both kernels, logs, exit status and independent review pending |

## Outcome

All claims remain sketches. The comparison, integer gains and state update can be used by [T16](T16_coord_11.md). The next actions are to include both propositions in the sampler replay, audit the shared arithmetic estimate independently and account for production of the rational samples. The [board](../BOARD.md) tracks those separate tasks.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
