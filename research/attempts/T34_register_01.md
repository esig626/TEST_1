# Attempt record

[T34 board entry](../BOARD.md) · [Joint target](../../Statement/Registers.lean#L32)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T34_register_01 / T34 |
| Agent and date claimed | register, 2026-12-21 |
| Starting revision | 4d845d37bea5359527188b4085934356b82217c4031d1a4045a7d33c13df9af3 |
| Exact question and method | Bound all intermediate integer registers of Work.advance and count the gain evaluation operations or calls on the actual finite path. |
| Dependencies and their verification status | T33 WorkState, T17 GainGuarantees. Local module checks complete. Independent arithmetic review recorded. Joint replay pending. |

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T34-R | For any $M,Q\ge1$, any sequence of natural vectors, and every completed prefix of length $t\ge0$, the register from [Work.init](../../Statement/WorkState.lean#L18) and [Work.advance](../../Statement/WorkState.lean#L20) satisfies the five inequalities in [Safe](../../Statement/RegisterBounds.lean#L16). | sketch | Induction on completed advances. | T17-U, T33 |
| T34-C | For all natural $M,Q$, arbitrary registers and vectors, [Count.step](../../Statement/RegisterCost.lean#L133) returns exactly `advance` and an arithmetic charge $s(M,Q)\le100(M+1)^4(h+1)$, with $h=1+\operatorname{log2}(M Q^2)$ using natural floor log. | sketch | Repeated evaluations and digit trials counted below. | T17-I, T33 |
| T34-P | For any tape and any draw function into an option and a query count, $M,Q\ge1$, $N\ge0$, arbitrary mapping to natural vectors, [run](../../Statement/RegisterLoop.lean#L18) preserves both components of [loop](../../Statement/WorkLoop.lean#L12). With $t\le N$ completed steps, the charge is $t s(M,Q)$ and the last register satisfies Safe. The result is that register exactly if $t=N$, otherwise failure. Every successful feed loop ends with positive denominator. | sketch | Induction, including the failed first draw. | T34-R,C |
| T34-S | Under T34-R, let $K=2M^2Q^4\le2^L$, $V\ge 2^{L(t+1)}$ and $b_i\le V$. Then [AdvanceSpace](../../Statement/RegisterSpace.lean#L60) holds. For any code order and draw and $t<N$, the choice $V=2^H$ below suffices for Work.vector. | sketch | [TrialSpace](../../Statement/RegisterTrials.lean#L17), [SearchSpace](../../Statement/RegisterTrials.lean#L92), [Stored](../../Statement/RegisterSpace.lean#L14), [uniform](../../Statement/Registers.lean#L12). | T17-S, T34-R |
| T34-B | The eager arithmetic schedule below has polynomial bit work and streaming storage in $M,N,h,n,d,L,A,B$, given the vector entries. | sketch | Bit model and scaling below. | T34-C,P,S |

Write $a$ for the integer weight vector, $m=\sum_i a_i$ for its sum, and $U,W$ for the register numerator and denominator. T34-R gives
$$0<m\le M K^t,\qquad 0<W\le K^{t(t+1)/2},\qquad U\le t M Q W.$$
Normalize $a$ by $m$ in the proof and use the fresh vector with denominator one. [T17-U](T17_gain_01.md) then bounds each gain numerator $C_i$ by $M^2Q^3$ and the new total weight by $mK$. With $D=m M Q^2$ and $c=\sum_i a_i C_i$, this gives $c\le M Q D$ and $D\le K^{t+1}$. The recurrence $(U,W)\mapsto(UD+Wc,WD)$ yields the triangular exponent, with no reduction of fractions. No positivity of any input coordinate is needed.

For T34-P, a failed draw adds its own query count, leaves the last register available in the trace, and triggers zero advances. For any successful draw the remaining proof starts with the new safe register and the remaining tape. Thus the theorem applies to every truncation of a fixed tape. Taking the draw to be `Work.raw` and the vector map to be `Work.vector` gives the loop in [program](../../Statement/WorkProgram.lean#L16).

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21 at `f4c85b9` | Bound a single transition, then all completed prefixes. | RegisterBounds compiled. | Final states alone do not count repeated operations. | T34-R |
| 2026-12-21 at `438d4b0` | Instrument arithmetic through the search and register update. | RegisterCost compiled. | Unfolding the coordinate inside a decidable conjunction blocked rewriting. Keep it folded until the Boolean equivalence is applied. | T34-C |
| 2026-12-21 at `7402e7c` | Thread the counted update through arbitrary tapes. | RegisterLoop compiled. | Simplifying a dependent conditional before splitting the draw failed. Rewrite the recursive equations first. | T34-P |
| 2026-12-21 at `0420859` and `1f24cdb` | Bound partial powers and sums, vector entries and both register products. | RegisterTrials and RegisterSpace compiled. | A product bound by itself gives no control when one factor vanishes. Bound each power separately. | T34-S |
| 2026-12-21 at `764983a` | Uniform base from input widths and joint target. | Registers compiled after specifying the exponents in the power rewrites. | Full replay pending. | T34-R,C,P,S |

## Arithmetic and storage

The model counts integer arithmetic for `advance` given materialized input and weight arrays. No additional calls to individual observation integrals are needed. Preparation of the draw, sampling, decoding into $b$, normalization of the final answer, random tapes and oracle reply costs are separate. [T33](T33_coord_20.md) covers the enclosing program. The schedule is a mathematical evaluation of the same function. The compiler's runtime and allocation policy are outside the claim.

Charge one operation each for addition, natural subtraction, multiplication, minimum, comparison, Boolean conjunction, selection of the threshold's Boolean output, an integer shift, and integer floor log base two. Array reads and writes, loop indexing and control flow are outside this arithmetic counter. In particular, after testing a threshold, branching to the next lower search state in [seek](../../Statement/RegisterCost.lean#L84) carries no further charge. The eager predicate constructs both alternatives and charges a selection for its output. To compute $x^r$, multiply an accumulator starting at one by the stored base $r$ times. To sum, start at zero and charge one addition per term. Shift one to get a binary place value.

Put $p=M+2$. The test computes the pair sum twice, even when zero. One pair sum costs $M(2(M-1)+1)$. The power sum costs $M(p+6)$ including the five operations per coordinate and the addition. Individual exponents for the two powered sides add $p(p-1)+2p+(p-1)$ more multiplications. The remaining twenty operations include exponent setup, scaling, sign and product comparisons, natural subtraction, the two products, zero tests and Boolean logic. For $M\ge1$ this gives the following per-step counts.

| Computation | Arithmetic operations |
| --- | --- |
| Trial | $q=6M^2+12M+27$ |
| Tick with $h$ trials | $r=h(q+2)+5$ |
| One gain numerator | $z=r+M(r+1)+4$ |
| One advance | $s=M+4+M(z+9)+M(z+2)+4$ |

In particular the weight update and score together make $2M$ calls for a numerator. Each of these makes $M+1$ tick calls. No cache for ticks or pair sums is assumed. The faster shared schedule in [T17-C](T17_gain_01.md) uses explicit reuse. Here $s=O(M^4 h)$.

Let $2^A\ge J+1$, $2^B\ge M$ and $K\le2^L$. For any $N\ge1$, put
$$H=\max(LN,A n d+B n),\qquad V=2^H,\qquad w_t=1+L(t(t+1)/2+t+1).$$
A single decoded component is at most $M(J+1)^d$, so every entry $b_i\le M^n(J+1)^{nd}\le V$. At $t<N$, $m\le2^{L(t+1)}\le V$. Every visited trial has $k<2^h\le V^4$. Its coordinate inputs are at most $V^4$, pair sums at most $V^3$, scaled threshold at most $V^7$ and power sums at most $V^{4p+1}$. Both final powered sides and all their partial power factors are at most $V^{4p^2}$. The exponents fit as well since $p\le2V$ and $p(p-1)\le4V^2$.

The sum of any subset of ticks is bounded by $M^2Q^3$, and the new weights and partial score sums are bounded by $2^{L(t+2)}$. The stored $U,W,tW$ each fit in $w_t$ bits. The products $UD,Wc,WD$ fit in $w_{t+1}$ bits. Thus use
$$F=\max(w_N,1+4p^2 H)$$
bits per integer throughout the optimizer arithmetic. All smaller additive components fit by nonnegativity. Intermediate multiplications preceding a possibly zero factor use the separate coordinate, scaling and power bounds. With schoolbook arithmetic, $O(N M^4 h F^2)$ bit work suffices. The streamed schedule holds the input and successive weight arrays plus scalar accumulators in $O(MF)$ bits, overwriting the current search state per digit. Bookkeeping and traversal of integer ranges also fit these orders. The bit work and storage interpretation is analytical. Lean verifies the schedule's arithmetic counter, equalities and bounds in the joint target.

## Tightness and scaling

The counted evaluator preserves the original finite output, including failures and the query count. It adds zero approximation error and no optimization variables beyond the $M$ weights. The single-observation access and precision assumptions for supplying the vectors are unchanged. T34 alone gives no statistical guarantee. The implications below for the estimated lower bound $y$ assume the successful event of [T16](T16_coord_11.md) and [T27](T27_coord_17.md), eventually on the paths under consideration for asymptotic tests. Write $r_*=e_n^\star$ and $B_*$ for the full mixture.

| Test | Full mixture compared with $r_*$ | Estimated bound on that event |
| --- | --- | --- |
| Finite | [F1](F1_formal_01.md) gives $1-\sqrt{1-r_*}\le B_*\le r_*$. | The event gives the same bracket for $y$, so $B_*/2\le y\le2 B_*$. |
| Error exponent | Both lower and upper limits agree with $r_*$ on each grid. | Same on exponential and linear grids by $r_*/2\le y\le r_*$, including zeros. |
| Success exponent | Possible factor two loss on exponential paths [I3](I3_formal_02.md). Both limits are zero on linear paths. | Both lower and upper limits agree with the target on exponential and linear paths by $1-r_*\le1-y\le3(1-r_*)$. |
| Endpoint sets | Both sets and boundary memberships agree with $r_*$ on each grid. | Same separately under each growth law if the event holds eventually at every positive rate. |

For [granularity](../../Statement/SamplingBudget.lean#L13) $Q=440 M^3$ and [steps](../../Statement/SamplingScale.lean#L41) $N=M^2 Q^3+2C Q^2$ with integer confidence parameter $C\ge1$, put $N_R=R^{11}+C R^6$ and
$$F_R=(R+2)^2(N_R\log(2R)+A\,n\,d+n\log(2R))+N_R^2\log(2R).$$
Use the smallest admissible integer widths. All entries below are upper orders for the optimizer after vector supply.

| Quantity | General $M,Q,N$ | Exponential grid, $R=\exp(n\gamma)$ | Linear grid, $R=n\gamma$ |
| --- | --- | --- | --- |
| Extra observation integrals | 0 | 0 | 0 |
| Weights, one simplex | $M$ | $O(R)$ | $O(R)$ |
| Arithmetic operations | $O(N M^4 h)$ | $O(N_R R^4 \log(2R))$ | $O(N_R R^4 \log(2R))$ |
| Bit work | $O(N M^4 h F^2)$ | $O(N_R R^4 \log(2R) F_R^2)$ | $O(N_R R^4 \log(2R) F_R^2)$ |
| Working bits | $O(MF)$ | $O(R F_R)$ | $O(R F_R)$ |

At polynomial $C,A,d$ in $n,M$, the displayed work budget is exponential in $n$ on the first grid and polynomial on the second. There is no lower bound against faster evaluations here.

## Independent audit

[A20](A20_runtime_02.md) reviewed the arithmetic and tape conventions through `764983a` with no outstanding objection. The explicit distinction between search branching and Boolean output selection addresses its counting question. See the independent record for the scope and verdict. The formal replay and any subsequent review remain pending.

## Formal verification

All six direct checks used the pinned Lean 4.37.0-rc1 and `bash .lake/obj MODULE` from the repository root, with each final module component below. Each final direct command exited 0 without diagnostics. The exact Lean types are linked in the source. The namespace is `MinimaxTesting.Work.Register`.

| Claim | Module and exact declaration | Revision | Independent verification |
| --- | --- | --- | --- |
| T34-R | Statement.RegisterBounds [safe_steps](../../Statement/RegisterBounds.lean#L101) | `f4c85b9` | Joint target pending |
| T34-R | Statement.RegisterBounds [safe_advance](../../Statement/RegisterBounds.lean#L76) | `f4c85b9` | Joint target pending |
| T34-C | Statement.RegisterCost [Count.step_spec](../../Statement/RegisterCost.lean#L147) | `438d4b0` | Joint target pending |
| T34-C | Statement.RegisterCost [Count.stepOps_le](../../Statement/RegisterCost.lean#L157) | `438d4b0` | Joint target pending |
| T34-P | Statement.RegisterLoop [tape_spec](../../Statement/RegisterLoop.lean#L58) | `7402e7c` | Joint target pending |
| T34-P | Statement.RegisterLoop [loop_positive](../../Statement/RegisterLoop.lean#L84) | `7402e7c` | Joint target pending |
| T34-S | Statement.RegisterTrials [search_space](../../Statement/RegisterTrials.lean#L98) | `0420859` | Joint target pending |
| T34-S | Statement.RegisterSpace [stored](../../Statement/RegisterSpace.lean#L32) | `1f24cdb` | Joint target pending |
| T34-S | Statement.RegisterSpace [space](../../Statement/RegisterSpace.lean#L77) | `1f24cdb` | Joint target pending |
| T34-S | Statement.RegisterSpace [vector_le](../../Statement/RegisterSpace.lean#L118) | `1f24cdb` | Joint target pending |
| T34-S | Statement.Registers [uniform](../../Statement/Registers.lean#L12) | `764983a` | Joint target pending |
| T34-R,C,P,S | Statement.Registers [guarantees](../../Statement/Registers.lean#L66) of type [Guarantees](../../Statement/Registers.lean#L32) | `764983a` | Transitive axiom list, both kernels, exit status and log pending |

The reproduction command for the joint target is

```sh
bash scripts/verify.sh theorem Statement.Registers MinimaxTesting.Work.Register.guarantees
```

## Outcome

The register and counted advance are ready for the [T33](T33_coord_20.md) joint computation. These remain sketches until verification and validation. The next tasks are a combined replay and separate accounting for preparing the inputs, decoding, sampling and final normalization. No compiler-level performance guarantee or unrestricted impossibility conclusion follows.

## Classification replay on 2026-12-21

**Proved within the scope of `Work.Register.Guarantees` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
