# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T24_coord_15 / T24 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 9e99e59900c46a9bd956fecd2a51be6fc34bcabd3cbd3fb8a4ffb5e916dfe228 |
| Exact question and method | Construct explicit finite laws for the capped estimator including a failure atom. Connect each complete terminal law to a joint confidence theorem. |
| Dependencies and their verification status | T21 finite survival and T23 coupling. No independence across cells required. |

## Claims and history

**T24, sketch.** For every positive-scale cell of T21 and $L>0$, there are finite probability weights and optional real reports. Every payoff on the reported sums extended by zero at the failure symbol has expectation given by the capped terminal recursion. Failures together with inaccurate reports have weight at most $2/K$ and all remaining corrected scores satisfy Approved. The inactive branch with all pairwise letter overlaps zero uses a single outcome of score zero and an empty bad set.

At `790d112` [Discrete](../../Statement/OutputLaw.lean) represents arbitrary nonnegative finite mass, allowing total mass below one. Dependent sums implement mixtures and bind. At `3e90251` [discrete_draw](../../Statement/OutputDraw.lean) implements the capped recursion with those operations. At `b07014c` [terminal_discrete, terminal_event and terminal_bound](../../Statement/OutputRun.lean) identify event payoffs with T21 and bound the total by one. At `56cf207` [report and report_bad](../../Statement/OutputReport.lean) add the missing mass as a separate failure outcome. [cell and silent](../../Statement/OutputCell.lean) give the two cases. This avoids renormalizing after rejection. The exceptional set is a mathematical event, not an observable error flag for inaccurate numeric reports. Nor does this representation justify efficient execution. T26 takes the next step.
## Tightness and cost

The target is the [Fourier comparison](X2_coord_02.md). The [full mixture](F1_formal_01.md) gives finite square-root accuracy and thus preserves both limits and both lower and upper error exponents on each grid. Its success exponent can differ on the exponential grid by [I3](I3_formal_02.md). On the linear grid both success exponents are zero. All rate assertions include boundary membership. Here the finite guarantees on the reported value require a good outcome. On the simultaneous event of [T22](T22_allcells_01.md), the estimates satisfy the finite test at every cell, both lower and upper limits for both exponents and both sets of rates, on both grids for all positive rates. Eventual validity alone suffices for the asymptotic claims. No single random answer certifies its own accuracy.

Use [T19](T19_coord_13.md) for the scale input, [T20](T20_counts_01.md) for consistent one-observation prefix answers, digits, integer rows, work and storage estimates on both growth grids. There is no new analytical optimization or integration. The optimizer uses M weights and N updates. With $H=N(2n+2)$, $R=\mathrm{width}(KH)$ and $B$ from T20, a fixed tape has $HBR$ bits. With the simultaneous budget $K=2Ln(n+1)M(M+1)$ the bit count is polynomial in $n,M,b,L$ by substitution, hence exponential in $n$ on the exponential grid and polynomial on the linear grid at polynomially bounded $b,L$ (sketch). Materializing all tapes would use $2^{HBR}$ entries. These formulas are no time bound for a direct interpreter of the proof. [T28](T28_interval_01.md) and [T29](T29_table_01.md) pursue the efficient evaluation separately. No impossibility claim.

## Verification and independent review

| Exact type at `4639118` | Declaration | Reproduction | Independent review |
| --- | --- | --- | --- |
| [Joint and law type](../../Statement/Computation.lean) | MinimaxTesting.computation, Cap.LawClaims and the zero branch | `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` in the [pinned environment](../ENVIRONMENT.md). Local build passed, joint axiom audit and both kernel checks pending. | [A16](A16_execution_01.md) |

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
