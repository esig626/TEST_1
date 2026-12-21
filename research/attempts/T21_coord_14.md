# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T21_coord_14 / T21 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 3f8a40b8e588e16cbe56707d01c5c308b6f3cfedc2bca8752c4a60e1f54cbd9a |
| Exact question and method | Compose bounded rejection primitives with the actual tilted proposal and the optimizer, explicitly controlling the probability of rejected draws and bad outputs. |
| Dependencies and their verification status | T14, T16, T18, T19 and T20 integer masses. |

## Claims and history

**T21, sketch.** Use the positive-overlap input of T19, fixed dyadic replies for the ordered off-diagonal pairs, and the T20 integer scales. At a row of positive integer total $T$ put $m=\lceil\log_2T\rceil$. The success mass of R attempts is $1-(2^m-T)^R/2^{mR}$. It lies in $[1-2^{-R},1]$. Each category keeps exactly that multiple of its ideal mass. The convention at zero total applies only to unreachable rows.

Conditioning the whole algorithm on survival could reweight its paths. Instead bound the unnormalized surviving good mass. Each draw costs a pair, a terminal state and two choices per backward step. On any nonnegative payoff the capped output therefore keeps between $(1-2^{-R})^{H}$ and one times its ideal mass. The unconditional probability of either abort or a bad report is at most $1/K+H/2^R\le 2/K$.

| 2026-12-21 revision | Declaration and step |
| --- | --- |
| `79c5e5c` | [Retention](../../Statement/Retention.lean) and [CapSteps](../../Statement/CapSteps.lean) propagate both inequalities through backward steps. |
| `25ddc47`, `45ad46d` | [draw_bound](../../Statement/CapProposal.lean), [failure](../../Statement/CapRun.lean) and [capped](../../Statement/CapBudget.lean) compose the factors, using Bernoulli's inequality for total loss. |
| `3fa3404`, `b478584`, `37f5dff` | [tape_row](../../Statement/CapRows.lean) identifies the actual sublaw on any enumeration. [word_data](../../Statement/CapData.lean) supplies denominator $(J+1)^{nd}$ for decoded vectors. [finite_bits](../../Statement/FiniteBits.lean) combines integer rows, word data and survival. |

The first stage is a numerical recursion. T24 realizes a finite probability law and T26 constructs a tape tree.
## Tightness and cost

The target is the [Fourier comparison](X2_coord_02.md). The [full mixture](F1_formal_01.md) gives finite square-root accuracy and thus preserves both limits and both lower and upper error exponents on each grid. Its success exponent can differ on the exponential grid by [I3](I3_formal_02.md). On the linear grid both success exponents are zero. All rate assertions include boundary membership. Here the finite guarantees on the reported value require a good outcome. On the simultaneous event of [T22](T22_allcells_01.md), the estimates satisfy the finite test at every cell, both lower and upper limits for both exponents and both sets of rates, on both grids for all positive rates. Eventual validity alone suffices for the asymptotic claims. No single random answer certifies its own accuracy.

Use [T19](T19_coord_13.md) for the scale input, [T20](T20_counts_01.md) for consistent one-observation prefix answers, digits, integer rows, work and storage estimates on both growth grids. There is no new analytical optimization or integration. The optimizer uses M weights and N updates. With $H=N(2n+2)$, $R=\mathrm{width}(KH)$ and $B$ from T20, a fixed tape has $HBR$ bits. With the simultaneous budget $K=2Ln(n+1)M(M+1)$ the bit count is polynomial in $n,M,b,L$ by substitution, hence exponential in $n$ on the exponential grid and polynomial on the linear grid at polynomially bounded $b,L$ (sketch). Materializing all tapes would use $2^{HBR}$ entries. These formulas are no time bound for a direct interpreter of the proof. [T28](T28_interval_01.md) and [T29](T29_table_01.md) pursue the efficient evaluation separately. No impossibility claim.

## Verification and independent review

| Exact type at `4639118` | Declaration | Reproduction | Independent review |
| --- | --- | --- | --- |
| [Joint](../../Statement/Computation.lean) and [component types](../../Statement/ComputationBase.lean) | MinimaxTesting.computation, Cap.TapeClaims and Cap.BudgetClaims | `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` in the [pinned environment](../ENVIRONMENT.md). Local build passed, joint axiom audit and both kernel checks pending. | [A15](A15_coupling_01.md), [A16](A16_execution_01.md) |

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
