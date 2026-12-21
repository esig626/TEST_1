# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T38_coord_22 / T38 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 41e65db96b56499e7d8fe02df6b7d9f4f13858b44a1b96479a3b92eca08336ec |
| Exact question and method | Prove a complete probability implication from a pilot and the concrete program to simultaneous asymptotic tests, with explicit conditions on the per-cell inputs and the quiet branch. |
| Dependencies and their verification status | T22–23, T27, T31, T33–36. Replay pending. |

## Claims and attempt history

**T38-A, sketch.** [PilotArray](../../Statement/PilotArray.lean) at `c93117d` labels a finite output by a uniformly weighted index. A law is accepted if an exceptional subset has fraction at most $2/K$ for $K=2Ln(n+1)M(M+1)$ and every other index is [Screened](../../Statement/PilotScreen.lean). Screening allows an approved output or zero if $r\le 2^{-n^2}$. This is a proof predicate. It need not be computed to run the estimator. [T23](T23_allcells_02.md) realizes these finite laws on one probability space. For fixed $L>0$, a measurable set of mass at least $1-1/(2L)$ gives the screened comparison everywhere on the admissible grid. Almost surely both growth laws pass tests 2–4 for every positive rate simultaneously. This includes liminf and limsup with exact zeros and every rate boundary. The common uniform construction is used to prove existence, without charging it as a finite joint execution.

**T38-P, sketch.** [PilotProgram](../../Statement/PilotProgram.lean) at `c93117d` takes the actual integer program on the radix order of [T35](T35_radix_01.md). It maps a rejection to zero. Rejected tapes still count in the bad budget. A first attempt to identify the cardinality in the probability ratio failed because an integer identity was being used for a real denominator. Casting before rewriting resolves it. The accepted set is transported by a finite bijection and the real score equals the ratio of the two returned integers. No enumeration of the tape alphabet is assumed.

**T38-S, sketch.** [PilotJoint](../../Statement/PilotJoint.lean) at `7ecae1c` uses pilot tolerance $2^{-b}$ for $b=\ell(4M)+n^2+s$ and any $s\ge0$. If every distinct-pair reply is at most twice tolerance, the score is zero, using no prefix calls. Otherwise an actual overlap is at least $2^{-b}$. The pilot replies are uniformly accurate and the active branch requires fixed CDF replies as in [T33](T33_coord_20.md). Choose any $Q\ge440M^3$. Each cell satisfies T38-A, without assuming that the laws at different sample sizes or hypothesis counts are related.

**T38-Z, sketch.** [A22](A22_avenues_01.md) suggested a separate finite promise test. Suppose all distinct-pair overlaps vanish or some overlap is at least $2^{-b_0}$. With $\delta=2^{-b_0-2}$ an error of at most $\delta$ cannot make all estimates at most $2\delta$ in the positive case. A reply above $2\delta$ certifies at least $\delta$. Thus one can instead handle zero by [C1](C1_cert_01.md) and invoke T33 with $b=b_0+2$ otherwise. This switch preserves finite accuracy under the stated promise. The promise is an input condition only for this variant. It is absent from T38-A,P,S.

## Tests, cost and recovery

The optimized mixture passes the finite comparison, error exponents and limit sets. [W3](../manuscripts/mixture-gap.md) identifies the success loss on the exponential path. [W4](../manuscripts/fourier.md) addresses all four analytically. Without the promise, a quiet cell with small positive risk misses the finite comparison. [T31](T31_coord_19.md) still settles the two fixed tolerance decisions on that branch for $2^{-s}\le\min(\varepsilon,1-\varepsilon)$. Active cells have the finite comparison on the successful event. Equality at a sample boundary has a separate exact [order criterion](T30_coord_18.md).

The pilot requires at most $M(M-1)$ off-diagonal integral replies to b bits. The [T36](T36_coord_21.md) pilot schedule includes their finite dyadic comparison costs, the enlarged scale in the active program, and polynomial substitutions in $n,M,s,L$ and extra Q. For fixed tolerance and confidence, taking $Q=440M^3$ gives polynomial budgets on the linear grid and exponential budgets on the exponential grid for each fixed positive rate. The oracle cost itself remains external. No new optimization variables are introduced. The finite promise test uses $b_0+2$ bits and the ordinary T36 simultaneous schedule instead.

## Audit and formal verification

[A23](A23_screenaudit_01.md) assigned independently at `c241317`. No additional numerical claim.

| Claim | Exact target | Status |
| --- | --- | --- |
| T38-A | [`Pilot.array_claim : ArrayClaim`](../../Statement/PilotArray.lean) | Compiled |
| T38-P,S | [`Pilot.screen_program : ScreenProgram`](../../Statement/PilotJoint.lean) | Compiled |
| T38-Z | [`Pilot.promised : Promised`](../../Statement/PilotJoint.lean) | Compiled |

`Pilot.joint` exports the three together in [`MinimaxTesting.execution`](../../Statement/Execution.lean) at `33ce96d`. Use `bash scripts/verify.sh theorem Statement.Execution MinimaxTesting.execution` with the [pinned environment](../ENVIRONMENT.md). The standard axiom audit and both replays remain pending.

**A23 scope clarification.** The event asserted by `Pilot.ArrayClaim` certifies screened comparisons only. It can include a rejected active tape reported as zero when the true risk is already tiny. The finite comparisons for active cells refer to the successful tapes of [`Work.deliver`](../../Statement/WorkDeliver.lean) with their own probability bound. To retain those stronger conclusions simultaneously, use the exceptional sets of actual invalid tapes in [`AllCells.confidence`](../../Statement/AllCells.lean) before weakening the comparison. No identification of these events is claimed.

## Classification replay on 2026-12-21

**Proved within the scope of `Pilot.Joint` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
