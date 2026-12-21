# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T33_coord_20 / T33 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 94dfe171c3fb5cd86d253e1ab8be054767d02c1106ae5e4ad520b12b509e607d |
| Exact question and method | Drive pooled pair, terminal and backward draws on explicit finite tapes with counted prefix calls, then iterate through the optimizer and prove the exact terminal law and work per path. |
| Dependencies and their verification status | T28, T29, T32 and T27. Local Lean proofs in development. |

## Claims and attempt history

**T33-L, sketch.** [WorkRow](../../Statement/WorkRow.lean) at `ad042b4` and `533f12e` proves composition of a bounded integer choice with a variable continuation. `Runs` combines a pathwise bound with exact equality of the finite mean against every terminal reward. A rejected row pays zero for every reward, even the constant one. This prevents accidentally normalizing the retained subprobability. The first observation wrapper projected two fields by calling the same function twice. The revised `observe` shares the result. [WorkWord](../../Statement/WorkWord.lean) and [WorkPool](../../Statement/WorkPool.lean) select an ordered pair, a terminal exponent sum and a backward path. Each backward step selects a two-coordinate bin followed by one full code using cached endpoints. Positivity only needs to hold on rows reached with a successful prefix.

**T33-R, sketch.** At `4d845d3`, [WorkLoop](../../Statement/WorkLoop.lean) counts a failing iteration and ignores the unused suffix. [WorkData](../../Statement/WorkData.lean) represents a word using integer coordinate products with a shared denominator $(J+1)^{nd}$. The integer for a zero digit is zero, and that for digit $1+a$ is $M J^a(J+1)^{d-a}$. [WorkState](../../Statement/WorkState.lean) represents the weights by nonnegative integers divided by their sum. The running gain sum is a fraction $u/v$. The update is homogeneous in the word and keeps unreduced integer fractions. Replacing the sums by floating point approximations would require new error estimates.

**T33-P, sketch.** At `001f03c` [WorkProgram](../../Statement/WorkProgram.lean), [WorkPay](../../Statement/WorkPay.lean) and [WorkDeliver](../../Statement/WorkDeliver.lean) connect the complete integer loop with the capped law. Write $D=2^s+2(d+2)^M$, $W=D^n(J+1)^{nd}$ and $T_0=2WA'$ for the pool total. The fraction returned after N steps has numerator $T_0(Qu-44Nv)_+$ and denominator $2WNQv$. This equals the corrected T27 value. The denominator proof is supplied by [T34](T34_register_01.md) and [T36](T36_coord_21.md). For fixed dyadic cumulative replies, a certified off-diagonal overlap of at least $2^{-b}$, $K>0$ and $Q\ge440M^3$, the proportion of rejected or inaccurate tapes is at most $2/K$. An ordered code is required off diagonal. See [T35](T35_radix_01.md) for one construction. A tape indexing an inaccurate estimate cannot generally be detected from the returned value.

## Tightness and cost

The full benchmark meets finite accuracy, the two limits and error exponents. [W3](../manuscripts/mixture-gap.md) gives a success exponent separation on the exponential grid. [W4](../manuscripts/fourier.md) supplies the analytical comparison. On approved paths [T27](T27_coord_17.md) controls the specific Fourier score to within $r/(4M)$ and gives the finite guarantee. With [T22](T22_allcells_01.md) simultaneous budgets this preserves the lower and upper limits of both exponents, both rate sets and boundary membership on both paths, including exact zeros. These statements on random outputs require a joint probability event. [T38](T38_coord_22.md) examines the pilot variant separately.

For $H=N(2n+2)$ the tape has $HBR$ fair bits. In addition to $2M(M-1)(d+1)^2$ setup prefix calls, every execution uses at most $Nn(M-2)\ell(d+2)$ interior calls, where $\ell$ is binary width. There is no call to a product law. Retain W4's formula with M weights and two cutoff variables. N is a finite optimization budget. The oracle costs depend on the laws and precision. For the actual arithmetic, memory, substitutions into both grids and the costs of decoding and repeated short scans, see [T36](T36_coord_21.md) and [T37](T37_scans_01.md). The full array of code probabilities and the decision tree would both be too large to materialize.

## Independent audit and formal verification

[A19](A19_runtime_01.md) independently derived the run law and tested the arithmetic and rejected paths. [A20](A20_runtime_02.md) checked reachable registers. No unresolved objections to this scope.

| Claim | Exact type and proof at `001f03c` | Joint type at `33ce96d` | Checks |
| --- | --- | --- | --- |
| T33-L,R,P | [`MinimaxTesting.Work.deliver`](../../Statement/WorkDeliver.lean#L18) including the counted run and all reward functions | [`Work.ProgramClaims`](../../Statement/Execution.lean) | Local compilation passed. Replay queued. |

Use `bash scripts/verify.sh theorem Statement.Execution MinimaxTesting.execution` in the [pinned environment](../ENVIRONMENT.md). The cost of evaluating a one-observation integral remains external.

## Classification replay on 2026-12-21

**Proved within the scope of `Work.ProgramClaims` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
