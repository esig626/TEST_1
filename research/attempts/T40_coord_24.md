# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T40_coord_24 / T40 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | a45050b64c0fff1c70c09376404f904e449a9c77d68657ea2f7b851ee5b12e40 |
| Exact question and method | Lift the actual successful tape sets to an array with direct Fourier accuracy on every active cell, finite guarantees with a promised floor and explicit quiet cells. |
| Dependencies and their verification status | T38, T27, T33 and T39. Include unchanged Execution in a stronger joint replay. |

## Claims and attempt history

**T40-F, sketch.** [A23](A23_screenaudit_01.md) identified a limitation of T38. Replacing a rejected tape by zero and testing the numerical output alone might classify it as acceptable on a sufficiently small-risk cell. Keep the actual option-valued answer until after the acceptance event has been established. [JointLaw](../../Statement/JointLaw.lean) at `c160180` requires every sound answer to be present with a positive integer denominator. A nonexceptional cell then has [T22](T22_allcells_01.md) `Bounds` and the specific Fourier guarantee of [T27](T27_coord_17.md). Alternatively a designated quiet cell can output $0/1$ under the weaker screened comparison.

**T40-D, sketch.** [JointDecision](../../Statement/JointDecision.lean) at `c160180` proves two results for the same algorithm with $L>0,Q\ge440M^3$. First, given the promise of T38-Z, the precision is $b_0+2$ and the quiet branch returns $0/1$ only when risk and Fourier score are both zero. The stronger conclusion then holds without exception on the good event, including the quiet branch. Second, for arbitrary laws take precision $b=\ell(4M)+n^2+s$. Only a cell on which all replies are at most $2^{1-b}$ can use the weaker fallback. All active cells have `Delivered` with $K=2Ln(n+1)M(M+1)$, even in the second case. The pilot decision is separate from the confidence parameter. No test for exact positivity from finite additive replies was obtained without a promise.

**T40-A, sketch.** [JointAccess](../../Statement/JointAccess.lean) at `97fd3c2` constructs dyadic witnesses for every input by flooring exact probabilities. A CDF value is the probability of a single letter event as in [T15](T15_pushforward_01.md). The previously checked `Counts.replies_spec` also permits clipping and nearest rounding from an extra bit of fixed input accuracy. These are statements about access to integrals, without asserting computability of arbitrary measures.

**T40-G, sketch.** [JointGrid](../../Statement/JointGrid.lean) at `c160180` chooses the common quantile coupling for any array of finite laws before specifying any claimed accuracy. The failure sets for the actual answers are contained in the preimages of the exceptional index sets. A single measurable set of mass at least $1-1/(2L)$ gives `Sound` at every admissible cell. This set need not equal a particular set of unrejected tapes used earlier. Almost surely all sufficiently large rows have `Sound` at every label count. The same sample point therefore handles all positive real rates simultaneously under both grids. Sample-size enclosures also hold on the high probability event, for every path with no allowed quiet exceptions on admissible cells. A quiet fallback outside that promise has the separate fixed-tolerance test of [T31](T31_coord_19.md).

## Tightness and cost

For each array fix a law family at each legal cell before varying the rate. T40-G includes both lower and upper exponents of error and success with the extended zero convention, both endpoint tests including all boundary memberships and ordinary convergence to intermediate values. This applies at both growth laws in the general mode, even when a positive quiet risk violates the finite lower comparison. All four tests hold in promised mode on the stated event. The deterministic analytical comparisons of [W4](../manuscripts/fourier.md) always hold, with the original benchmark's exponential success loss established in [W3](../manuscripts/mixture-gap.md).

Use [T39](T39_coord_23.md) for the per-tape charges, plus at most $M(M-1)$ dyadic comparisons and overlap queries at the pilot precision. For [T36](T36_coord_21.md), substitute $\ell(4M)+n^2+s$ or $b_0+2$ for the scale, the K above for the failure budget and $440M^3$ plus any chosen extra Q for accuracy. Terms are polynomial in $n,M,L,s$ and extra Q in general mode, replacing s by $b_0$ in promised mode. This is exponential for the exponential grid and polynomial on the linear grid for polynomial auxiliary inputs. The explicit formula and optimizer dimensions are unchanged. The probability space does not require building a joint array on a machine.

## Independent audit, verification and outcome

| Claim | Exact source | Status |
| --- | --- | --- |
| T40-F | [`Joint.positive_good`](../../Statement/JointLaw.lean) | Compiled |
| T40-D | [`Joint.fixed` and `Joint.free`](../../Statement/JointDecision.lean) | Compiled |
| T40-A | [`Joint.access : Joint.Access`](../../Statement/JointAccess.lean) | Compiled |
| T40-G | [`Joint.joint_grid : Joint.JointGrid`](../../Statement/JointGrid.lean) | Compiled |

[A24](A24_chargeaudit_01.md) checks the revised events. Run `bash scripts/verify.sh theorem Statement.Resolution MinimaxTesting.resolution` at `97fd3c2` in the [pinned environment](../ENVIRONMENT.md). [Resolution](../../Statement/Resolution.lean) includes every prior [Execution](../../Statement/Execution.lean) conjunct unchanged. The original Execution waiter was withdrawn before it acquired the build lock. No partial check counts as certification. Both replays pending.

## Classification replay on 2026-12-21

**Proved within the scope of `Joint.Access, DecisionClaims and Joint.JointGrid` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
