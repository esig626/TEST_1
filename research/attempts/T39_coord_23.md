# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T39_coord_23 / T39 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 19c51b19196061e61d328e2e78367b2ced188019d578726618c46c3c4e67c794 |
| Exact question and method | Combine table, sampler, decoding, gain and payout into one counted execution with a polynomial charge on every path, without assuming typical inputs. |
| Dependencies and their verification status | T33–37 through 33ce96d, local proofs. |

## Claims and history

**T39-R, sketch.** At `f1c7cd4`, [PathCounter](../../Statement/PathCounter.lean) combines [T37](T37_scans_01.md), [T35](T35_radix_01.md) and [T34](T34_register_01.md). At each iteration the program performs a sampled row sequence, tests for rejection and either stops with the accumulated charge or decodes and advances. For every tape the result including query count is that of the original loop and work in these units is at most $N(\mathrm{draw}+\mathrm{decode}+\mathrm{gain}+1)$. The bounds on samples and solver updates apply to the same path. A failed call can cost more than a particular successful call. There is no step replacing a worst-case bound by an average.

**T39-B, sketch.** [PathCharge](../../Statement/PathCharge.lean) at `f1c7cd4` used separate sums to identify the preprocessing costs. [A24](A24_chargeaudit_01.md) identified a risk of building each table repeatedly in an eager interpreter of these counters. At `025314a` the new `execute` uses closed counts, proved equal to the sums in `Table.costs`. It shares the assembled tables and charges an initial write per weight. With $q=M(M-1)$ and U,V from T36, let $w=q(3U+(n+1)V)$, $v=qnVU$. Preparation incurs $2qU$ endpoint calls, w cache writes, $2v$ convolution operations and the terminal multiplications and additions from `Table.extra`. Include $M+s+n+nd+5$ for constructing $W=(2^s+2(d+2)^M)^n(J+1)^{nd}$ using repeated multiplication with schedule exponents supplied. Include all random bits whether read or skipped and the total call count, then all loop charges. Pay eight multiplications and one truncated subtraction only after successful completion. The plain comparison uses a noncomputable code bijection. The charged computation uses digit division and remainder and returns ordinary integer pairs or rejection.

**T39-D, sketch.** [PathDelivery](../../Statement/PathDelivery.lean) at `025314a` supplies the premise on interior calls via `Work.deliver` on every tape with the [T33](T33_coord_20.md) oracle. For any admissible experiment and $K>0,Q\ge440M^3$ with one distinct pair of overlap at least $2^{-b}$, every tape satisfies the aggregate charge and returned integer width bounds. At least a fraction $1-2/K$ of tapes produce a completed fraction satisfying `Approved` and `Experiment.direct` for this experiment. A tape marked good in this proof need not be recognizable by the algorithm. The implementation uses the same pair-first codes throughout. The premise concerns one known pair. [T40](T40_coord_24.md) supplies the selection step and covers all-zero cells.

## Cost, tests and scope

The theorem bounds the full charge by $2\,\mathrm{units}$, prefix calls by `calls`, and the charge times the square of the scheduled operand width by $2\,\mathrm{work}$ in [T36](T36_coord_21.md). Positive returned denominators and both final integers are checked at the stated width. The bit-time and storage interpretation assumes shared indexed tables and elementary integer arithmetic as in T36. No machine benchmark or space semantics of Lean is claimed. Loop indexing, bookkeeping, construction of schedule parameters, binary-length evaluation, setting up lookup indices, moving partial vectors and the oracle's own evaluation costs are distinct from the indicated arithmetic counters. The proof instrumentation need not be evaluated. A prefix reply is a local count in a fixed CDF, with the input accuracy of T33. No prior distributions are assumed for the unknown label. There are M optimization variables with normalization and nonnegativity constraints.

For the substitutions and analytical size see T36 and [W4](../manuscripts/fourier.md). For polynomially growing auxiliary inputs these schedules grow at most exponentially in n at $M=\lceil e^{n\gamma}\rceil$ and polynomially at $M=\lceil n\gamma\rceil$. Costs depend on b without the pilot. Uniformly fine relative accuracy cannot be inferred from a fixed additive precision. The mathematical guarantee on the good event is that of [T27](T27_coord_17.md), with both liminf and limsup for both exponents and the two limiting sets including boundaries on both grids under the joint transfer. The full mixture has the separate [success exponent limitation](../manuscripts/mixture-gap.md).

## Audit and verification

| Claim | Exact type | Status |
| --- | --- | --- |
| T39-R | [`Work.Path.run_spec`](../../Statement/PathCounter.lean) | Compiled |
| T39-B | [`Work.Path.billed`](../../Statement/PathCharge.lean) | Compiled |
| T39-D | [`Work.Path.delivered`](../../Statement/PathDelivery.lean) with `Constraint` and `Delivered` | Compiled |

[A24](A24_chargeaudit_01.md) independently checks the program and costs. The joint target [PathClaims in Resolution](../../Statement/Resolution.lean) at `97fd3c2` includes T39-D and its dependencies. Run `bash scripts/verify.sh theorem Statement.Resolution MinimaxTesting.resolution` using the [pinned environment](../ENVIRONMENT.md). Await both replays before using this result.

## Classification replay on 2026-12-21

**Proved within the scope of `PathClaims` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
