# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T26_coord_16 / T26 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 56cf2076744e7cfa3e4af92e7dc187c73fb80873145e9268dac25ce8c5595038 |
| Exact question and method | Construct a bounded decision tree for every positive-scale cell whose output law is exactly the capped recursion. Prove a fixed upper bound on the fair bit budget. |
| Dependencies and their verification status | T20 integer rows, T21 survival, T24 terminal laws, T25 tape semantics. |

## Claims and history

**T26, sketch.** Given any cell satisfying T24's positive branch, one bounded adaptive tree maps a uniform fair tape to the optional sum, realizes the capped terminal recursion for every payoff, and satisfies the same ValidLaw on corrected scores. It uses at most $HBR$ bits on every input.

At `a8247ce` [realize_row](../../Statement/BitRealization.lean) transports an arbitrary integer row to finite indices and takes cumulative weights. Zero-weight children may be dummy leaves. The probability of entering them is zero. [realize_back and realize_word](../../Statement/BitBack.lean) construct the backward levels. At `93489e9` [realize_draw and realize_run](../../Statement/BitRun.lean) concatenate draws through the adaptive optimizer. At `5ccc5b0` [tape_reports and bit_cell](../../Statement/BitCell.lean) identify the uniform-law expectation using T25. The tree is existential. Its indexing by a finite equivalence is sufficient for correctness. The exponentially many possible letters must be addressed by ordered prefixes for efficient execution. T27 separately addresses the score of this exact experiment, since Approved only fixes the risk and mixture scalars.
## Tightness and cost

The target is the [Fourier comparison](X2_coord_02.md). The [full mixture](F1_formal_01.md) gives finite square-root accuracy and thus preserves both limits and both lower and upper error exponents on each grid. Its success exponent can differ on the exponential grid by [I3](I3_formal_02.md). On the linear grid both success exponents are zero. All rate assertions include boundary membership. Here the finite guarantees on the reported value require a good outcome. On the simultaneous event of [T22](T22_allcells_01.md), the estimates satisfy the finite test at every cell, both lower and upper limits for both exponents and both sets of rates, on both grids for all positive rates. Eventual validity alone suffices for the asymptotic claims. No single random answer certifies its own accuracy.

Use [T19](T19_coord_13.md) for the scale input, [T20](T20_counts_01.md) for consistent one-observation prefix answers, digits, integer rows, work and storage estimates on both growth grids. There is no new analytical optimization or integration. The optimizer uses M weights and N updates. With $H=N(2n+2)$, $R=\mathrm{width}(KH)$ and $B$ from T20, a fixed tape has $HBR$ bits. With the simultaneous budget $K=2Ln(n+1)M(M+1)$ the bit count is polynomial in $n,M,b,L$ by substitution, hence exponential in $n$ on the exponential grid and polynomial on the linear grid at polynomially bounded $b,L$ (sketch). Materializing all tapes would use $2^{HBR}$ entries. These formulas are no time bound for a direct interpreter of the proof. [T28](T28_interval_01.md) and [T29](T29_table_01.md) pursue the efficient evaluation separately. No impossibility claim.

## Verification and independent review

| Exact type at `4639118` | Declaration | Reproduction | Independent review |
| --- | --- | --- | --- |
| [Joint and tree type](../../Statement/Computation.lean) | MinimaxTesting.computation, Cap.ExecutionClaims | `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` in the [pinned environment](../ENVIRONMENT.md). Local build passed, joint axiom audit and both kernel checks pending. | [A16](A16_execution_01.md) |

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
