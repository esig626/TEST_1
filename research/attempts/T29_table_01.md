# Attempt record


## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T29_table_01 / T29 |
| Agent and date claimed | table, 2026-12-21 |
| Starting revision | aa12deb39e2e3226c93ea43faba0507385f26d8d290b2f613a9a875e651598cb |
| Exact question and method | Verify the size, arithmetic operations and integer values of an explicit shared table schedule for pair forward states without enumerating full codes. |
| Dependencies and their verification status | T14 and T20 compile, joint replay pending. |

## Claims

The coordinator published this claim before implementation. All claims remain **sketch** pending independent review, axiom audit and both kernel replays.

* **T29-S, sketch.** For all naturals $M,d,n$ and every raw numerator function $A:\mathbb N\to\mathbb N$, run [schedule](../../Statement/TableSchedule.lean) for one ordered pair. Put $U=(d+1)^2$, $V=(nd+1)^2$. There are exactly $2U$ endpoint calls, $3U+(n+1)V$ scalar vector writes, and $nVU$ mass multiplications each followed by one addition. Summing the counters for distinct ordered labels multiplies each by $M(M-1)$. These counts include zero cells and underflows.
* **T29-F, sketch.** Put $C=(d+2)^M$, $D=2^s+2C$. For any probability vector $w$ on $C$ letters, dyadic reply function $a(j)=A(j)/2^s$ with $A(j)\le 2^s$ for $j\le C$, [T13](T13_coord_10.md) closeness and [T14](T14_convolution_01.md) ordering for the pair, the stored endpoints equal the [T20](T20_counts_01.md) corrected numerators. Their differences are $D$ times the retained probabilities $p_k$. Every padded entry in layer $m\le n$ equals $D^m H_m(x)$, where $H$ is T14's real convolution for $p$. Every summand and every partial sum at positive layer $m$ is bounded by $D^m$. The same summands sum to the stored integer and normalize to the T14 backward transition. At zero total the ratio identity uses real zero division. No draw at that cell is warranted. For $M,n>0$, all endpoint, mass and accumulator values are at most $2^B$ for the [T20 bit bound](../../Statement/CountsBits.lean) $B$ with any $J$. One extra bit stores the inclusive upper endpoint.
* **T29-C, sketch.** The work estimates below use indexed arrays and elementary integer arithmetic. The Lean counters describe the specific operations in T29-S. They exclude machine runtime and operations performed inside the oracle.

## Attempt history and derivation

2026-12-21. [T14](T14_convolution_01.md) and [T20](T20_counts_01.md) give real and scaled identities. Recursive expansion of a function giving a single cell can repeat a predecessor many times. Store each result in a vector indexed by $y+(nd+1)x$ for state $(x,y)$ in the padded square. Keep the whole chronological vector of these layers. Use the smaller radix $d+1$ for increments. The two endpoints for each retained bin occupy separate vectors, so a future search can reuse both. The integer program takes the raw function $A$ directly. Quantification over $w$ and the T14 ordering occurs in the specification.

Each cell starts at zero and visits every increment once. Truncated coordinate subtraction keeps the address in range. Re-adding the increment must recover the target or the predecessor contributes zero. Multiplying the integer increment by the previous entry and summing therefore increases the denominator power by one. The base vector has one at the origin. Induction over appended layers gives all the saved entries simultaneously. Nonnegative summands bound each intermediate product and partial sum by the final entry, itself bounded by [Counts.table_le_one](../../Statement/CountsTable.lean). Cancel the common positive denominator to recover each backward ratio. The proof covers $d=0$, $n=0$ and complete loss through discard.

The initial loop proof needed more explicit type inference. First checking the vector equality exposed simplifier expansion of the radix equivalence and failure to generalize the induction index. An explicit inverse identity and generalized induction resolved both. No mathematical change followed. The formal code avoids evaluating any sum over the full alphabet or words while building the cache.

## Tightness and cost

| Test | Full mixture versus frozen risk | Contribution of T29 |
| --- | --- | --- |
| Finite sample | F1 gives the square-root guarantee. | Exact integer evaluation of the finite table adds no error after T13. It gives no score on its own. |
| Error exponent | F1 preserves both lower and upper limits on the exponential and linear grids including exact zeros. | Both grids require the remaining estimator and output control. |
| Success exponent | I3 shows a possible exponential-grid gap. Both linear-grid limits vanish by the success floor. | No assertion on either limit of either grid follows from the table alone. |
| Rates | F1 preserves both endpoint sets on each grid including boundary rates. | Exact finite preparation leaves simultaneous confidence and both rate tests to the full sampler. |

Accuracy assumes a fixed consistent raw numerator oracle before any sampling. A query asks for one cumulative bin probability under the individual-observation law in the chosen radix order. [T20](T20_counts_01.md) allows nearest rounding with absolute input error $2^{-(s+1)}$ and exact outer endpoints. The cost of representing the event and computing the certified integral is separate. For arbitrary measures a polynomial bound on that external cost is unavailable here.

For $M\ge2,n\ge1$, write $q=M(M-1)$, $H=1+M\lceil\log_2(d+2)\rceil$, $P=1+B+\lceil\log_2(2+nMVU)\rceil$. The counters exclude index generation, integer accesses, vector headers, loops, instrumentation and memory allocation. Per bin the raw correction uses two doublings, two additions and one subtraction for the difference. Radix addressing costs a constant number of integer operations per access. The common interval width can be precomputed in $O(M)$ multiplications. Recomputing it with binary powering per query adds $O(\log(2M))$ operations per endpoint instead. Either uses $O(H)$ bits per width. The following estimates use precomputation and schoolbook arithmetic on an indexed implementation with preallocated storage. They are outside the replay claim. The recursion stack of the literal Lean functions and their allocation costs are outside this model.

Let $x=e^{n\gamma}$, $z=n\gamma$. Subscripts substitute the corresponding ceiling for $M$ in every input, including $d,s,B$. The T19 settings permit $d=O(n^2M^3(b+\log M))$ at positive scale $2^{-b}$ in the original fixed-accuracy application, with the precision from [A15](A15_coupling_01.md). No uniform $b$ is assumed.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| Endpoint calls | $2qU$ | $O(x^2 U_x)$ | $O(z^2 U_z)$ |
| Multiply-adds | $qnVU$ | $O(x^2 nV_xU_x)$ | $O(z^2 nV_zU_z)$ |
| Stored scalars | $q(3U+(n+1)V)$ | $O(x^2(U_x+nV_x))$ | $O(z^2(U_z+nV_z))$ |
| Bit work outside oracle | $O(qnVU P^2)$ | $O(x^2 nV_xU_x P_x^2)$ | $O(z^2 nV_zU_z P_z^2)$ |
| Stored bits | $O(q(U+nV)P)$ | $O(x^2(U_x+nV_x)P_x)$ | $O(z^2(U_z+nV_z)P_z)$ |
| Added optimization variables or constraints | 0 | 0 | 0 |

Even for fixed $M$ the expanded schedule grows with $n$. It is an evaluation stage for the bounded-size analytical criterion. It introduces no impossibility claim. In particular no bound on all methods is inferred from its storage.

## Formal verification and independent audit

Use the [pinned setup](../ENVIRONMENT.md). The [joint type](../../Statement/TableResult.lean#L26-L41) includes [Inputs](../../Statement/TableInput.lean), [Forward](../../Statement/TableForward.lean) and [Costs](../../Statement/TableResult.lean#L11-L17). The joint command from the repository root is `bash scripts/verify.sh theorem Statement.TableResult MinimaxTesting.Table.guarantees`. The coordinator owns official verification. No replay or independent audit was run by this author.

| Claims | Exact module and declaration under `MinimaxTesting.Table` | Source | Local command, exit |
| --- | --- | --- | --- |
| T29-S | [Table.build_cost](../../Statement/Table.lean) | `9fdfaa6` | `bash .lake/obj Table`, 0 |
| T29-F | [TableCorrect.build_eq, cell_bound, transition_eq](../../Statement/TableCorrect.lean) | `9fdfaa6` | `bash .lake/obj TableCorrect`, 0 |
| T29-S | [TableSchedule.schedule_cost](../../Statement/TableSchedule.lean) | `9fdfaa6` | `bash .lake/obj TableSchedule`, 0 |
| T29-F | [TableInput.prepare](../../Statement/TableInput.lean) | `5abece2` | `bash .lake/obj TableInput`, 0 |
| T29-F | [TableForward.forward, covers](../../Statement/TableForward.lean) | `ce64478` | `bash .lake/obj TableForward`, 0 |
| T29-S,F | [TableResult.guarantees](../../Statement/TableResult.lean#L43) | `ce64478` | `bash .lake/obj TableResult`, 0 |

Final local diagnostics were empty. Transitive axiom result, independent derivation and challenge, comparison with prior work, both kernel logs, exit status and clean repeat remain pending. No numerical evidence is used.

## Outcome

The counted forward schedule compiles at `ce64478`. Continue with [T32](T32_table_02.md) for indexed access in the backward sampler, shared powers and terminal and pooled totals. A complete bit-cost result for the full optimizer and an independent review of all remaining requirements stay open.

## Classification replay on 2026-12-21

**Proved within the scope of `Table.Assembly` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
