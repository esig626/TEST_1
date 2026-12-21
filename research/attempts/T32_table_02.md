# Attempt record


## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T32_table_02 / T32 |
| Agent and date claimed | table, 2026-12-21 |
| Starting revision | cd221e14c76bcbd05da3be4d555df7ec91c8ba2677a97f3e65dfd36f6f722cb6 |
| Exact question and method | Derive an integer schedule with explicit work for terminal reweighting, per-pair totals and the proposal mass using the shared forward tables. |
| Dependencies and their verification status | T20 integer rows, T29 forward tables and T28 integer selection, replays pending. |

## Claims

The coordinator published the claim at `94697b0`. The joint [Assembly type](../../Statement/TableAssembly.lean#L53-L71) includes [T29](T29_table_01.md). All new claims remain **sketch** pending independent audit, axiom checks and both kernel replays.

**T32-A, sketch.** The tables in `Table.schedule` extend by zero outside the padded square. At every step $m\le n$ the extended read equals $D^m$ times the real convolution. The two corrected endpoint reads at bin $k$ equal the [T28](T28_interval_01.md) saved endpoints. These facts supply [Interval.Setup](../../Statement/IntervalStep.lean) at each distinct ordered pair, including the [T20](T20_counts_01.md) total width bound and the identity of the prefix oracle used after preparation.

**T32-P, sketch.** Put $C=(d+2)^M$, $D=2^s+2C$, $r=nd$, $W=D^n(J+1)^r$, $U=(d+1)^2$, $V=(r+1)^2$ and $q=M(M-1)$. Fix $M,n,J>0$, $s,d\ge0$. The [raw specification](../../Statement/TableAssembly.lean#L40-L51) applies to any finite proposal decoding products with grid ratio $\beta=J/(J+1)$ and the [specified inputs](../../Statement/TablePool.lean#L13-L18) at distinct ordered pairs. For each such pair the raw integer replies $A_j$ encode $A_j/2^s$, satisfy the dyadic and closeness conditions for a probability vector, and the corrected vector is that pair's proposal law. Its ordering gives each retained bin one [T14](T14_convolution_01.md) interval.

The integer program [assemble](../../Statement/TableTerminal.lean) returns an indexed pool. For a distinct ordered pair $p$, let $H_{p,n}(x)$ be its forward probability at $x\in[0,r]^2$. The returned terminal array stores
$$
D^n H_{p,n}(x)\min(Z_{x_1},Z_{x_2}),\qquad
Z_i=M^n J^i(J+1)^{r-i}.
$$
Each entry equals $W$ times the corresponding real T14 terminal weight. Its sum is $W$ times the terminal total, hence $2W$ times the ordered-pair weight including the half factor. The diagonal has no table and has integer weight zero. The total over all pairs equals $2W$ times the finite proposal mass, including at mass zero. No matching of differently ordered corrections is required.

**T32-E, sketch.** For every frozen experiment, any $d,s$ and $J>0$, closeness for all pairs, ordered codes and dyadic replies for distinct ordered pairs imply the same [Ready](../../Statement/TableAssembly.lean#L18-L25) property for `Prefix.approx`. The integers are extracted by `Interval.digits`. The raw specification makes explicit how integer replies can be supplied without evaluating a real floor in the program. No diagonal integral is used by the schedule.

**T32-W, sketch.** The additional mass operation counters for every $M,d,n,J,A$ are exactly
$$
n+4r+2+qV\quad\text{multiplications},\qquad qV+M^2\quad\text{additions}.
$$
These exclude the separately counted forward work. Let $B$ be [Counts.bitBound](../../Statement/CountsBits.lean). Under the positive parameter and input assumptions of T32-P or T32-E the power table entries and intermediate products are bounded by $M^n(J+1)^r\le WM^n\le2^B$. Every terminal sum prefix is bounded by $WM^n$ and every pool sum prefix by $2^B$. The nonnegative terms are bounded by their totals. Use $B+1$ bits for these inclusive limits.

## Attempt history and derivation

2026-12-21. Use the same state radix and the same two saved endpoints as T29. When $m\le n$, outside the square $[0,nd]^2$ a state is also outside $[0,md]^2$. T14's support lemma thus justifies the extension. The initial Lean check required changing a dependent vector access to an explicit finite index.

Start the three power vectors at one. Compute powers of $J$ and $J+1$ through $r$ and of $M$ through $n$. This costs $2r+n$ multiplications before combining the three factors for $r+1$ exponents. For each $i\le r$, $J^i(J+1)^{r-i}\le (J+1)^r$ and T20 gives $J^i(J+1)^{r-i}=(J+1)^r\beta^i$. Taking the minimum commutes with the common nonnegative factor. The terminal square therefore needs one multiplication and one comparison per state. One addition per entry, starting at zero, suffices to accumulate its sum. The flattened array is bijective with the padded square. Summing the pair totals over the full $M$ by $M$ array uses $M^2$ additions including zero diagonal slots. The pair contribution cancels the T14 half factor against the common $2W$. Apply `Convolution.pooled_mass`, then `Counts.mass_le` and `Counts.bits`.

A namespace correction and updated conditional rewrite names resolved the other local diagnostics. No mathematical loss or fallback to enumerating words was needed. The independent review should check zero rows, exponent zero, deleted diagonals, index orientation, power widths, and reuse of the cached oracle responses.

## Tightness and cost

| Test | Full mixture compared with frozen risk | T32 contribution |
| --- | --- | --- |
| Finite samples | F1 gives the square-root guarantee. | Exact evaluation of the corrected finite proposal adds no approximation. A statistical output bound still requires the remaining stages. |
| Error exponents | F1 preserves lower and upper limits on each growth grid, including zeros. | The exact integer weights alone give neither limiting exponent of the estimated output on either grid. |
| Success exponents | I3 allows an exponential-grid gap. Both limits vanish on the linear grid. | The integer schedule leaves the finite sampler unchanged. Error control for estimates is separate. |
| Both rate sets | F1 preserves endpoint membership including boundaries in each regime. | Simultaneous confidence and estimation are separate on both paths. |

T32 uses the same fixed individual-observation cumulative oracle as T29. At absolute error $2^{-(s+1)}$, T20 clipping and rounding suffice for inputs at $s$ bits, with exact boundary replies. Integral evaluation and preparation of the overlap scale are external costs. No queries beyond the $2qU$ T29 calls are needed to prepare the integer proposal. Only one observation enters the events. The proof's real formulas and test-function sums specify the target law and do not occur in the integer loops.

The formal counters charge mass multiplications and summation additions in T32. The T29 counters cover its scalar writes, calls and forward multiply-adds. Neither set of counters counts loop control, addresses, counter updates, the two doublings and additions and one subtraction per increment in endpoint preprocessing, or allocator behavior. T32 also uses $qV$ scalar minima and $M^2$ diagonal checks. If the caller needs the denominator $2W$ explicitly, compute $D$ and $D^n$ with $O(M+s+n)$ elementary operations and reuse or recompute $(J+1)^r$ with at most $r$ multiplications. The returned object stores the numerator.

For indexed arrays with precomputed radix widths, schoolbook operations and $M\ge2,n\ge1$, let $P=1+B+\lceil\log_2(2+nMUV)\rceil+\lceil\log_2(J+2)\rceil$. This accommodates addresses, input bases even when $d=0$, and the counters up to a constant factor. Let $x=e^{n\gamma}$ and $z=n\gamma$. Subscripts substitute the indicated ceiling throughout. These work and storage estimates are sketches outside Lean. They describe an indexed implementation with allocated arrays. Machine-level stack usage of the recursive Lean code is unverified.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| Preparation calls | $2qU$ | $O(x^2U_x)$ | $O(z^2U_z)$ |
| Extra terminal and pooling arithmetic | $O(n+r+M^2V)$ | $O(n+r_x+x^2V_x)$ | $O(n+r_z+z^2V_z)$ |
| Additional scalar storage | $O(n+r+M^2V)$ | $O(n+r_x+x^2V_x)$ | $O(n+r_z+z^2V_z)$ |
| T29 and T32 preparation bit work outside the oracle | $O(qnVUP^2)$ | $O(x^2nV_xU_xP_x^2)$ | $O(z^2nV_zU_zP_z^2)$ |
| T29 and T32 storage in bits | $O(q(U+nV)P)$ | $O(x^2(U_x+nV_x)P_x)$ | $O(z^2(U_z+nV_z)P_z)$ |
| Added optimization dimensions and constraints | 0 | 0 | 0 |

The work depends on the grid and scale precision as in [T29](T29_table_01.md) and [A15](A15_coupling_01.md). It grows with $n$ for fixed $M$ as an expanded expression. The separate analytical criterion and the full optimizer costs must be assessed on their own terms. This result gives no general lower bound.

## Formal verification and independent audit

Use the [pinned setup](../ENVIRONMENT.md). The joint command at `dd40e7f` is `bash scripts/verify.sh theorem Statement.TableAssembly MinimaxTesting.Table.assembly`. All declarations are in `MinimaxTesting.Table`. Local checks used the shared lock and produced no final diagnostics.

| Claim | Module and declaration or type | Revision | Local command, exit |
| --- | --- | --- | --- |
| T32-A | [TableAccess.Forward.correct, cached_eq, replies_digits](../../Statement/TableAccess.lean) | `725964b` | `bash .lake/obj TableAccess`, 0 |
| T32-P | [TableTerminal.assemble](../../Statement/TableTerminal.lean) | `bb84776` | `bash .lake/obj TableTerminal`, 0 |
| T32-P | [TableMass.sum_state, finish_total, get_eq, pool_sum](../../Statement/TableMass.lean) | `bb84776` | `bash .lake/obj TableMass`, 0 |
| T32-P | [TableSpec.EndSpec, PoolSpec](../../Statement/TableSpec.lean) | `bb84776` | `bash .lake/obj TableSpec`, 0 |
| T32-P | [TablePowers.endSpec](../../Statement/TablePowers.lean) | `8a5df6d` | `bash .lake/obj TablePowers`, 0 |
| T32-A,P,E | [TablePool.prepared, poolSpec, approx_spec](../../Statement/TablePool.lean) | `8a5df6d` | `bash .lake/obj TablePool`, 0 |
| T32-W | [TableCost.extra](../../Statement/TableCost.lean) | `dd40e7f` | `bash .lake/obj TableCost`, 0 |
| T32-W | [TableBounds.scale_bounds, stage_bounds, EndSpec.prefix, PoolSpec.prefix](../../Statement/TableBounds.lean) | `dd40e7f` | `bash .lake/obj TableBounds`, 0 |
| T32-A,P,E,W | [TableAssembly.raw_spec, assembly](../../Statement/TableAssembly.lean#L40-L77) | `dd40e7f` | `bash .lake/obj TableAssembly`, 0 |

Independent derivation, attempted disproof, source comparison, transitive axiom list, both kernel replays and logs, official exit status and clean repeat remain pending. The coordinator owns the verification queue. No numerical claim or independent review was made by this author.

## Outcome

The integer preparation and sampling interface compile at `dd40e7f`. [T33](T33_coord_20.md) uses the saved terminal and pooled weights and the backward setup to drive the sampler. Independent review, end-to-end evaluation costs and validation remain open.

## Classification replay on 2026-12-21

**Proved within the scope of `Table.Assembly` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
