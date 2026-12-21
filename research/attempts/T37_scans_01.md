# Counting prefix scans on finite tapes

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [Joint type](../../Statement/Short.lean#L12)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T37_scans_01 / T37 |
| Agent and date claimed | scans, 2026-12-21 |
| Starting revision | `099804ba730072f8d0b708d8de1652fa0e5bd237211e2c0831f40040172b8093` |
| Exact question and method | Count repeated prefix summands for the actual short-row selection, cap attempts on all paths and connect to the Resource draw schedule. |
| Dependencies and their verification status | [T18](T18_random_01.md), [T28](T28_interval_01.md), [T33](T33_coord_20.md), [T36](T36_coord_21.md). Joint replay pending. |

## Claims

The following are **sketches** pending independent audit, transitive axiom checks and both kernel replays. All bounds apply to deterministic runs on *every* tape, with arbitrary integer inputs. These are counts in the [Resource schedule](../../Statement/ResourceSchedule.lean). The claims about work exclude execution time of the proof checker and of Lean evaluation.

| ID | Claim | Label | Key dependencies |
| --- | --- | --- | --- |
| T37-S | For every row of $C$ nonnegative integers, any common tape width $B$, any cap $R$, and any tape, `scan` returns the value of `Interval.pick`. Its prefix sums take at most $C(2+\mathrm{Prefix.width}(C))$ summands and it tests at most $R$ blocks. The same holds for `choose` and `Interval.select` after an arbitrary equivalence from `Fin C`. | sketch | `Random.sample_spec` and `Random.accumulated_spec` |
| T37-C | For all indices visited in these traces the number of summands is the argument of the prefix function. Every partial sum is at most the total. This count includes every visit to the same prefix. | sketch | `counted_eq`, `accounting` and T37-S |
| T37-L | For arbitrary replies, cache, endpoints $l,r$, tape width and cap, `Interval.call` tests at most $R$ blocks and makes at most $\mathrm{clog}_2(r-l)$ interior queries, using natural subtraction. | sketch | `Random.draw_spec` and `Interval.search_run` |
| T37-D | For every `Resource.Input`, tape width, pool, reply function per pair and tape, `measuredRaw` returns exactly `Work.raw` including the interior count, with accumulated charge at most `a.draw`. | sketch | T37-S/L and `Interval.logarithmic` |
| T37-P | Under the same universal quantification, for all codecs and tapes for $N$ iterations, `measuredProgram` returns exactly `Work.program` including the query count, spending at most `a.N * a.draw` on the sampler. | sketch | T37-D and `loop_spec` |

### Counting argument

For a prefix of length $j$ replace the summand at each index by its pair of mass and count. Induction through the range gives $(\mathrm{accumulated}(w,j),j)$ for $j\le C$. The first projection is increasing in the weak sense. Multiplicities of the requested prefix lengths are retained in a list and the charges are summed along the list. An implementation can keep a running counter instead.

The width test computes the total once. If the width is too large, the trace is $[C]$, the result is failure and the attempt count is zero. Otherwise the rejection sampler reads the total once to set its threshold. Its own list of bisection probes follows these two visits in the trace. On rejection the probe list is empty. Each interior probe contributes its actual prefix length, bounded by $C$. The list of probes has length at most $\mathrm{clog}_2 C\le\mathrm{Prefix.width}(C)$. The tested blocks are exactly `Random.sample.blocks`. This accounts even for $C=0$, $R=0$, zero width and a zero total. There is no lower bound on the acceptance probability in T37.

A letter uses the cached total. Induction on the remaining search depth bounds the trace length even with inconsistent replies. One attempted row costs one width guard and the number of blocks actually tested, plus the summed prefix lengths on short rows or the number of calls on letter rows. Each branch returns a result with the original number of interior calls and carries a separate accumulated charge. Rejection includes the just-attempted row and skips all unvisited children. The walk and loop use induction with a fresh state at each recursive invocation. No independence premise enters the work inequalities.

Write $S(v)=v(2+\mathrm{Prefix.width}(v))$, $U=(d+1)^2$, $V=(nd+1)^2$, $j=\mathrm{Prefix.width}(d+2)M$. The pair row, terminal row and at most $n$ increments account for the three scan terms in
$$
D=S(M^2)+S(V)+nS(U)+nj+(2n+2)(R+1).
$$
Each of the at most $n$ letter lookups visits at most $\mathrm{Prefix.width}(d+2)(M-2)$ interior indices with truncated subtraction, bounded by $j$. Together the rows use at most $2n+2$ guards and $(2n+2)R$ block tests. Thus $D$ is the existing `Resource.Input.draw` and $ND$ covers the sampler through the whole loop.

## Attempt history

| Date | Step and outcome | First obstacle and resolution |
| --- | --- | --- |
| 2026-12-21 | Reused the short-row sample trace. Compiled `ShortScan` and `ShortStep`. | A successful-lookup estimate alone misses rejection paths. The sampler specification includes all paths, and the letter routine admits a separate fuel induction. |
| 2026-12-21 | Compiled `ShortWalk`, `ShortDraw` and `ShortLoop`. | The first walk proof used equality after simplification had already reduced the target to True. The first pool proof needed explicit cases on the selected pair and optional table after reducing the outer match. |
| 2026-12-21 | Compiled `ShortCount` and `Short`. | The empty product-valued sum needed an explicit application of reflexivity after simplification. All final development checks were silent. |

## Tightness and cost

The counted versions preserve the corresponding finite program values pointwise. T37 concerns that program's sampling subroutine alone. No new inequality with the mixture, minimax risk or sample thresholds is asserted.

| Test | Existing comparison | Remaining scope |
| --- | --- | --- |
| Finite accuracy | [F1](F1_formal_01.md) compares the mixture with minimax risk. | Statistical accuracy and finite sample implications require separate theorems. |
| Error exponent | F1 controls both lower and upper limits for exponential and linear growth. | No further exponent claim for either grid. |
| Success exponent | [I3](I3_formal_02.md) supplies the exponential-grid gap. The linear-grid floor $1/M$ forces zero lower and upper exponents. | T37 changes neither conclusion and gives no estimator comparison. |
| Endpoint sets | F1 transfers both endpoint sets including boundaries for each growth law. | No rate-set or boundary guarantee follows from work alone. |

For a fixed positive $\gamma$ let $E=\lceil\exp(n\gamma)\rceil$ and $L=\lceil n\gamma\rceil$. In the substitutions below $d,N,R$ retain their full dependence on the chosen grid and input parameters.

| Sampler quantity | Arbitrary $M$ | Exponential | Linear |
| --- | --- | --- | --- |
| Additional interior one-letter calls per draw | $\le n\mathrm{Prefix.width}(d+2)(M-2)$ | $O(nE\log(d+2))$ | $O(n^2\log(d+2))$ |
| Pair scan work per draw | $S(M^2)$ | $O(nE^2)$ | $O(n^2\log(n+2))$ |
| Terminal, increment and guard or trial charges per draw | $\le S(V)+nS(U)+(2n+2)(R+1)$ | Same with $M=E$ | Same with $M=L$ |
| Optimization parameters added by counting | 0 | 0 | 0 |

All these per-draw bounds can be multiplied by $N$. They count short-row summands, interior requests, width checks and block tests. They make no claim about the cost of individual integrals, preparatory table construction, decoding, register updates, bit operations, or memory. The extra trace is for accounting and its storage is outside these counts. Input precision and table correctness matter separately for statistical validity. See [T36](T36_coord_21.md) for the parameter schedule. A polynomial in $M$ can grow exponentially on the exponential grid. Fixed-$M$ dependence on $n$ remains, so this does not answer the bounded analytic size question. There is no impossibility claim.

## Verification and handover

The coordinator published all seven Lean modules at `3830617`.

Every declaration below is in `MinimaxTesting.Work.Short`. The development command was `bash .lake/obj ModuleName` on the [pinned Lean 4.37.0-rc1 environment](../ENVIRONMENT.md). Exit status was 0 and each corresponding `.lake/ModuleName.err` was empty on the final run.

| ID | Module and exact declaration | Check |
| --- | --- | --- |
| T37-S | [ShortScan.scan_spec](../../Statement/ShortScan.lean#L47) | exit 0 |
| T37-S | [ShortScan.choose_spec](../../Statement/ShortScan.lean#L72) | exit 0 |
| T37-C | [ShortCount.counted_eq](../../Statement/ShortCount.lean#L14) | exit 0 |
| T37-C | [ShortCount.accounting](../../Statement/ShortCount.lean#L32) | exit 0 |
| T37-D | [ShortStep.following_spec](../../Statement/ShortStep.lean#L30) | exit 0 |
| T37-L | [ShortStep.call_cost](../../Statement/ShortStep.lean#L52) | exit 0 |
| T37-D | [ShortStep.one_spec](../../Statement/ShortStep.lean#L83) | exit 0 |
| T37-D | [ShortWalk.path_spec](../../Statement/ShortWalk.lean#L25) | exit 0 |
| T37-D | [ShortWalk.word_spec](../../Statement/ShortWalk.lean#L52) | exit 0 |
| T37-D | [ShortDraw.raw_spec](../../Statement/ShortDraw.lean#L28) | exit 0 |
| T37-D | [ShortDraw.drawCost_le](../../Statement/ShortDraw.lean#L53) | exit 0 |
| T37-D | [ShortDraw.draw_spec](../../Statement/ShortDraw.lean#L65) | exit 0 |
| T37-P | [ShortLoop.loop_spec](../../Statement/ShortLoop.lean#L23) | exit 0 |
| T37-P | [ShortLoop.program_spec](../../Statement/ShortLoop.lean#L45) | exit 0 |
| Joint | [Short.guarantees](../../Statement/Short.lean#L29) | exit 0 |

The standalone replay target is `bash scripts/verify.sh theorem Statement.Short MinimaxTesting.Work.Short.guarantees`. A joint target can instead import `Statement.Short` and include its `Guarantees`. Independent audit, axiom list, both replay logs and clean repeat remain pending. Audit should challenge agreement on early flags, the two distinct total evaluations, multiple visits to one prefix and the distinction between measured sampler work and full machine cost.

## Classification replay on 2026-12-21

**Proved within the scope of `Work.Short.Guarantees` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
