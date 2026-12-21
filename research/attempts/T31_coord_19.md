# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T31_coord_19 / T31 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 9dae4ff1d25ad2f4d9e837625e78a3912d96663d3a73086def1ca519372939c1 |
| Exact question and method | Verify a polynomial precision screening method preserving tests 2–4 even when an unbounded one-draw scale precludes uniform finite relative accuracy. |
| Dependencies and their verification status | C1 overlap, T27 positive branch, X2 extended exponents and interim A17 suggestion. |

## Claims and history

**T31-S, sketch.** At `abf7ed4` set $b=\mathrm{width}(4M)+n^2+s$ and $\delta=2^{-b}$. [Screen all distinct pairs](../../Statement/PilotScreen.lean) by one-draw overlap estimates to absolute error $\delta$. Any reply greater than $2\delta$ certifies overlap at least $\delta$, enough for T27. Otherwise $r\le3(M-1)\delta<2^{-n^2-s}$ by the W6 row bound. Report zero in that case and retain the upper certificate. For any finite question take $2^{-s}\le\min(\varepsilon,1-\varepsilon)$, which certifies reliability and rules out near-certain error on quiet cells. For a tolerance-independent score take $s=0$.

**T31-L, sketch.** For every sequence with $m(n)\to\infty$ and eventual Screened comparisons, take the Approved witness $x$ on which $y=x$ or $y=0$ and $r\le2^{-n^2}$, the [limit theorem](../../Statement/PilotLimits.lean) preserves all W4 asymptotic claims. On quiet cells take x equal to the true analytical Fourier bound as a witness only. The [error exponent argument](../../Statement/PilotDecay.lean) uses a threshold strictly between any putative pair of unequal lower or upper limits. Both exponents exceed that threshold eventually at every change, since the smaller one is at least $n\log 2$. This also handles infinity. For correct decisions $1-x\le1-y\le2(1-x)$ eventually. The ordinary difference tends to zero by squeezing.

## Tests and cost

At positive quiet risk, returning zero fails test 1. Keep this separate from the deterministic T of W4 and T27 with scale. T31 preserves tests 2–4 including lower and upper limits and all boundaries on both paths for every eventually screened array. The original mixture's exponent gap is recorded in [I3](I3_formal_02.md). T31 does not close the W5 obstruction to test 1 at bounded additive precision.

Outside any oracle implementation, the pilot uses $M(M-1)$ comparisons and at most as many scalar queries, with $O(n^2+\log M+s)$ bits per fixed-point answer. It can retain one witness. Calls grow as $O(e^{2n\gamma})$ or $O(n^2)$ respectively. Substitute this b into [T27](T27_coord_17.md) before each growth law. At fixed confidence parameter and s it grows quadratically in n on either path. There is no new optimization or product query. Coupling and implementation remain separate from the deterministic path implication.
## Formal verification and outcome

| Exact type and proof | Revision | Formal command | Review |
| --- | --- | --- | --- |
| [`Pilot.screen`](../../Statement/PilotScreen.lean) | `abf7ed4` | `bash scripts/verify.sh theorem Statement.PilotScreen MinimaxTesting.Pilot.screen` | [A18](A18_order_01.md) |
| [`Pilot.screened_grids`](../../Statement/PilotLimits.lean) | `abf7ed4` | `bash scripts/verify.sh theorem Statement.PilotLimits MinimaxTesting.Pilot.screened_grids` | [A18](A18_order_01.md) |

Local Lean build passed with [pinned tools](../ENVIRONMENT.md). A joint target is planned to avoid duplicating the large export. Independent audit, transitive axiom checks and two-kernel replay remain pending. No impossibility conclusion.

## Classification replay on 2026-12-21

**Proved within the scope of `Pilot.ScreenClaims and Pilot.GridClaims` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
