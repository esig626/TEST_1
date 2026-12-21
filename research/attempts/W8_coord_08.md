# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W8_coord_08 / W8 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | d8899bedfd6af3ccb95063046ad18a89db3a945772bf8fe222cb78d54349b9cb |
| Exact question and method | Present I5–7 exact scalar query obstruction and finite family recovery with exact access restrictions. |
| Dependencies and their verification status | RateAndOracle at f2b5fa1. |

## Claims, history and validation

**Proved within the mapped scope of I5–7, RateAndOracle second and third conjuncts.** [Manuscript](../manuscripts/exact-queries.md) drafted at `5752cc9` after [the joint replay](../logs/rate-oracle-f2b5fa1.log) at `f2b5fa1`. The source and declaration mapping appears in the draft. No numerical output is used. Mathematical reviews [A6](A6_exact_01.md) and [A7](A7_scope_01.md) apply to the respective components.

Fresh [referee record](V8_referee_08.md). Coordinator clean repetition queued at `4a2bb88` with `bash scripts/verify.sh theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` in the pinned environment. Validation pending.

The fresh referee accepted the revised manuscript at `b30b89c`. The deterministic access model, early stopping, strict separation for small ratios and the fixed tie convention were clarified. Clean validation pending.

**Validated 2026-12-21.** The coordinator independently repeated the command above at detached revision `4a2bb88`. All frozen checks passed. The axiom list was `[propext, Classical.choice, Quot.sound]`. Lean accepted, and Lean4Lean replayed 33,114 declarations with exit 0. See the [excerpt](../logs/clean-rate-oracle-4a2bb88.log) and [complete output](../logs/clean-rate-oracle-4a2bb88.log.gz). No outstanding referee objection.
