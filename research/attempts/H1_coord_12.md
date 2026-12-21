# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | H1_coord_12 / H1 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 8e2dbe4e95df042c43fb480fb2f5083152b68688efb6b634cbbd22ea608622c8 |
| Exact question and method | Prevent repeated Lake module-system warnings from consuming memory during deep proof builds, without changing pins, statements or either verification kernel. |
| Dependencies and their verification status | Existing project modules. All original source revisions remain available for independent validation. |

## Attempt history and evidence

On 2026-12-21 the first Streaming build at `89c35fb` emitted gigabytes of repeated import warnings and was [killed with status 137](../logs/streaming-89c35fb-exit137.log). The [verification command](../../scripts/verify.sh) did not reach the axiom check. **Heuristic.** Repeated propagation of the same warning through a deep import graph inflated memory use. The diagnostic originates in the pinned Lake source `src/lean/lake/Lake/Build/Module.lean`, function `fetchImportInfo`, lines 469–477. An exit status alone does not identify the cause of a kill.

At `e6d5475` the contiguous Mathlib imports in 35 nonfrozen proofs were routed through [29 small public import modules](../../Statement/Imports). A byte comparison tested every changed proof against `807b689`. For each changed import, inline the corresponding module at `e6d5475`, remove its initial module header and strip the public qualifier on each import. All 35 files then matched. No theorem text, project version, frozen file or verification command changed. [A11](A11_cost_02.md) also examined the change. In a new detached worktree on the same Pi, the Streaming build completed all 6,630 jobs with one worker and proceeded to export. No warning filter was applied.

## Outcome and checks

Engineering recovery only. No mathematical claim or change to either cost model. Retain the original revisions for manuscript rechecks and run `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` at `e6d5475` for T9–12. Record complete outputs and kernel verdicts separately in the [queue](../BOARD.md#active-verification-queue). Keep proof files importing Statement. Future Mathlib dependencies can use the same public import convention. The evidence does not guarantee memory sufficiency for every future module.
