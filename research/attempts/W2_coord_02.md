# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W2_coord_02 / W2 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 722fa9d6189265c2eae6b7b4b1d065931afb326a613cb598daa33fc8139383af |
| Exact question and method | Write and independently validate the verified moment and simultaneous grid results only. |
| Dependencies and their verification status | 9b2858b comparison replay and c815492 realization replay, A1 and A2. |

## Claims and history

**W2-M, proved.** Theorem 1 of [the manuscript](../manuscripts/moments.md) is the combined X1 comparison at `9b2858b`. **W2-R, proved.** Theorem 2 is simultaneous grid realization at `c815492`, unchanged at `9b2858b`. See the manuscript proof map and the A1 and A2 review records. Both claims passed the permitted axiom audit and both kernel checks. On 2026-12-21 the coordinator drafted this account of the two results. No numerical evidence, bounded analytical formula or polynomial evaluation claim enters the manuscript.

## Validation

The [referee](V2_referee_02.md) accepted the clarifications at `64169cb`. The coordinator repeated both supplied verification commands in a clean worktree at `9b2858b`. Both targets passed.

The [clean realization repeat](../logs/clean-rates-9b2858b.log) passed at `9b2858b` with 27,196 declarations. The [comparison repeat](../logs/clean-comparison-9b2858b.log) passed with 35,402 declarations. Both repeats used only propext, Classical.choice, Quot.sound. The preprint is validated at `64169cb`.
