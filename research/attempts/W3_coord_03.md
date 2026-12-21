# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W3_coord_03 / W3 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 6eb13a80564a6bebc6ca79090cf6980cd7e184ad0455e31962db92b71b150c9a |
| Exact question and method | Write and validate a manuscript covering I3-F,R,O,L only. |
| Dependencies and their verification status | I3 accepted by both kernels and reviewed by A3 and A4. |

## Claim and history

**W3-G, proved.** The three theorems of [the preprint](../manuscripts/mixture-gap.md) state I3-F/R/O/L. See [I3](I3_formal_02.md) for the individual declarations, scope, and independent mathematical audits at the code in `722fa9d`. On 2026-12-21 the coordinator wrote a first draft at `d3c1dae` after the [joint replay](../logs/gap-722fa9d.log). No numerical claims. The obstruction allows unbounded processing of the entire optimized scalar table. It cannot rule out richer summaries.

## Validation

The [fresh referee](V3_referee_03.md) flagged an ambiguous abstract and asked for an explicit rule on impossible samples. The revision at `7621da7` specifies nonnegativity and completes the description of the decoder. Both corrections were accepted. On 2026-12-21 the coordinator repeated `bash scripts/verify.sh theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` from a clean detached checkout of `722fa9d` with the [pinned toolchain](../ENVIRONMENT.md). The [repeat](../logs/clean-gap-722fa9d.log) passed all frozen checks, the standard three-axiom audit, the Lean kernel and the independent replay of 34,401 declarations. Exit 0. Validated within the scalar-information scope.
