# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W5_coord_05 / W5 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 4ec048da39c42d6bea7f7fa2c0ecc0cad6f50b5221b535a28ccf51d81939bd02 |
| Exact question and method | Write and validate a manuscript on finite additive precision, exact boundary decisions and family-specific recovery. |
| Dependencies and their verification status | I4, verified at 2c59026 and audited by A5. |

## Claims and history

**W5-P, proved.** The three results of [precision.md](../manuscripts/precision.md) are exactly the finite oracle statements in [I4](I4_precision_01.md), verified in [both kernels](../logs/precision-2c59026.log) at `2c59026` after [A5](A5_oracle_01.md). Initial draft `cce7e0a` on 2026-12-21. The negative statements allow arbitrary positive tolerances but require correctness against all admissible reply tables. The recovery result supplies an exact zero flag on the witness family only. There are no empirical inputs.

## Validation

Fresh context referee [V5](V5_referee_05.md) accepted the revised manuscript at `8bd6b0e` after four corrections. The independent [clean rerun](../logs/clean-precision-2c59026.log) at `2c59026` passed on 2026-12-21 with 28,011 declarations, only the three permitted axioms, both kernels and status 0. W5 validated.
