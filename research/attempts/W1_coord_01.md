# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W1_coord_01 / W1 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 0f1964511937a90b0908a8a6b9433607ca073a3a5dc793318c04696287a72f47 |
| Exact question and method | Write the verified F1 proof with exact declaration and source map. Arrange fresh refereeing and clean validation. |
| Dependencies and their verification status | F1 replay passed, independent A2 review complete. |

## Claim and history

**W1-F, proved** via [F1](F1_formal_01.md). This manuscript presents the original theorem only. On 2026-12-21 the coordinator checked the exact source map, replay output and A2 objections before preparing the [manuscript](../manuscripts/mixture.md). Its proof uses the posterior square argument of the Lean proof. It makes no novelty claim and introduces no numerical results.

## Validation

The [fresh referee](V1_referee_01.md) checked the proof, scope and primary sources. Revision `1ea29c1` clarifies identification of a label even for coincident laws and avoids implying primal attainment. The referee accepted the correction. A [clean worktree repeat](../logs/clean-f1-9b2858b.log) at `9b2858b` passed the exact-type check and both kernels, exit 0, with the same three axioms and 34,981 declarations. The slow-declaration message is timing information. There is no unresolved objection. This validates the starting theorem manuscript only.
