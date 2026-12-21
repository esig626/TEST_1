# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W4_coord_04 / W4 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 2f12916fb73945a0edb734811ff814839b337459f5f48695a3dcbf0a2b37781f |
| Exact question and method | Write and validate the single-draw Fourier criterion and its finite and asymptotic implications. |
| Dependencies and their verification status | Synthesis at 01d1a31 and F1, joined replays complete, A4 reviewed. |

## Results and history

**W4-F, proved.** The five results in [fourier.md](../manuscripts/fourier.md) are mapped there to [the joint replay target](../../Statement/Synthesis.lean) and its proof dependencies, including finite comparisons, all limit tests, countable assignments, finite sample sets and conditional score stability. See [X2](X2_coord_02.md), [P1](P1_coord_01.md), [R1](R1_coord_02.md), [A4](A4_fourier_01.md) and [replay](../logs/synthesis-01d1a31.log). First draft `754c56b` prepared 2026-12-21. No claim of polynomial cost or numerical evidence. Formula size and the continuous scalar input requirement are described explicitly.

## Validation

The [fresh review](V4_referee_04.md) accepted `c0917dd` after clarifying intermediate limits for growing label counts, the scope of integration, the majorant and qualified names. The independent [clean repeat](../logs/clean-synthesis-01d1a31.log) at `01d1a31` passed on 2026-12-21 with the three permitted axioms, both kernel replays, 53,521 declarations and status 0. The [complete output](../logs/clean-synthesis-01d1a31.log.gz) was compressed losslessly and compared byte for byte. W4 validated. The initial replay at that revision had only an unrelated untracked precision source and an audit note. No frozen or supporting Lean module had uncommitted changes.
