# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W6_coord_06 / W6 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | c812568e558eb7eb84134d32e2771dc95201d462eeb9173a8c30553e74962776 |
| Exact question and method | Present the single-draw overlap tests, finite moment enclosure and relative grid guarantees of the certified target. |
| Dependencies and their verification status | MinimaxTesting.Experiment.certified at 18ee791, A5 and A6. |

## Claims, verification and validation

**W6-C, proved.** [The draft](../manuscripts/certificates.md) at `b5db924` covers exactly the overlap, grid and finite enclosure parts of the [verified joint declaration](../../Statement/Certified.lean) and the established [transfer](../../Statement/Synthesis.lean). Theorem mapping is in the draft. No numerical outputs are used. The proof log at `18ee791` has an [excerpt](../logs/certified-18ee791.log) and a [compressed original](../logs/certified-18ee791.log.gz), verified by byte comparison after decompression.

On 2026-12-21 assigned to [V6](V6_referee_06.md). Clean repeat at `119f6cb` queued after the Fourier and precision checks. No evaluation cost theorem is inferred from a finite slot count.

The fresh referee accepted `84f8552` after the approval predicate, precision sufficiency, off-diagonal condition, eventual comparisons and the two replay graphs were clarified. The detached repetition remains pending.

## Validation

The independent repeat at `119f6cb` passed on 2026-12-21. The [log](../logs/clean-certified-119f6cb.log) and [complete compressed output](../logs/clean-certified-119f6cb.log.gz) record the frozen hashes, three standard axioms and 53,564 declarations replayed with both kernels, exit 0. Together with the accepted V6 corrections this validates W6.
