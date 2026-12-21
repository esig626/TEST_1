# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | H2_coord_25 / H2 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | ae739479cbd302f57c48ebe55d882c15f4b7b3b2ba2d620059e51f997e8f6e86 |
| Exact question and method | Map each requirement and attempted route to evidence or unresolved scope, verify local references and record all first and repeat commands. |
| Dependencies and their verification status | Board, manuscripts, A22 and archived verification logs. |

## Checks and history

**Administrative evidence.** There is no new mathematical claim. The [verification index](../VERIFICATION.md) gives the exact arguments, revisions, declaration counts and links to the available logs. Revision identifiers in this checkout are SHA-256. The index uses unambiguous short prefixes, and the log headers contain the full identifiers.

On 2026-12-21 the log audit through `6848414` checked the following fields for every successful target in the index.

* The command line matches the indicated declaration. The reported revision equals `git rev-parse` of the recorded short commit.
* The frozen checksum, all four files, the pinned toolchain, the exact three permitted axioms, Lean acceptance, the independent declaration count and the final exit status were present. The failed Streaming build is separately preserved. Its log is excluded from the evidence.
* For compacted logs, decompressing the lossless file and computing its SHA-256 agrees with the digest in the excerpt.
* The first runs sometimes show unrelated concurrent work. Clean logs have no status entries between the revision and the toolchain line. For targets with a change in checkout ID between the initial and repeat runs, the local source files reachable through explicit `Statement` imports had identical Git blob IDs. The import closures checked contained 9 files for F1, 3 for Realization, 34 for Certified and 13 for RateAndOracle, counting the frozen statement each time.

**Navigation check.** An initial scan covered 3,686 local references. After adding the index and [route decisions](../BOARD.md#decisions-on-partial-and-superseded-routes), the second scan found 3,790 local Markdown references without a missing file, a line anchor beyond the source or an absent local section title. It also checked that every attempt filename appeared on the board. The scan checks targets and line ranges. Semantic correspondence and relevance require the auditors and referees. A release check should repeat the scan after the final manuscripts and reviews.

**Scope.** The [partial-route decisions](../BOARD.md#decisions-on-partial-and-superseded-routes) follow the [independent reassessment](A22_avenues_01.md). Each result is limited to the statement proved at its cited revision, with the corresponding audit and replay. Further results must be assessed separately. The execution target [Resolution](../../Statement/Resolution.lean) at `97fd3c2` and the outstanding repeats are recorded as pending in the index. The initial proof of Computation already passed, and the new papers have independent positive [W11](V11_samplecheck_01.md) and [W12](V12_tapecheck_01.md) reports. Final scope review is still required.

## Independent archive checks

The [index checker](../check-evidence.py) uses Python and Git to check consistency, including the archived commands, hashes, source revisions, protected paths, messages, counts, clean checkout status, completeness and the identity of imported local sources for checks repeated at a different revision. It omits the recorded exit 137 from successful runs. A passing archive check concerns the records only. The proof checker remains the [supplied script](../../scripts/verify.sh).

At `c9226a8` the first check found 21 successful archived outputs and all four expected pending entries. It returned failure as designed. W9 is validated, W10 and W11–12 need their repeats and [Classification](../../Statement/Classification.lean) now includes all Resolution claims. Run `python3 research/check-evidence.py` again when the index is complete.
