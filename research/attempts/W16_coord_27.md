# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W16_coord_27 / W16 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | eaf4e54093b6969ff76dfd545c80946858e56d460197fb31edeff48a2ba06ab3 |
| Exact question and method | Present the verified mathematical answer in one place and trace every statement to its proof and paper. Append new claims only after their first complete replay. |
| Dependencies and their verification status | W1–12 verified. Classification cannot be cited as proved until accepted by both kernels. |

## Scope of the draft

The [overview](../RESULTS.md) is a synthesis of existing results. Its [proof table](../RESULTS.md#formal-evidence) gives the declarations and source revisions. See the [verification index](../VERIFICATION.md) for commands, versions, checks and original logs, including replays at identical sources. There are no numerical experiments or claims of priority.

**Proved in the cited scopes.** W1, W3, W4 and W7 supply the four comparisons, two growth laws, boundary and failure-of-convergence results and the finite implications. W2, W5 and W6 provide the linked alternatives, precision limitation and recovery. No general claim about arbitrary access to real numbers or cost of computing integrals is intended.

The first draft at this stage omits any conclusions from the pending classification. Extend it only after the full verification target passes. Fresh review follows completion of the draft.

## Expanded overview

**Proved within the mapped scopes.** The first draft at `a667a40` preceded the joint verification. The [accepted joint declaration](../../Statement/Classification.lean) at `c81c698` now supports the two-grid inverse classification, order tests, arithmetic and sampling claims. Its [log](../logs/classification-c81c698.log) gives the printed revision and 55,477 checked declarations. The [evidence table](../RESULTS.md#formal-evidence) identifies every target. Only the proved access models are used. Machine performance and unproved sketches are excluded.

Independent review uses [A25](A25_gridcheck_01.md) and [A27](A27_coverage_01.md) in addition to the underlying reviews for each existing manuscript. The clean repeat for Classification is in progress. A fresh overview referee is required.

## Final validation

**Validated 2026-12-21.** The [independent referee](V16_overviewcheck_01.md) accepted the manuscript at `492c167`. The coordinator reran `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` at detached clean revision `c81c698` in the [pinned environment](../ENVIRONMENT.md). Both frozen checks passed. The transitive audit reported `[propext, Classical.choice, Quot.sound]`. Lean accepted and Lean4Lean replayed 55,477 declarations with exit 0. See the [clean log](../logs/clean-classification-c81c698.log). The [verification index](../VERIFICATION.md) records the repeats for the other cited targets. No open referee objections remain in the stated scope.
