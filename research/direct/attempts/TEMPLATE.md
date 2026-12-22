# Attempt record

[Shared board](../BOARD.md) · [Active target](../BRIEF.md) · [Verification](../../../README.md#verification)

Copy this file once per attempt. Replace the title with its ID and question. Preserve the full history, even if the method fails. Link supporting evidence at the revision where it was checked.

## Assignment

| Item | Entry |
| --- | --- |
| Attempt ID, board item and parent attempt | |
| Agent, date and starting revision | |
| Claim publication and independent reviewer | |
| Precise question and connection to the frozen mixture | |
| Admissible inputs, operations, precision and cost model | |
| Assumptions and dependencies with verification status | |

## Mathematical claims

Assign one of `proved`, `sketch`, `heuristic` or `conjectural` to every claim. Append changes with the revision and evidence. Record refutations in the history. Reserve `proved` for claims satisfying the [verification rule](../BRIEF.md#research-procedure).

| ID | Exact statement with quantifiers | Label | Derivation or counterexample | Dependencies | Revision |
| --- | --- | --- | --- | --- | --- |

## Attempt history

| Date and revision | Step or calculation | Outcome | First loss, obstruction or gap | What survives and next action |
| --- | --- | --- | --- | --- |

## Directness, accuracy and cost

Identify the exact mixture expression transformed. Show where the product separates. Track the common weights, both directions, orders per hypothesis, infinite divergences, all extrema and possible zero infimum. Give the error relative to the original bound at both endpoints. State what is unproved.

Record the one observation inputs, dimensions, number of terms and integrals, hidden work, precision, memory and evaluation cost as functions of $n,M,\delta$. For a negative result give the exact negation, which inputs and methods are excluded, why the scope is sufficient and which possibilities remain. For a dead end identify the first failed step and whether a correction is possible.

## Independent audit

| Auditor and revision | Claim ID | Independent derivation and attempts to break it | Primary sources and exact locations | Independent code, inputs and outputs | Objections and disposition |
| --- | --- | --- | --- | --- | --- |

## Verification

| Claim ID | Exact Lean type, module and declaration | Revision, command and tool versions | Transitive axioms | Lean and Lean4Lean logs and exit codes | Scope reviewer |
| --- | --- | --- | --- | --- | --- |

For a numerical claim attach the computation, rigorous error control and independent reproduction. Identify all missing checks. A numerical claim does not prove a universal statement.

## Manuscript and validation

| Preprint and result number | Claim and exact declaration or numerical evidence | Fresh referee and report | Coordinator clean repeat | Corrections, rechecks and verdict |
| --- | --- | --- | --- | --- |

## Disposition and handover

Record the exact result or reason for failure. Link related attempts and the [avenues table](../BOARD.md#research-avenues). Name surviving avenues, open objections, next concrete step, responsible agent and resume revision. Leave unsupported conclusions open.
