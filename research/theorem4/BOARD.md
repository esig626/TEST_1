# Shared research board · Theorem 4(i)

[Brief](BRIEF.md) · [Frozen statement](../../Statement/Theorem4/Target.lean) · [Attempt template](attempts/TEMPLATE.md) · [Verification](../../README.md#verification)

**Authorised on 2026-12-22. The problem is open.** The user explicitly authorised commencement on research/theorem-4-converse at the remote tip a50177a62f0e35683c5ae963887ddf87ada921ae0eecced647636fb151b42351. Work is limited to Theorem 4(i). Push progress on this branch alone. A draft pull request waits for validated resolution. Do not merge.

The coordinator fetched, switched the clean existing checkout, pulled with fast forward only, read the six required documents and confirmed the freeze and started the definition replay using the installed toolchain. The initial setup and inspection notes below are historical.

The only objective is to tensorise the converse probability in Theorem 4(i), preserving its lower limit guarantee. All entries below concern that question.

## Setup record

| Item | State |
| --- | --- |
| Parent | [Direct mixture archive at e549c6d](https://github.com/esig626/TEST_1/commit/e549c6d7ad64f6187656815d4442990ac0ee0f678d556ef4509c54c371c0f0cb) |
| Freeze | [006be7b](https://github.com/esig626/TEST_1/commit/006be7b71aacbb22f820b345e52a63edc265e5af4c25d6be462ec4cfd348296e) · [checksums](FROZEN.sha256) |
| Lean type | `MinimaxTesting.Theorem4.Target.{u}` or its literal negation |
| Definition check | [Statement log](logs/statement.log) · Lean and Lean4Lean · 24,917 declarations · exit 0 |
| Scope review | Unassigned, awaiting authorisation |
| Attempts, mathematical claims, results, manuscripts | None |

The log checks the definition and dependencies only. No construction or impossibility claim has been submitted.

## Opening and claiming work

After the user expressly starts research, the coordinator records the instruction, date and starting revision here. Allocate the next unused ID of the form `T4-001`. A claimant states one precise question and names a different auditor. Publish the board entry and `attempts/T4-001.md` copied from the template in one commit. Confirm publication before work begins. Serialise concurrent changes, fetch the latest board and preserve every earlier entry.

The first assignment checks the frozen scope. Construction and attempts to refute that same target follow. Each must address an identified clause of the frozen statement. No quota and no separate research projects.

## Attempts

| ID and record | Question and target clause | Owner | Starting revision | Independent auditor | Work status | First gap or outcome | Next action |
| --- | --- | --- | --- | --- | --- | --- | --- |
| [T4-001](attempts/T4-001.md) | Does the frozen proposition plus the brief match the supplied Theorem 4(i) question? · Target and separate cost requirements | scope | 2c93d20 | coordinator | closed | No discrepancy found with combined gates | Carry costs separately |
| [T4-002](attempts/T4-002.md) | Which checked Fourier declarations on the two previous branches transfer to this scalar tail? · Pointwise and QueryBudget | coordinator | 695d30a | scope | under review | Smooth tests require a boundary correction | Independent audit |
| [T4-003](attempts/T4-003.md) | What do primary sources establish for scalar inversion and finite approximation of convolution tails? · Pointwise, Preserves and costs | literature | 695d30a | adversary | active | Initial quantiles require justification | Complete primary source checks |
| [T4-004](attempts/T4-004.md) | What lower bounds in the literature apply to arbitrary adaptive nonnegative integral queries? · Negation of Target | adversary | 695d30a | literature | active | Tolerance lower bounds have narrower scope | Check exact model |
| [T4-005](attempts/T4-005.md) | What atom-sensitive bounds exist for sums via concentration and finite weighted grids? · Preserves and QueryBudget | coordinator | 621cc95 | scope | under review | No uniform concentration estimate from these sources | Independent source check |
| [T4-006](attempts/T4-006.md) | Do the Fourier and concentration records survive an independent source and endpoint check? · T4-002 and T4-005, Pointwise | scope | 7953903 | coordinator | claimed | Pending | Challenge the transfer and finite cost conclusions. |
| [T4-007](attempts/T4-007.md) | Can a certified finite adaptive distribution approximation preserve the exact optimised guarantee? · All four clauses of Target | literature | 7953903 | adversary | claimed | Pending | Investigate construction including pair uniformity and total cost after literature and statement checks. |
| [T4-008](attempts/T4-008.md) | Can indistinguishable laws force loss even after optimisation for arbitrary exact adaptive plans? · Literal negation of Target | adversary | 7953903 | literature | claimed | Pending | Test a disproof preserving all quantifiers after literature and statement checks. |
| [T4-009](attempts/T4-009.md) | Can Pointwise alone yield the frozen finite inequality via the original decision kernel in Lean? · FiniteConverse | scope | 7953903 | coordinator | claimed | Pending | Formalise in Finite.lean after survey and statement checks. |
| [T4-010](attempts/T4-010.md) | Can an optimized atom obstruction or a scale-adaptive construction resolve the exact model? · Preserves and full target | coordinator | 7953903 | scope | claimed | Pending | Analyse the common-Q requirement and exact information after the survey and checks. |
| [T4-011](attempts/T4-011.md) | Do the lower bound sources actually constrain exact adaptivity? · T4-004, negation of Target | literature | 935f712 | coordinator | claimed | Pending | Independently check source locations and assumptions. |
| [T4-012](attempts/T4-012.md) | Are the scalar approximation source claims correct and complete? · T4-003, constructive scope | adversary | 935f712 | coordinator | claimed | Pending | Read primary sources and test claimed hypotheses. |

Use work statuses `claimed`, `active`, `blocked`, `dead end`, `under review` or `closed`. Retain every dead end and explain what it rules out. Work status is independent of the mathematical label.

## Claims and objections

| Claim ID and attempt | Exact statement | Label | Evidence and revision | Auditor | Objection or counterexample | Resolution |
| --- | --- | --- | --- | --- | --- | --- |
| T4-001a–c | Reference, family and separate gates align with the supplied condition | sketch | 006be7b, T4-001 | coordinator | Null sets, shared Q and exact replies tested | No scope blocker found |
| T4-002a–b | Scalar smooth-test inversion transfers, direct indicator substitution fails | sketch | 9b1a442, T4-002 | scope | Endpoint atom | Audit pending |
| T4-005a–b | Concentration and trimming results alone lack uniform input discretisation | sketch | 9b1a442, T4-005 | scope | Degenerate laws and rounding | Audit pending |

Use exactly one of `proved`, `sketch`, `heuristic`, `conjectural`. Append changes to the history. A refutation is an outcome, and any proof of it is a separate claim subject to the same checks.

## Verification and independent audit

| Claim | Lean declaration and type | Revision and commands | Axioms | Lean and Lean4Lean logs | Independent derivation, code and sources | Verdict |
| --- | --- | --- | --- | --- | --- | --- |

## Writing and validation

| Preprint and revision | Result to proof map | Numerical evidence | Fresh referee and report | Coordinator clean rerun | Objections and decision |
| --- | --- | --- | --- | --- | --- |

## Handover

The current stopping point is inspection. No attempt IDs are allocated. During an authorised run, append the latest revision, unresolved objections, routes still open, reasons for closing any routes and the next concrete action. The [closure rule](BRIEF.md#persistence-and-closure) applies even if all current approaches fail.


2026-12-22 · Inspection hold lifted by the user. First assign independent scope review.

2026-12-22 · Scope review accepted for research. Use the original type and separate positive cost obligations. See T4-002 through T4-005 for prior results and their limits.
