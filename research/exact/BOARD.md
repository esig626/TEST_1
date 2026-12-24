# Shared board · Exact Rényi tensorisation

[Question](QUESTION.md) · [Protocol](../../AGENTS.md) · [Attempt template](attempts/TEMPLATE.md) · [Checks](VERIFY.md) · [Result map](RESULTS.md)

**Open. Stage 1 only.** No attempt claimed, no proof or disproof submitted, no manuscript drafted. The [frozen revision](https://github.com/esig626/TEST_1/commit/3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76) is the reference for every entry.

## Work queue

| Work | Responsibility | State | Owner | Independent review | Records |
| --- | --- | --- | --- | --- | --- |
| C | Construct an explicit recipe for the entire target. | Unclaimed | | | |
| I | Independently test whether every admissible recipe can be excluded. | Unclaimed | | | |
| S | Compare the formal types and all quantifiers with the frozen mathematical question. | Unclaimed | | | |
| A | Challenge each submitted claim, independently recompute evidence and check primary sources. | Waiting for claims | | | |
| K | Check exact types, axioms and both kernel replays for each result. | Waiting for submissions | | | |
| W | Write only from verified evidence and complete the result map. | Waiting for verification | | | |
| V | Fresh context referee review and coordinator reproduction for each preprint. | Waiting for preprint | | | |

## Attempt log

The coordinator gives each attempt its own ID, such as C001 or I001. Before work begins publish a row and a copy of [the template](attempts/TEMPLATE.md) at `attempts/ID.md` in the same commit. The canonical log lives on this branch. Check the remote head before reserving work. Retain every entry, even after failure or supersession. Add a new line for every status change.

| UTC | ID and record | Agent | Scope or claim | Claim label | State | Revision | Reviewer and next action |
| --- | --- | --- | --- | --- | --- | --- | --- |

Claim labels are `conjectural`, `heuristic`, `sketch` and `proved`. A state can be reserved, active, awaiting audit, challenged, dead end, superseded, awaiting replay or verified. A state is never evidence of correctness.

## Avenues and objections

| ID | Attempt | Objection or avenue | Owner | Evidence and reason for disposition | Open action |
| --- | --- | --- | --- | --- | --- |

Fourier methods are excluded by the research scope. This exclusion is not an impossibility result. Record new avenues as they arise. Before closing, have an independent reviewer account for all avenues and unresolved objections.

## Handover

The branch is prepared for the coordinator to check the pinned inputs, replay the statement, reserve independent C, I and S attempts and start the authorised run. Append handovers here with the current revision, state of the checks, outstanding gaps and exact next tasks.

## Reservations · 2026-12-24 06:27 UTC

Research open. Stage 2 authorised. Earlier entries record the state at their original revision.

| UTC | ID and record | Agent | Scope or claim | Claim label | State | Revision | Reviewer and next action |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2026-12-24 06:27 UTC | [C001](attempts/C001.md) | construction | The normalised real binomial recipe satisfies Realises for all orders. | conjectural | reserved | b1ab911c29a3 | audit · Give the formula and Lean finite group, admissibility and order two proofs in Statement/Expansion.lean. Coordinate with C002. |
| 2026-12-24 06:27 UTC | [I001](attempts/I001.md) | obstruction | Impossible via indistinguishable inputs for any countable list of kernels. | conjectural | reserved | b1ab911c29a3 | audit · Test separation for the full class including singular inputs and varying sample size. Record the obstruction or precise failure. |
| 2026-12-24 06:27 UTC | [S001](attempts/S001.md) | audit | The formal quantifiers and definitions match the intended scope subject to an explicitness and methods review. | conjectural | reserved | b1ab911c29a3 | coordinator · Independently map each quantifier and definition to the question. |
| 2026-12-24 06:27 UTC | [A001](attempts/A001.md) | audit | Candidate arguments withstand independent derivation and adverse inputs. | conjectural | reserved | b1ab911c29a3 | coordinator · Rederive first, then compare with C001, C002 and I001. Record objections and counterexamples. |
| 2026-12-24 06:27 UTC | [C002](attempts/C002.md) | coordinator | The real coefficient series has the required extended limit including zero denominator and yields the required integral after summation. | conjectural | reserved | b1ab911c29a3 | audit · Prove the scalar identity, convergence, and assembly in Lean using C001 and the density change of measure. |
