# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | L2_lit_01, L2 |
| Agent and date claimed | lit (evaluation_review), 2026-12-21 |
| Starting revision | `2c59026abdf48ffa9f4e25057970fcfa4f5f85b48d460e7bad82024af7020150` |
| Exact question and method | Independently investigate deterministic polynomial evaluation of the optimized power deficit with an explicit precision scale, from normalized one-observation integral queries. Compare product-distribution approximation and counting methods with oracle lower bounds. |
| Dependencies and their verification status | F1 and X1 as recorded. T2, I1, A3, A4 and I4–7 as prior attempts only. New mathematical claims require separate audit and formal verification. |

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |

Use one label per claim. Choose from `proved`, `sketch`, `heuristic` and `conjectural`. Reserve `proved` for results meeting the [verification requirements](../BRIEF.md#research-procedure).

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |

## Tightness and cost

For a construction or an impossibility claim, use the [four tests](../BRIEF.md#four-tests-of-tightness). Cite claim IDs and distinguish an open question from a proved failure. For the last three rows record both growth laws separately. Include lower and upper limits for the exponents and boundary membership for both sets of rates.

| Test | Full mixture compared with $e_n^\star$ | Proposed bound compared with the mixture and $e_n^\star$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample guarantee for all $n,M$ | | | |
| Decay rate of $e_n^\star$ | | | |
| Decay rate of $1-e_n^\star$ | | | |
| Rates giving $e_n^\star\to0$ and rates giving $e_n^\star\to1$ | | | |

Record the [cost model](../BRIEF.md#computational-usefulness) and the accuracy required of the inputs. Include the costs hidden in auxiliary quantities.

| Quantity | General $n,M$ | $M_n=\lceil\exp(n\gamma)\rceil$ | $M_n=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| Formula size and number of individual observation integrals | | | |
| Free parameters, constraints and optimisation dimensions | | | |
| Total work, precision and memory | | | |

## Impossibility and recovery

For a negative claim, record the class of methods excluded, the retained inputs and permitted operations, the test that fails and the precise incompatibility. Identify what information is lost, what is necessary to recover it and what is known to suffice. For a computational obstruction, give the cost assumption and the lower bound. State exactly which alternatives remain open.

## Independent audit

Record the auditor, independent derivation, attempted disproof, primary references with exact locations, independent code and outputs where relevant, unresolved objections and affected claims.

## Formal verification

Use the [verification commands](../../README.md#verification). Record the exact assertion refuted for a disproof. Add one row per declaration. Include the axiom list, both kernel results and the exit status in the linked log.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |

## Outcome

Give the final disposition, any unresolved steps and links to subsequent attempts. If abandoned, explain precisely why. Preserve the record.

Identify which requirements remain open, what the evidence actually rules out and which approaches survive. Link the next distinct attempt or the verified result that settles this question in the [research avenues table](../BOARD.md#research-avenues). For an interrupted attempt, record the next concrete step and the revision from which to resume.
