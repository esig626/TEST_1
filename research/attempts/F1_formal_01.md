# Attempt record

The frozen finite-sample theorem for arbitrary universes. See the [shared board](../BOARD.md).

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | F1_formal_01 / F1 |
| Agent and date claimed | formal, 2026-12-21 |
| Starting revision | 0110369fe1b93810fab1290862ad7383290cf5b4327971776c61b0d8869afd8a |
| Exact question and method | Prove the full frozen proposition in all universes using rule analysis, finite dimensional minimax, measurable selection, directional Hölder and order two accuracy. |
| Dependencies and their verification status | Frozen Statement, pinned Mathlib, supplied sketch. Verification pending. |

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |

| F1-R | For every frozen experiment and rule the per-label error is one minus the diagonal success, the global and minimax risks lie in [0,1], and the last accuracy inequality holds. | sketch | `Statement.FormalRules` | Statement |
| F1-S | For every experiment there are common weights bounding the weighted success of every rule above by 1 minus the minimax risk. | sketch | `Statement.FormalMinimax`, separating the open lower orthant from the attainable error vectors | F1-R and Mathlib geometric Hahn–Banach |
| F1-D | For every experiment and every dominating probability measure the entire first conjunct of `MixtureTheorem` holds. | sketch | `Statement.FormalDual`, identify the product density on measurable rectangles and split maximizer ties uniformly | F1-S and finite product Fubini |
| F1-H | For each order greater than one, arbitrary two probability measures and a decision with true error bounded by ε in (0,1], its full contribution is at most its selection probability under the auxiliary law. | sketch | `Statement.FormalHolder`, apply extended Hölder to the selection and its complement with each absolute continuity checked separately | F1-R and Mathlib Hölder |
| F1-C | The full frozen mixture converse is at most the minimax risk for all frozen experiments. | sketch | `Statement.FormalConverse`, sum the per-decision bounds after taking each order supremum, then take the weight supremum | F1-H |
| F1-A | For every frozen experiment the full mixture converse is at least one minus the square root of the minimax success. | sketch | Order two at least favourable weights, using a posterior decision rule to control the weighted second moments | F1-S and F1-C |
| F1 | `MinimaxTesting.MixtureTheorem.{u}` for every universe u | sketch | Assemble the preceding claims | F1-D, F1-C, F1-A and F1-R |

Labels remain provisional until both replays, the audit and independent review are complete.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |

| 2026-12-21, 30dd52e | Published F1 claim. | Began direct verification without assumptions on sample space or law. | Toolchain and cache being prepared. | Supplied sketch. |
| 2026-12-21, 7dd9e57 | Wrote rules, convex separation and measured maximization. | Direct Lean elaboration passed, with one deprecated name corrected in the source. | Replay and independent review pending. | F1-R, F1-S, F1-D remain sketches under the brief. |
| 2026-12-21, after 7dd9e57 | Used extended Hölder to avoid any finite-moment premise. | Corrected real and extended power cast directions, direct elaboration passed for F1-H. | F1-C and F1-A under development. | No change to frozen operands or order domain. |

## Tightness and cost

F1 is the frozen benchmark. No tensorization, cost guarantee, or asymptotic theorem is claimed here.

| Test | Full mixture compared with $e_n^\star$ | Proposed bound compared with the mixture and $e_n^\star$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample guarantee for all $n,M$ | F1-C, F1-A and F1-R | No alternative bound | Formal and independent verification pending |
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
