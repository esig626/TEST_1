# Shared board for direct mixture tensorisation

[Active brief](BRIEF.md) · [Frozen definition](../../Statement.lean#L87-L118) · [Attempt template](attempts/TEMPLATE.md) · [Verification](../../README.md#verification)

**Open. Research in progress.** The [Plan B archive](../BOARD.md) refers to a separate question. Its completion verdict does not apply to this board.

## Claiming work

Use this board on `research/direct-mixture-tensorisation`. Read the latest revision before claiming. Send the coordinator a work item, agent identity, proposed method and starting revision. The coordinator assigns a unique attempt ID, copies [the template](attempts/TEMPLATE.md) to `attempts/<ID>.md` and publishes the row and file together before the attempt starts. Serialise updates and retain other agents' entries. A private branch alone does not reserve work.

Use one record for each distinct attempt, including audits and failed approaches. Append changes, objections, replies and handovers. Link the original attempt when reopening a question. Label each mathematical claim `proved`, `sketch`, `heuristic` or `conjectural`. Track assignment and review status separately. No agent reviews its own result.

## Work available

| Item | Task | Evidence needed | State |
| --- | --- | --- | --- |
| D0 | Coordinator and independent scope reviewer agree the exact Lean target and permitted computations for both sides | Explicit quantifiers, definition of admissibility, revision and independent comparison with the brief | Assigned |
| D1 | Construct a direct tensorisation of the full mixture | Derivation from the frozen constraint, tightness and complete cost accounting | Assigned |
| D2 | Independently try to disprove existence under the same conditions | Exact negation covering all admissible constructions and the allowed accuracy | Assigned |
| D3 | Independently audit each claim, including failed routes | Derivation, attempted refutation, literature locations, independent computation where applicable | Awaiting claims |
| D4 | Formalise and verify each surviving proof or disproof | Lean type, dependency audit and both kernel logs | Awaiting claims |
| D5 | Draft the verified results | Theorem map and numerical evidence where applicable | Awaiting verification |
| D6 | Referee each preprint in fresh context and repeat verification | Referee reports, coordinator logs and resolved objections | Awaiting manuscript |
| D7 | Independently check for missed avenues and review the final scope | Disposition of every route and a verdict against the full brief | Open |

At launch, start D1 and D2 with different agents in parallel. Use D0 to keep the proposition and its negation aligned. Record any provisional assumptions until D0 is complete. Repeat D3 to D7 as new work appears.

## Claims and attempts

| ID and record | Work item | Agent | Date and base revision | Claim IDs and labels | State and next action | Independent reviewer |
| --- | --- | --- | --- | --- | --- | --- |
| [D0-01](attempts/D0-01.md) | D0 | coordinator | 2026-12-22, 5e18339 | schema only | Compare [Target](../../Statement/Direct/Target.lean) and its negation against full scope. Concrete semantics pending. | scope |
| [D1-01](attempts/D1-01.md) | D1 | construction | 2026-12-22, 5e18339 | 01a–d sketch | Clipped Fourier inversion. Uniform stopping and joint cost unresolved. | D3-04 |
| [D2-01](attempts/D2-01.md) | D2 | impossibility | 2026-12-22, 5e18339 | I1–6 sketch | Finite output obstruction only. Continue with D2-02. | D3-04 |
| [D1-02](attempts/D1-02.md) | D1 | coordinator | 2026-12-22, 30661d8 | Pending | Use the characteristic function of log densities and zero counts. Formalise sufficiency for both divergences and an exact analytical transform with separate cost review. | pending D3 |
| [D3-01](attempts/D3-01.md) | D3 | coordinator | 2026-12-22, 547a3f1 | Pending | Audit the requested sources, Sibson and product restrictions. Follow connections to transform inversion. | second reading pending |
| [D3-02](attempts/D3-02.md) | D3 | coordinator | 2026-12-22, 01b81f3 | Pending | Audit the supplied fixed-mixture checks including the cell obstruction. Track the effect of optimisation. | second reading pending |
| [D3-03](attempts/D3-03.md) | D3 | coordinator | 2026-12-22, d396206 | Pending | Audit the tangent restriction for both directions. Test whether the loss admits a signed residual correction. | second reading pending |
| [D3-04](attempts/D3-04.md) | D3 | scope | 2026-12-22, 2dc6d5d | Pending | Audit D1-01 and D2-01 independently. Check the supplied diagnostics and primary references independently of the coordinator. | independent of D1 and D2 |
| [D1-03](attempts/D1-03.md) | D1 | construction | 2026-12-22, 20d1f41 | Pending | Test convexity and duality for the order optimisation after D1-01. Control the cost of the fully optimised constraint. | pending independent audit |
| [D2-02](attempts/D2-02.md) | D2 | impossibility | 2026-12-22, 9fe9d5f | Pending | Investigate reverse-branch discontinuities and whether they survive common optimisation and arbitrary support and moment queries. | pending D3 |
| [D4-01](attempts/D4-01.md) | D4 | coordinator | 2026-12-22, c78907b | Pending | Verify D1-02 in Lean. Start with a sufficient statistic and an exact transform, then give explicit inversion and accounting. | scope and later fresh auditor |
| [D1-04](attempts/D1-04.md) | D1 | construction | 2026-12-22, 9cd072a | Pending | Control forward tails at boundary weights with order slack. Seek certified termination for D1-03. | pending separate D3 |
| [D2-03](attempts/D2-03.md) | D2 | impossibility | 2026-12-22, ac9dcdf | Pending | Test D2-02 under convergence of joint data and all one-observation pair moments. Seek continuity or a surviving obstruction. | pending D3 |

## Research avenues

Keep this list open to new methods for the same mixture. Log every distinct route and its first loss. Each surviving route needs an owner and a next step. Do not mark a route settled merely because a related method failed.

| Avenue | Question to settle | Status | Attempts, evidence and next step |
| --- | --- | --- | --- |
| Exact | Can the original constraint or its optimised value be expressed exactly through individual observations? | Open | D1 to identify the direct identity and show the dependence on $n$ |
| Controlled approximation | Can the original optimised value be recovered to any requested relative accuracy at both endpoints? | Open | D1 to track errors through the full constraint and infimum |
| Impossibility | Can both forms of direct tensorisation be ruled out under the same model? | Open | D2 to state the precise negation and test all permitted inputs |

## Independent checks and manuscript register

Add one row per claim or numerical result. Link referee reports and check logs at the recorded revision. Link all repeat runs and corrections. A manuscript may reference only verified mathematical results or explicitly certified computations.

| Claim and attempt | Auditor and literature | Independent code and evidence | Lean module, declaration and revision | Axiom audit and both replays | Preprint and theorem number | Fresh referee | Coordinator repeat and verdict |
| --- | --- | --- | --- | --- | --- | --- | --- |

## Closure review

Follow the [persistence rule](BRIEF.md#persistence-and-closure). The coordinator keeps this review open until the record supports every item.

- [ ] A fresh reviewer challenged common assumptions, checked the literature and recorded any overlooked avenues. Every one has been pursued or settled by a general result.
- [ ] Every attempted route, including dead ends, has a linked record, a precise disposition and independent scrutiny.
- [ ] An independent reviewer checked the formal claim against the original optimisation, direct derivation, accuracy and cost model. No substitute converse or narrower class was accepted.
- [ ] A verified construction or a verified impossibility theorem meets the entire brief. Link the exact declaration and evidence.
- [ ] Every manuscript has a theorem map, fresh referee decision, clean coordinator repeat and no unresolved objections.

## Handover

Prepared from `aa8db68`. The frozen files and Plan B are preserved. No attempt is claimed. On authorisation, check the frozen inputs and verification tools, publish the D0, D1 and D2 assignments and start the independent work. If interrupted, append the revision, owner, unresolved objections, viable routes and next concrete action here. Keep the problem open until the [closure conditions](BRIEF.md#persistence-and-closure) are met.
