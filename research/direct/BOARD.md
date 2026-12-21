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
| [D0-01](attempts/D0-01.md) | D0 | coordinator | 2026-12-22, 5e18339 | 9cd072a schema only | Schema reviewed. Concrete access and cost semantics and negative coverage open. | scope |
| [D1-01](attempts/D1-01.md) | D1 | construction | 2026-12-22, 5e18339 | 01a–d sketch | Clipped Fourier inversion. Uniform stopping and joint cost unresolved. | D3-04 |
| [D2-01](attempts/D2-01.md) | D2 | impossibility | 2026-12-22, 5e18339 | I1–6 sketch | Finite output obstruction only. Continue with D2-02. | D3-04 |
| [D1-02](attempts/D1-02.md) | D1 | coordinator | 2026-12-22, 30661d8 | T1 sketch | Exact transformed law. Replace implicit inverse via D1-05. | D3-05 |
| [D3-01](attempts/D3-01.md) | D3 | coordinator | 2026-12-22, 547a3f1 | L1 sketch | Source audit. Verdú equation locator indirect. | D3-04 |
| [D3-02](attempts/D3-02.md) | D3 | coordinator | 2026-12-22, 01b81f3 | B3 sketch | Fixed mixture loss and a completion with equal optimised values. | D3-04 |
| [D3-03](attempts/D3-03.md) | D3 | coordinator | 2026-12-22, d396206 | C2 sketch | Optimised product tangents have strict residuals in both directions. | D3-04 |
| [D3-04](attempts/D3-04.md) | D3 | scope | 2026-12-22, 2dc6d5d | A1 B1 B2 C1 sketch | Reviewed 01a–d and I1–6. Clipping can cost exponentially even at fixed M. | D3-01 to D3-03 |
| [D1-03](attempts/D1-03.md) | D1 | construction | 2026-12-22, 20d1f41 | 03a–d sketch | Conditional grid reduction. Exponential weight search and inner estimates remain. | pending D3 |
| [D2-02](attempts/D2-02.md) | D2 | impossibility | 2026-12-22, 9fe9d5f | J1–4 sketch | Total variation obstruction. Check the numerical side conditions and derivatives. | D3-06 |
| [D4-01](attempts/D4-01.md) | D4 | coordinator | 2026-12-22, c78907b | T1 sketch | 82dd235 built. Axiom audit and kernel replays running. | D3-05 |
| [D1-04](attempts/D1-04.md) | D1 | construction | 2026-12-22, 9cd072a | 04a–d sketch | Single-scale support test. Query and enumeration cost unresolved. | D3 pending |
| [D2-03](attempts/D2-03.md) | D2 | impossibility | 2026-12-22, ac9dcdf | K1–3 sketch | TV and pairwise moment discontinuity. Mixture moments survive. | D3-07 |
| [D3-05](attempts/D3-05.md) | D3 | scope | 2026-12-22, 82dd235 | T1 sketch | Exact type at 82dd235 confirmed. Inverse not costed. | D4-01 audit |
| [D3-06](attempts/D3-06.md) | D3 | coordinator | 2026-12-22, d00e1e3 | J-audit sketch | Independent integer certificates and full-weight checks of J1–4. | D2-02 audit |
| [D1-05](attempts/D1-05.md) | D1 | coordinator | 2026-12-22, de3f8e3 | T2 sketch | Explicit Fourier formula accepted by scope. Full cost open. | D3-11 |
| [D2-04](attempts/D2-04.md) | D2 | impossibility | 2026-12-22, a0b0fd8 | L1–3 sketch | Two draws, fixed one-law mixture moment convergence. Richer tests survive. | D3-09 |
| [D3-07](attempts/D3-07.md) | D3 | scope | 2026-12-22, f44231b | K1–3 sketch | Independent script and audit. | D2-03 audit |
| [D3-08](attempts/D3-08.md) | D3 | scope | 2026-12-22, 30a07f9 | 03a–d sketch | Checked margins at both endpoints. Inner enclosures still required. | D1-03 audit |
| [D4-02](attempts/D4-02.md) | D4 | coordinator | 2026-12-22, fbb5126 | T2 sketch | 93d07b3 built. Axiom audit and kernel checks underway. | D3-11 |
| [D4-03](attempts/D4-03.md) | D4 | construction | 2026-12-22, 9a88e5e | E1 sketch | 93d07b3 built as T2 dependency. | D3-11 |
| [D2-05](attempts/D2-05.md) | D2 | impossibility | 2026-12-22, 5e6dd99 | N1–4 sketch | Computable law descriptions and non-effective single-letter tests distinguished. | pending D3 |
| [D3-09](attempts/D3-09.md) | D3 | scope | 2026-12-22, 8438002 | L1–3 sketch | Independent integer checks. Scope restriction remains. | D2-04 audit |
| [D3-10](attempts/D3-10.md) | D3 | scope | 2026-12-22, 547b18a | 04a–d sketch | Rational repair accepted. Enumeration and unbounded oracle remain. | D1-04 audit |
| [D1-06](attempts/D1-06.md) | D1 | construction | 2026-12-22, ee4f47a | 06a–e sketch | Finite-alphabet evaluation and log-cell approximation. Check M dependence. | D3-13 |
| [D3-11](attempts/D3-11.md) | D3 | scope | 2026-12-22, 93d07b3 | E1 T2 A2 sketch | Identity scope accepted, access and truncation still under review. | D1-07 for A2 |
| [D4-04](attempts/D4-04.md) | D4 | impossibility | 2026-12-22, eb933dc | S1–3 sketch | 37968fc checked for type. Requires Tests and hnum. | D3-14 |
| [D3-12](attempts/D3-12.md) | D3 | coordinator | 2026-12-22, ad47fee | N-audit sketch | Conditional computability review. Full scope unresolved. | D2-05 audit |
| [D1-07](attempts/D1-07.md) | D1 | coordinator | 2026-12-22, 660566f | P1 sketch | Scale profile cutoff replaces short lists. Worst-case oracle uncosted. | D3-14 |
| [D1-08](attempts/D1-08.md) | D1 | construction | 2026-12-22, 9157f2c | 08a–d sketch | Sparse rank and LP. Full projected rank still open. | pending D3 |
| [D3-13](attempts/D3-13.md) | D3 | scope | 2026-12-22, 1b1a8be | 06a–e sketch | Finite-alphabet cost audit. Correct dyadic storage by one bit per factor. | D1-06 audit |
| [D3-14](attempts/D3-14.md) | D3 | scope | 2026-12-22, 5feb443 | S1–3 P1 A3 sketch | Conditional scope check. New scale computability objection. | D1-07 reply pending |
| [D4-05](attempts/D4-05.md) | D4 | coordinator | 2026-12-22, f3c9850 | T3 sketch | Typed one-letter analytical expression, locally built. Check primitive charges and replay. | D3-16 |
| [D6-01](attempts/D6-01.md) | D6 | coordinator | 2026-12-22, afdb149 | Pending | Repeat the complete T2 check at 93d07b3 in a fresh detached worktree of this repository. Only use the pinned toolchain and prepared dependencies. | fresh referee pending |
| [D7-01](attempts/D7-01.md) | D7 | avenues reviewer | 2026-12-22, 2825003 | Pending | Challenge current assumptions and search for untried direct methods in the primary literature. Interim review, no closure verdict. | fresh independent search |
| [D3-15](attempts/D3-15.md) | D3 | impossibility | 2026-12-22, 37968fc | 08a–d sketch | Bounded projected rank audit. Full rank remains. | D1-08 audit |
| [D3-16](attempts/D3-16.md) | D3 | scope | 2026-12-22, 8405db5 | Pending | Review Plan.analytical, including the cost of all primitive operations and the interpretation of the integration slots. | independent of coordinator |
| [D2-06](attempts/D2-06.md) | D2 | avenues reviewer | 2026-12-22, e9fb58f | Pending | Test a cubic graph reduction identified in D7-01 on the rational finite subclass. Separate conditional hardness from general impossibility. | pending independent audit |
| [D1-09](attempts/D1-09.md) | D1 | coordinator | 2026-12-22, 4db1424 | Pending | Replace all two-factor cell traversals by coefficient recovery via integer powering. Account for the D1-07 oracle and all hidden work. | pending D3 |
| [D6-02](attempts/D6-02.md) | D6 | coordinator | 2026-12-22, fac19f7 | Pending | Repeat the analytical expression count and equality at 4db1424 in an independently built clean worktree. | pending fresh referee |
| [D3-17](attempts/D3-17.md) | D3 | impossibility | 2026-12-22, 70e4349 | Pending | Audit the candidate graph gap of the fresh avenues reviewer, including a separate scalar verification and primary sources. | independent of D2-06 |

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

### Launch record

On 2026-12-22 the clean aarch64 checkout of esig626/TEST_1 was switched from research/strong-converse to the fetched research/direct-mixture-tensorisation branch. The fast-forward-only pull was current at 5e18339, also the requested ancestor. Checksum list and all four inputs passed. Pinned Lean 4.37.0-rc1 and Lake 5.0.0-src+0b77e12 with `bash scripts/verify.sh statement` passed both kernels for the definition and 25032 declarations ([log](logs/statement-5e18339.log)). This is setup evidence only. D0, D1 and D2 were published in order at 570af4b, 07cfe45 and 30661d8 before research started.
