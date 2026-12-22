# Shared board for direct mixture tensorisation

[Active brief](BRIEF.md) · [Frozen definition](../../Statement.lean#L87-L118) · [Attempt template](attempts/TEMPLATE.md) · [Verification](../../README.md#verification)

**Open. T2 and T3 establish exact analytical tensorisation and a polynomial expression size under the stated cost convention. The evaluation problem remains open.** See the [analytical draft](manuscripts/analytical-tensorisation.md), [verification register](#independent-checks-and-manuscript-register) and [handover](#handover). The [Plan B archive](../BOARD.md) refers to a separate question. Its completion verdict does not apply to this board.

## Claiming work

Use this board on `research/direct-mixture-tensorisation`. Read the latest revision before claiming. Send the coordinator a work item, agent identity, proposed method and starting revision. The coordinator assigns a unique attempt ID, copies [the template](attempts/TEMPLATE.md) to `attempts/<ID>.md` and publishes the row and file together before the attempt starts. Serialise updates and retain other agents' entries. A private branch alone does not reserve work.

Use one record for each distinct attempt, including audits and failed approaches. Append changes, objections, replies and handovers. Link the original attempt when reopening a question. Label each mathematical claim `proved`, `sketch`, `heuristic` or `conjectural`. Track assignment and review status separately. No agent reviews its own result.

## Work available

| Item | Task | Evidence needed | State |
| --- | --- | --- | --- |
| D0 | Coordinator and independent scope reviewer agree the exact Lean target and permitted computations for both sides | Explicit quantifiers, definition of admissibility, revision and independent comparison with the brief | Schema approved. Execution semantics open |
| D1 | Construct a direct tensorisation of the full mixture | Derivation from the frozen constraint, tightness and complete cost accounting | Analytical part proved. Evaluation open |
| D2 | Independently try to disprove existence under the same conditions | Exact negation covering all admissible constructions and the allowed accuracy | Restricted results only |
| D3 | Independently audit each claim, including failed routes | Derivation, attempted refutation, literature locations, independent computation where applicable | In progress |
| D4 | Formalise and verify each surviving proof or disproof | Lean type, dependency audit and both kernel logs | In progress |
| D5 | Draft the verified results | Theorem map and numerical evidence where applicable | Analytical draft accepted by referee |
| D6 | Referee each preprint in fresh context and repeat verification | Referee reports, coordinator logs and resolved objections | Analytical repeats passed |
| D7 | Independently check for missed avenues and review the final scope | Disposition of every route and a verdict against the full brief | Open |

At launch, start D1 and D2 with different agents in parallel. Use D0 to keep the proposition and its negation aligned. Record any provisional assumptions until D0 is complete. Repeat D3 to D7 as new work appears.

## Claims and attempts

| ID and record | Work item | Agent | Date and base revision | Claim IDs and labels | State and next action | Independent reviewer |
| --- | --- | --- | --- | --- | --- | --- |
| [D0-01](attempts/D0-01.md) | D0 | coordinator | 2026-12-22, 5e18339 | 9cd072a schema only | Schema reviewed. Concrete access and cost semantics and negative coverage open. | scope |
| [D1-01](attempts/D1-01.md) | D1 | construction | 2026-12-22, 5e18339 | 01a–d sketch | Clipped Fourier inversion. Uniform stopping and joint cost unresolved. | D3-04 |
| [D2-01](attempts/D2-01.md) | D2 | impossibility | 2026-12-22, 5e18339 | I1–6 sketch | Finite output obstruction only. Continue with D2-02. | D3-04 |
| [D1-02](attempts/D1-02.md) | D1 | coordinator | 2026-12-22, 30661d8 | T1 proved | Exact implicit identity at 82dd235. Evaluation is a separate question. | D3-05 |
| [D3-01](attempts/D3-01.md) | D3 | coordinator | 2026-12-22, 547a3f1 | L1 sketch | Source audit. Verdú equation locator indirect. | D3-04 |
| [D3-02](attempts/D3-02.md) | D3 | coordinator | 2026-12-22, 01b81f3 | B3 sketch | Fixed mixture loss and a completion with equal optimised values. | D3-04 |
| [D3-03](attempts/D3-03.md) | D3 | coordinator | 2026-12-22, d396206 | C2 sketch | Optimised product tangents have strict residuals in both directions. | D3-04 |
| [D3-04](attempts/D3-04.md) | D3 | scope | 2026-12-22, 2dc6d5d | A1 B1 B2 C1 sketch | Reviewed 01a–d and I1–6. Clipping can cost exponentially even at fixed M. | D3-01 to D3-03 |
| [D1-03](attempts/D1-03.md) | D1 | construction | 2026-12-22, 20d1f41 | 03a–d sketch | Use corrected floor in D3-22. Exponential weight search and inner estimates remain. | D3-08, D3-20 |
| [D2-02](attempts/D2-02.md) | D2 | impossibility | 2026-12-22, 9fe9d5f | J1–4 sketch | Total variation obstruction. Reproduced the scalar conditions. | D3-06 |
| [D4-01](attempts/D4-01.md) | D4 | coordinator | 2026-12-22, c78907b | T1 proved | Both kernels passed at 82dd235. See verification register. | D3-05 |
| [D1-04](attempts/D1-04.md) | D1 | construction | 2026-12-22, 9cd072a | 04a–d sketch | Rational correction and tail checks. See D1-07. | D3-10 |
| [D2-03](attempts/D2-03.md) | D2 | impossibility | 2026-12-22, ac9dcdf | K1–3 sketch | TV and pairwise moment discontinuity. Mixture moments survive. | D3-07 |
| [D3-05](attempts/D3-05.md) | D3 | scope | 2026-12-22, 82dd235 | T1 sketch | Exact type at 82dd235 confirmed. Inverse not costed. | D4-01 audit |
| [D3-06](attempts/D3-06.md) | D3 | coordinator | 2026-12-22, d00e1e3 | J-audit sketch | Independent integer certificates and full-weight checks of J1–4. | D2-02 audit |
| [D1-05](attempts/D1-05.md) | D1 | coordinator | 2026-12-22, de3f8e3 | T2 proved | Full mathematical identity at 93d07b3. Finite work remains open. | D3-11 |
| [D2-04](attempts/D2-04.md) | D2 | impossibility | 2026-12-22, a0b0fd8 | L1–3 sketch | Two draws, fixed one-law mixture moment convergence. Richer tests survive. | D3-09 |
| [D3-07](attempts/D3-07.md) | D3 | scope | 2026-12-22, f44231b | K1–3 sketch | Independent script and audit. | D2-03 audit |
| [D3-08](attempts/D3-08.md) | D3 | scope | 2026-12-22, 30a07f9 | 03a–d sketch | Aggregate weight estimate corrected by D3-22. Earlier arithmetic retained as history. | D3-20 |
| [D4-02](attempts/D4-02.md) | D4 | coordinator | 2026-12-22, fbb5126 | T2 proved | Both kernels passed at 93d07b3. See the verification register for scope and repeats. | D3-11 |
| [D4-03](attempts/D4-03.md) | D4 | construction | 2026-12-22, 9a88e5e | E1 checked within T2 | Transitive dependency of explicit_eq at 93d07b3. No separate result cited. | D3-11 |
| [D2-05](attempts/D2-05.md) | D2 | impossibility | 2026-12-22, 5e6dd99 | N1–4 sketch | Effective inputs and non-effective one-observation tests distinguished. | D3-12 |
| [D3-09](attempts/D3-09.md) | D3 | scope | 2026-12-22, 8438002 | L1–3 sketch | Independent integer checks. Scope restriction remains. | D2-04 audit |
| [D3-10](attempts/D3-10.md) | D3 | scope | 2026-12-22, 547b18a | 04a–d sketch | Rational repair accepted. Enumeration and unbounded oracle remain. | D1-04 audit |
| [D1-06](attempts/D1-06.md) | D1 | construction | 2026-12-22, ee4f47a | 06a–e sketch | Finite-alphabet evaluation and log-cell approximation. Check M dependence. | D3-13 |
| [D3-11](attempts/D3-11.md) | D3 | scope | 2026-12-22, 93d07b3 | E1 T2 A2 sketch | Identity scope accepted, access and truncation still under review. | D1-07 for A2 |
| [D4-04](attempts/D4-04.md) | D4 | impossibility | 2026-12-22, eb933dc | S3 proved conditionally | Both kernels on restricted_model. Neither Tests nor numerical coverage of all procedures is established. | D3-14 |
| [D3-12](attempts/D3-12.md) | D3 | coordinator | 2026-12-22, ad47fee | N-audit sketch | Conditional computability review. Full scope unresolved. | D2-05 audit |
| [D1-07](attempts/D1-07.md) | D1 | coordinator | 2026-12-22, 660566f | P1 sketch | Scale profile cutoff replaces short lists. Worst-case oracle uncosted. | D3-14 |
| [D1-08](attempts/D1-08.md) | D1 | construction | 2026-12-22, 9157f2c | 08a–d sketch | Bounded rank and LP. Full projected rank still open. | D3-15 |
| [D3-13](attempts/D3-13.md) | D3 | scope | 2026-12-22, 1b1a8be | 06a–e sketch | Finite-alphabet cost audit. Correct dyadic storage by one bit per factor. | D1-06 audit |
| [D3-14](attempts/D3-14.md) | D3 | scope | 2026-12-22, 5feb443 | S1–3 P1 A3 sketch | Conditional scope check, A3 checked independently in D1-09. | D1-09 |
| [D4-05](attempts/D4-05.md) | D4 | coordinator | 2026-12-22, f3c9850 | T3 proved | Both kernels passed at 4db1424. See the verification register for scope and repeats. | D3-16 |
| [D6-01](attempts/D6-01.md) | D6 | coordinator | 2026-12-22, afdb149 | T2 proved | Clean repeat passed at 93d07b3. Both kernels and transitive audit. | D6-03 |
| [D7-01](attempts/D7-01.md) | D7 | avenues reviewer | 2026-12-22, 2825003 | V1 sketch, V3 heuristic | Interim literature check. Follow D1-10, D2-06, D2-07. | D3-19 |
| [D3-15](attempts/D3-15.md) | D3 | impossibility | 2026-12-22, 37968fc | 08a–d sketch | Bounded projected rank audit. Full rank remains. | D1-08 audit |
| [D3-16](attempts/D3-16.md) | D3 | scope | 2026-12-22, 8405db5 | T3 sketch | Checked operator counts, precision and cutoff caveats remain. | D4-05 audit |
| [D2-06](attempts/D2-06.md) | D2 | avenues reviewer | 2026-12-22, e9fb58f | G1–4 sketch | Cubic graph promise gap. Conditional only. See D3-17. | D3-17 |
| [D1-09](attempts/D1-09.md) | D1 | coordinator | 2026-12-22, 4db1424 | P2 sketch | Coefficient powering and independent A3 check. No finite H bound. | D3-18 |
| [D6-02](attempts/D6-02.md) | D6 | coordinator | 2026-12-22, fac19f7 | T3 proved | Clean repeat passed at 4db1424. Both kernels and transitive audit. | D6-03 |
| [D3-17](attempts/D3-17.md) | D3 | impossibility | 2026-12-22, 70e4349 | G1–4 sketch | Conditional gap audit. Exact scalar checks only. | D2-06 audit |
| [D3-18](attempts/D3-18.md) | D3 | scope | 2026-12-22, a5ef7e7 | P2 A4 sketch | Checked packed powers. Histogram scan can remain exponential. | D1-09 |
| [D2-07](attempts/D2-07.md) | D2 | avenues reviewer | 2026-12-22, c1ca790 | V2 V4 sketch | Simultaneous compression tests. A5 explains why the tested trial does not control the infimum. | D3-19 |
| [D1-10](attempts/D1-10.md) | D1 | construction | 2026-12-22, 45475e2 | 10a–d sketch | Bounded secants. Use reduced floor in D3-22 for the accumulated errors. | D3-20 |
| [D3-19](attempts/D3-19.md) | D3 | scope | 2026-12-22, e168ff4 | V1 V2 V4 A5 sketch | Simultaneous tables audited. The relevant V4 trial is below B. | D3-22 |
| [D1-11](attempts/D1-11.md) | D1 | coordinator | 2026-12-22, 45e8f03 | F2 sketch | Finite Fourier body with a tail certificate. Hidden work and M dependence under review. | D3-21 |
| [D3-20](attempts/D3-20.md) | D3 | impossibility | 2026-12-22, a8258fc | 10a–d sketch | Integrated estimates survive on bounded logs. Raw signed tests and unbounded centroids fail. D3-22 corrects aggregate cost. | D1-10 audit |
| [D1-12](attempts/D1-12.md) | D1 | construction | 2026-12-22, b3b7536 | 12a–d sketch | Approximate profile cover via weighted one-law overlap. Access may encode halting. | D3-23 |
| [D3-21](attempts/D3-21.md) | D3 | scope | 2026-12-22, 1dcb9cb | F2 sketch | Finite Fourier body independently checked. Use D3-22 floor and explicit dyadic rounding. | D1-11 audit |
| [D3-22](attempts/D3-22.md) | D3 | coordinator | 2026-12-22, 7d234d5 | A5-G sketch | A5 confirmed. Use the corrected weight floor for every grid application. | D3-20 on grid |
| [D3-23](attempts/D3-23.md) | D3 | scope | 2026-12-22, 69066fd | 12a–d A6 sketch | Weighted queries confirmed conditionally. A6 checked in D3-24. | D3-24 |
| [D1-13](attempts/D1-13.md) | D1 | coordinator | 2026-12-22, 3a300df | P3 sketch | Bounded integer dimension across the order mesh at fixed M and dyadic accuracy. Profiles remain conditional. | D3-24 |
| [D2-08](attempts/D2-08.md) | D2 | impossibility | 2026-12-22, 24ed6aa | Q1–4 sketch | Obstruction to finite adaptive scalar linear queries. A nonlinear one-law overlap survives. | D3-25 |
| [D3-24](attempts/D3-24.md) | D3 | construction | 2026-12-22, 73c6051 | A6 P3 sketch | A6 checked separately. Bounded integer dimension for all forward orders at fixed M,d. | D1-13, D3-23 audit |
| [D3-25](attempts/D3-25.md) | D3 | scope | 2026-12-22, 89be37f | Q1–4 A7 sketch | Linear queries must stay fixed by prior answers. A7 uses pointwise access to local mass. | D3-26 |
| [D1-14](attempts/D1-14.md) | D1 | construction | 2026-12-22, 0ede434 | 14a–d sketch | One-letter weighted overlaps with a call bound independent of n at fixed M,d. Exceptional access remains. | D3-26 |
| [D3-26](attempts/D3-26.md) | D3 | impossibility | 2026-12-22, 3175437 | 26a–e sketch | Tests checked. 26d gives a possible histogram scan under growing dimension. | D3-29 |
| [D5-01](attempts/D5-01.md) | D5 | coordinator | 2026-12-22, 58bc5c0 | T2 T3 proved | Draft c9d0cc3 accepted at analytical scope. Clean repeats passed. | D6-03 |
| [D1-15](attempts/D1-15.md) | D1 | coordinator | 2026-12-22, eac58d0 | F3 sketch | Conditionally polynomial body work at fixed M and accuracy with named law parameters. | D3-27 |
| [D3-27](attempts/D3-27.md) | D3 | scope | 2026-12-22, 2a3e4ea | F3 A8 sketch | Positive quantile calculation checked. A8 explores conditioning dependence on three atoms. | D3-29 |
| [D1-16](attempts/D1-16.md) | D1 | construction | 2026-12-22, ad96f3e | 16a–d sketch | One-law order-two divergence can realise the simultaneous comparisons. Non-effective access persists. | D3-29 |
| [D3-28](attempts/D3-28.md) | D3 | independent arithmetic reviewer | 2026-12-22, f78f4d3 | G1–4 scalar checks | Reproduced dyadic enclosures by independent integer code. No graph optimisation verdict. | D3-17 replication |
| [D3-29](attempts/D3-29.md) | D3 | independent tail reviewer | 2026-12-22, 277279d | 16a–d A8 26d sketch | Nonlinear tests checked. Histogram and conditioning examples apply only to the stated searches. | D1-16, D3-26 and D3-27 audit |
| [D1-17](attempts/D1-17.md) | D1 | construction | 2026-12-22, 1fe81c4 | 17a–d sketch | Finite-support clarification in D3-30. General scale signatures can project onto every coarse support. | D3-30 |
| [D6-03](attempts/D6-03.md) | D6 | fresh referee | 2026-12-22, c9d0cc3 | T2 T3 proved | Fresh referee accepts c9d0cc3 unchanged at analytical scope. Clean repeats tracked separately. | fresh referee |
| [D3-30](attempts/D3-30.md) | D3 | independent profile reviewer | 2026-12-22, 8ffd139 | 30a–d sketch | 17a corrected to finite support. Nonlinear scale existence and arithmetic prices unresolved. | D3-32 for counterchecks |
| [D7-02](attempts/D7-02.md) | D7 | fresh avenues reviewer | 2026-12-22, 78d6540 | V5–7 heuristic, V8 conjectural | Spectral tail test and adaptive search. Check the cost of the one-law gap decision separately. | D3-31 |
| [D1-18](attempts/D1-18.md) | D1 | construction | 2026-12-22, 1724e42 | 18a–e sketch | Fourier box count without an explicit coefficient list. Global moment access can encode halting. | D3-31 |
| [D2-09](attempts/D2-09.md) | D2 | impossibility | 2026-12-22, db03b82 | R1–4 sketch | Reweighting and projected support obstructions. Full scope remains open. | D3-32 |
| [D3-31](attempts/D3-31.md) | D3 | scope | 2026-12-22, cc8eb19 | V5–7,18a–e, A9 sketch | Conditional frequency aggregation checked. V8 remains conjectural. | D3-35 for A9 |
| [D3-32](attempts/D3-32.md) | D3 | coordinator | 2026-12-22, 5e577fc | A10 sketch | 30a,c and R1–4 confirmed in scope. No comparison with all histograms of the original law. | independent audit |
| [D2-10](attempts/D2-10.md) | D2 | impossibility | 2026-12-22, a9319e8 | X1–4 sketch | Exact finite-order kernel queries and adaptive linear tests. Total variation still separates the classes. | D3-33 |
| [D3-33](attempts/D3-33.md) | D3 | independent access reviewer | 2026-12-22, bb4c7a5 | X1–4 sketch | Exact real compensation checked in the stated smooth query class. TV still escapes. | D2-10 audit |
| [D1-19](attempts/D1-19.md) | D1 | coordinator | 2026-12-22, 3f15ab0 | H1 sketch | Finite order-two divergence gives a scale cutoff for all tests. Continuous density access alone is insufficient. | D3-34 |
| [D3-34](attempts/D3-34.md) | D3 | independent horizon reviewer | 2026-12-22, d5e1903 | H1 sketch | Two smoothing radii and finite auxiliary divergence checked. Charge uK in precision and H+1 scales. | D1-19 audit |
| [D3-35](attempts/D3-35.md) | D3 | coordinator | 2026-12-22, 721648e | A9 sketch | Independent rank argument checked. Large original alphabet and terminal-score restriction remain. | D3-31 audit |
| [D1-20](attempts/D1-20.md) | D1 | coordinator | 2026-12-22, b2b0c32 | TV1 sketch | Two fixed-kernel TV values for one-letter range access. Equality testing remains non-effective. | D3-36 |
| [D3-36](attempts/D3-36.md) | D3 | independent variation reviewer | 2026-12-22, 01abcfc | TV1, scan sketch | Endpoint swap corrected in 78b94fa. The unreduced mark product may traverse all strings. | D3-38 for scan |
| [D3-37](attempts/D3-37.md) | D3 | coordinator | 2026-12-22, 5141641 | X-audit sketch | Reproduced with a common upper bound on all tail corrections and integer arithmetic. | D3-33 replication |
| [D1-21](attempts/D1-21.md) | D1 | coordinator | 2026-12-22, 78b94fa | LM1–3 sketch | Corrected rational thresholds. Scale support remains exceptional. A complete cover can grow exponentially. | D3-38 |
| [D0-02](attempts/D0-02.md) | D0 | independent computational scope reviewer | 2026-12-22, e1c947d | D0 scope review | One verified evaluation of the fixed analytical program needs uniform accuracy, charged law queries and a trace with no hidden sample work. | independent of coordinator |
| [D3-38](attempts/D3-38.md) | D3 | independent lattice reviewer | 2026-12-22, 3823f8e | LM1–3, TV1 scan, 38a sketch | LM3 needs rational thresholds. Unreduced TV1 scan confirmed. Packing contrast reviewed in D3-40. | D3-40 for 38a |
| [D1-22](attempts/D1-22.md) | D1 | coordinator | 2026-12-22, dd45900 | SR1–4 sketch | Geometric moment matrix and a support dimension replace the whole cover. Rank can encode halting. | D3-39 |
| [D3-39](attempts/D3-39.md) | D3 | independent spectral reviewer | 2026-12-22, 4a6f182 | SR1–4, 39a–b sketch | Stricter tolerance and delayed rank checked. The successful precision prefix already spans the support. | D3-42 for 39a–b |
| [D3-40](attempts/D3-40.md) | D3 | coordinator | 2026-12-22, df9eca1 | 38a sketch | Both packing estimates confirmed. Exponentially many centers here require an already large one-law input. | D3-38 audit |
| [D4-06](attempts/D4-06.md) | D4 | coordinator | 2026-12-22, 50fb0cd | T4 proved | Both kernels passed at bb3fabe. Finite identity and conditional scalar report only. | D3-41 |
| [D3-41](attempts/D3-41.md) | D3 | independent Lean scope reviewer | 2026-12-22, bdaebf8 | 41a–b sketch | Accepts the finite theorem only. Product lower bounds for nonunit factors, encoding without wraparound and evaluation remain separate. | D4-06 audit |
| [D3-42](attempts/D3-42.md) | D3 | coordinator | 2026-12-22, dfa9d2a | 39a–b sketch | Both bounds checked. A long prefix can be forced even with the rank supplied. The lower bound counts projected subsets only. | D3-39 audit |
| [D6-04](attempts/D6-04.md) | D6 | coordinator | 2026-12-22, 906f007 | T4 clean repeat | Clean build and both kernels passed at bb3fabe. Finite scope only. | D3-41 |
| [D1-23](attempts/D1-23.md) | D1 | coordinator | 2026-12-22, 8bd45b9 | Z1–4 sketch | Integer evaluation and ten scalar checks reviewed. Simultaneous transfer only. Charge a possible packed table. | D3-43, D3-45 |
| [D3-43](attempts/D3-43.md) | D3 | independent integer arithmetic reviewer | 2026-12-22, 1573e6c | 43a–e sketch | Ten exact fixtures independently reproduced by interpolation and ring arithmetic. Storage caveat verified in D3-45. | D3-45 for 43d |
| [D1-24](attempts/D1-24.md) | D1 | coordinator | 2026-12-22, 2c5d760 | Y1–4 sketch | No exterior spectral floor. Exact positivity remains exceptional. Only transcript lists enter the proposed program. | D3-44 |
| [D3-44](attempts/D3-44.md) | D3 | independent span reviewer | 2026-12-22, 046b35e | 44a–e sketch | Integer selection checked. One block permits recovery of all histogram counts. External enumeration is a separate question. | D3-47, D3-48 |
| [D3-45](attempts/D3-45.md) | D3 | coordinator | 2026-12-22, c55f09b | 43d sketch | The packing example holds for arbitrary offsets. No structured V5 lower bound follows. | D3-43 audit |
| [D1-25](attempts/D1-25.md) | D1 | coordinator | 2026-12-22, c7c470f | U1–3 sketch | Residue subgroup generation removes determinant exchanges. Exact support and many projected subsets persist. | D3-46 |
| [D3-46](attempts/D3-46.md) | D3 | independent group reviewer | 2026-12-22, 805ab02 | U1–3, 46a sketch | Group routine accepted conditionally. A structured example permits recovery of all original histogram counts. | D3-48 for 46a |
| [D3-47](attempts/D3-47.md) | D3 | coordinator | 2026-12-22, ff15dc2 | 44d sketch | Singleton probes force at least one terminal column per projected subset. Input size and the actual zero count matter. | D3-44 audit |
| [D3-48](attempts/D3-48.md) | D3 | coordinator | 2026-12-22, 98b3489 | 44e, 46a sketch | The single-block example works for both variants. Recovering every count uses further probes. No universal impossibility follows. | D3-44, D3-46 audit |

## Research avenues

Keep this list open to new methods for the same mixture. Log every distinct route and its first loss. Each surviving route needs an owner and a next step. Do not mark a route settled merely because a related method failed.

| Avenue | Question to settle | Status | Attempts, evidence and next step |
| --- | --- | --- | --- |
| Implicit transform | Is the joint score sufficient including zeros? | T1 proved | [D4-01](attempts/D4-01.md), [review](attempts/D3-05.md). Choice of inverse measure has no finite work certificate. |
| Explicit transform | Can one eliminate that inverse? | T2 and T3 proved | [D1-05](attempts/D1-05.md), [D4-05](attempts/D4-05.md). [Referee accepted](attempts/D6-03.md). Both clean repeats passed. |
| Clipped transform | Is a fixed clipping level adequate? | Countercheck A1, sketch | [D3-04](attempts/D3-04.md). Identical laws can require exponential cutoff. Continue bounded tests instead. |
| Supplied diagnostics | What fails, and what survives common optimisation? | B1–3, C1–2, L1 sketches | [Fixed cells](attempts/D3-02.md), [tangents](attempts/D3-03.md), [sources](attempts/D3-01.md), [second reading](attempts/D3-04.md). No general obstruction. |
| Outer optimisation | Can orders and weights be rounded without losing endpoint control? | Conditional 03c | [D1-03](attempts/D1-03.md) with the [corrected floor](attempts/D3-22.md). Construction to address exponential weight search and the inner estimates. |
| Tail access | Can finite one-law tests control rare alignments? | Open | [D1-04](attempts/D1-04.md), [D1-07](attempts/D1-07.md), [D1-09](attempts/D1-09.md). Packed coefficients can still distinguish every histogram by [A4](attempts/D3-18.md). Continue via 12a–d and P3. |
| Weighted tail profiles | Can an adaptive cover be produced effectively? | Conditional sketches | [D1-12](attempts/D1-12.md), [D3-23](attempts/D3-23.md). A6 challenges the cover itself. [D3-24](attempts/D3-24.md) checks A6 and [integer dimension reduction](attempts/D1-13.md). |
| Finite Fourier computation | Can the analytical formula give upper enclosures without visiting sample histograms? | F2 sketch | [D1-11](attempts/D1-11.md), [D3-21](attempts/D3-21.md). Conditional error radius for the bounded part. [F3](attempts/D1-15.md) uses positive quantiles for small orders. [A8](attempts/D3-27.md) tests the dependence on input conditioning. |
| Simultaneous signed tests | Can convex compression preserve the necessary scores? | Restricted sketches | [D1-10](attempts/D1-10.md), [D3-20](attempts/D3-20.md). Raw relative errors can fail. [D2-07](attempts/D2-07.md), [A5](attempts/D3-19.md) and [independent A5 check](attempts/D3-22.md) leave scores at the optimiser open. Test the order and weight choices that survive there. |
| Common scales | Can polynomially many one-law operations identify the relevant tail behaviour? | Conditional 14a–d, 16a–d sketches | [Coarse types and directions](attempts/D1-14.md), [order-two tests](attempts/D1-16.md), [review](attempts/D3-26.md). Construction to address the histogram scan in [D1-17](attempts/D1-17.md). One-law operation cost remains open. |
| Bounded inputs | What does a finite moment calculation cost? | Restricted sketches | [D1-06](attempts/D1-06.md), [D1-08](attempts/D1-08.md). Construction to address growing projected rank and the unrestricted class. |
| Discontinuity | Are the active reverse direction and joint tail information necessary? | J, K, L sketches | [D2-02](attempts/D2-02.md) through [D2-04](attempts/D2-04.md), reproduced scalar checks below. Stronger information survives. |
| Computability | Can a program solve the problem on arbitrary computable law indices? | N sketch, S3 conditional implication proved | [D2-05](attempts/D2-05.md), [D4-04](attempts/D4-04.md). Formalise the family. Tests and numerical effectiveness are premises, so there is no full negative verdict. |
| Complexity | Can dense instances encode a graph promise? | G conditional sketches | [D2-06](attempts/D2-06.md), [D3-17](attempts/D3-17.md). Graph promise and deterministic versus randomised hypotheses remain. No absolute lower bound. |
| Exact linear integral queries | Can adaptive queries detect simultaneous tail changes? | Q1–4 conditional sketches | [D2-08](attempts/D2-08.md), [D3-25](attempts/D3-25.md) and [D3-26](attempts/D3-26.md). The finite linear transcript excludes neither nonlinear comparisons nor unrestricted pointwise law access. |
| Finite scalar character sum | Can the boundary test avoid a table of all aggregates? | V5 and 18a–e sketches, T4 proved for the finite type | [D7-02](attempts/D7-02.md), [D1-18](attempts/D1-18.md), [D3-31](attempts/D3-31.md). [D4-06](attempts/D4-06.md) covers the finite extraction only. Construction to connect the shift and budget to 04b and verify [exact arithmetic](attempts/D1-23.md). |
| Selecting frequencies and profiles | Is there a small list of informative one-law vectors? | V6–7 heuristic, V8 conjectural | [D7-02](attempts/D7-02.md) with [R1–4](attempts/D2-09.md), [D3-32](attempts/D3-32.md), [A9](attempts/D3-31.md) and [D3-35](attempts/D3-35.md). Selection may see every projected subset on a large input. The negative investigation still needs to distinguish this from actual sample traversal. |
| Exact divergences of fixed kernels | Do adaptive linear tests and fixed-kernel power or KL divergences suffice? | X1–4 restricted sketches | [D2-10](attempts/D2-10.md), [D3-33](attempts/D3-33.md), [D3-37](attempts/D3-37.md). Nonlinear operations and exact total variation remain outside X3. The negative investigation still needs to test the surviving operations. |
| One divergence for a stopping index | Can two radii bound the prefix needed? | H1 conditional sketch | [D1-19](attempts/D1-19.md), [D3-34](attempts/D3-34.md). Finite divergence of computable Lipschitz densities can still require non-effective information. Charge both scale index and precision. |
| Total variation | Can fixed kernels test the whole range? | TV1 sketch | [D1-20](attempts/D1-20.md), [D3-36](attempts/D3-36.md). Endpoint corrected. Direct mark summation can traverse every sample index tuple. [D3-38](attempts/D3-38.md) confirms the scope. |
| Lattice of measures | Can we avoid that Cartesian sum? | LM1–3 sketches | [D1-21](attempts/D1-21.md), [D3-38](attempts/D3-38.md), [D3-40](attempts/D3-40.md). Rational cutoffs corrected. A support flag still encodes halting. The list can require exponentially many centers on a large alphabet. |
| Moment matrix | Does one rank suffice instead of the list? | SR1–4 sketches | [D1-22](attempts/D1-22.md), [D3-39](attempts/D3-39.md), [D3-42](attempts/D3-42.md). Construction to specify rank access and spectral conditioning independently. The success prefix spans the whole support. Rank can encode halting. |
| Finite integer evaluation | Can coarse activations avoid unstable numerical comparison? | Z1–4 sketches | [D1-23](attempts/D1-23.md), [D3-43](attempts/D3-43.md), [D3-45](attempts/D3-45.md). The integer checks are exact on their fixtures. Large residues can pack many counts. Construction to certify the implementation at the V5 shifts. |
| Selecting integer features | Can one avoid conditioning on a smallest eigenvalue? | Y1–4 and U1–3 sketches | [D1-24](attempts/D1-24.md), [D1-25](attempts/D1-25.md). The one-law support flag requires a separate cost. Review the projected and full storage cases in [D3-44](attempts/D3-44.md), [D3-46](attempts/D3-46.md), [D3-47](attempts/D3-47.md) and [D3-48](attempts/D3-48.md). |
| General admissibility | Do the formal obligations cover all permitted resources? | Open | [D0-01](attempts/D0-01.md), [D0-02](attempts/D0-02.md), [model](MODEL.md). Coordinator to link the actual one-observation interfaces, execution and costs to T3. Logical schema only. |
| Other approaches | Which methods have been missed? | Two independent interim reviews | [D7-01](attempts/D7-01.md) generated the compression and complexity checks. [D7-02](attempts/D7-02.md) led to the character and support investigations above. Obtain a fresh assessment before any closure. |

## Independent checks and manuscript register

The [coordinator run at 4576695](logs/side-checks-4576695.log) repeated the eight scripts then present with Python 3.14.10. [X1](logs/X1-3194822.log) subsequently checked both rational and integer versions. Each returned 0. These checks concern scalar side conditions only. The [repeat at 73c5209](logs/side-checks-73c5209.log) includes the ten Z4 fixtures in the two implementations. All eleven tracked scripts returned zero. Run each with Python 3 as in the log.

Add one row per claim or numerical result. Link referee reports and check logs at the recorded revision. Link all repeat runs and corrections. A manuscript may reference only verified mathematical results or explicitly certified computations.

| Claim and attempt | Auditor and literature | Independent code and evidence | Lean module, declaration and revision | Axiom audit and both replays | Preprint and theorem number | Fresh referee | Coordinator repeat and verdict |
| --- | --- | --- | --- | --- | --- | --- | --- |
| T1 [D4-01](attempts/D4-01.md) | [D3-05](attempts/D3-05.md) | No numerical evidence | Statement.Direct.Transform, MinimaxTesting.Direct.value_eq at 82dd235 | [0, 44473 declarations](logs/T1-82dd235.log) | None | — | Proved identity only |
| T2 [D4-02](attempts/D4-02.md) | [D3-11](attempts/D3-11.md) | No numerical evidence | Statement.Direct.Explicit, MinimaxTesting.Direct.explicit_eq at 93d07b3 | [0, 53074 declarations](logs/T2-93d07b3.log) | [Theorem 1](manuscripts/analytical-tensorisation.md) | [Accept](attempts/D6-03.md) | [Passed](attempts/D6-01.md), [log](logs/T2-repeat-93d07b3.log) |
| T3 [D4-05](attempts/D4-05.md) | [D3-16](attempts/D3-16.md) | No numerical evidence | Statement.Direct.Plan, MinimaxTesting.Direct.Plan.analytical at 4db1424 | [0, 53106 declarations](logs/T3-4db1424.log) | [Theorem 2](manuscripts/analytical-tensorisation.md) | [Accept](attempts/D6-03.md) | [Passed](attempts/D6-02.md), [log](logs/T3-repeat-4db1424.log) |
| T4 [D4-06](attempts/D4-06.md) | [D3-41](attempts/D3-41.md) | No numerical evidence | Statement.Direct.Rectangle, MinimaxTesting.Direct.Rectangle.decision at bb3fabe | [0, 34469 declarations](logs/T4-bb3fabe.log) | None | — | [Passed](attempts/D6-04.md), [log](logs/T4-repeat-bb3fabe.log) |
| J1–4 | [D3-06](attempts/D3-06.md) | [Rational](checks/D2-02.py), [integer](checks/D3-06.py) | Pending | Pending | None | — | Scalar checks only |
| K1–3 | [D3-07](attempts/D3-07.md) | [Original](checks/D2-03.py), [independent](checks/D3-07.py) | Pending | Pending | None | — | Scalar checks only |
| L1–3 | [D3-09](attempts/D3-09.md) | [Original](checks/D2-04.py), [independent](checks/D3-09.py) | Pending | Pending | None | — | Scalar checks only |
| G1–4 | [D3-17](attempts/D3-17.md) | [Integer inequalities](checks/D3-17.py), [independent](checks/D3-28.py), [audit](attempts/D3-28.md) | Pending | Pending | None | — | Conditional only |
| X1 | [D3-33](attempts/D3-33.md) | [Rational](attempts/D3-33.md#independent-audit), [integer](checks/D3-37.py), [both exits](logs/X1-3194822.log) | Pending | Pending | None | — | Scalar checks only |
| Z4 | [D3-43](attempts/D3-43.md) | [Integer implementation](checks/D1-23.py), [interpolation and independent ring implementation](checks/D3-43.py), [coordinator repeat](logs/side-checks-73c5209.log) | No code equivalence theorem | Pending | None | — | Ten exact finite checks only |
| S1–3 | [D3-14](attempts/D3-14.md) | No numerical evidence | Statement.Direct.Separation, MinimaxTesting.Direct.Separation.restricted_model at 37968fc | [0, 28179 declarations](logs/S3-37968fc.log) | None | — | Conditional S3 only |

## Closure review

Follow the [persistence rule](BRIEF.md#persistence-and-closure). The coordinator keeps this review open until the record supports every item.

- [ ] A fresh reviewer challenged common assumptions, checked the literature and recorded any overlooked avenues. Every one has been pursued or settled by a general result.
- [ ] Every attempted route, including dead ends, has a linked record, a precise disposition and independent scrutiny.
- [ ] An independent reviewer checked the formal claim against the original optimisation, direct derivation, accuracy and cost model. No substitute converse or narrower class was accepted.
- [ ] A verified construction or a verified impossibility theorem meets the entire brief. Link the exact declaration and evidence.
- [x] Every manuscript has a theorem map, fresh referee decision, clean coordinator repeat and no unresolved objections.

## Handover

### Before launch

Prepared from `aa8db68`. The frozen files and Plan B are preserved. No attempt is claimed. On authorisation, check the frozen inputs and verification tools, publish the D0, D1 and D2 assignments and start the independent work. If interrupted, append the revision, owner, unresolved objections, viable routes and next concrete action here. Keep the problem open until the [closure conditions](BRIEF.md#persistence-and-closure) are met.

### Launch record

On 2026-12-22 the clean aarch64 checkout of esig626/TEST_1 was switched from research/strong-converse to the fetched research/direct-mixture-tensorisation branch. The fast-forward-only pull was current at 5e18339, also the requested ancestor. Checksum list and all four inputs passed. Pinned Lean 4.37.0-rc1 and Lake 5.0.0-src+0b77e12 with `bash scripts/verify.sh statement` passed both kernels for the definition and 25032 declarations ([log](logs/statement-5e18339.log)). This is setup evidence only. D0, D1 and D2 were published in order at 570af4b, 07cfe45 and 30661d8 before research started.

### Checkpoint after f797be2

Coordinator verified T1 at 82dd235. T2 and T3 have passed scope review at their analytical types only. Active checks and repeats are recorded under D4 and D6. Continue the scale-cost challenge, full-rank case, D3-17 and D7-01. The historical branch and PR are untouched. No manuscript verdict and no closure.

### Checkpoint after a984a05

Work is on [draft PR 2](https://github.com/esig626/TEST_1/pull/2). The exact schema and its negation at 9cd072a are reviewed as logical interfaces. Neither an arbitrary choice of `permitted` nor a restricted obstruction establishes the computational result. The coordinator is checking T2 at 93d07b3 and T3 at 4db1424. On the Pi see `.lake/direct/{explicit,plan,repeat-explicit,repeat-plan}.log`. Record each completed exit separately. No manuscript claim before both kernels and the scope check.

For any resumed conditional evaluation use [D3-22](attempts/D3-22.md) in **every** weight-grid calculation, including F2 and the profile methods. The old aggregate loss calculation missed a factor of M. D3-21 confirms the finite Fourier approximation with tail control and precision qualifications. The one-letter profile cover still requires exceptional access (A6). Next check the D3-24 response to P3 and A6 and independently audit D2-08, including all surviving nonlinear operations. The programme remains open.

### Checkpoint after cf3bf7b

The [draft PR](https://github.com/esig626/TEST_1/pull/2) remains open. Both the T2 and T3 primary checks and clean repeats passed at their exact revisions. The [fresh referee](attempts/D6-03.md) accepted the analytical draft at c9d0cc3 unchanged. See the register above. S3 at 37968fc is a conditional implication only. It still assumes the hard family passes both tests and all permitted programs are numerically effective on it.

**Shared scope.** Both investigations use [the same full model](MODEL.md) with quantifiers in [Target.lean](../../Statement/Direct/Target.lean) at 9cd072a159a834f13d4ec22f8c71cc2fafdc5f81be0a979d99ecf00432934905. The literal negative is `Impossible A := ¬ Target A`. [D0-02](attempts/D0-02.md) confirms that the predicate for permission and the cost fields still need to be connected to actual execution. Arbitrary specified one-observation data, including nonlinear operations, remain in scope. A computational verdict needs a trace with costs for every law reply, internal calculation, precision request, stored value and optimisation, with no hidden sample work.

**Formal work.** The coordinator is checking [the finite rectangle test](attempts/D4-06.md) and its [clean repeat](attempts/D6-04.md) at bb3fabe. Scope review [D3-41](attempts/D3-41.md) accepts only the finite type. The code in [D1-23](attempts/D1-23.md) uses a separate integer calculation to implement the count. Its arithmetic and cost are not established by a complex character identity.

**Surviving work.** Connect the finite cyclic encoding to 04b including the shift by n times the offset, the lower exclusion, cap and budget slack. For the conditional weight and order calculation always apply [D3-22](attempts/D3-22.md)'s corrected floor and 04c's forward slack. Charge the common weight search, F2 and F3, zero overlap, reverse absolute continuity and moment flags separately. The rank, lattice and horizon operations need explicit admissibility and access costs. X3 does not cover all these operations. No general converse about computational impossibility has been established.

### OPEN · Verified analytical identity and finite extraction, evaluation unresolved

The preceding checkpoint is historical. At the latest handover all current verification processes have exited. The branch tip containing this entry is the handover revision. Its parent is `a9369dda8f78301e4e449fc90ad1b991dce6be6540698e9a32a577dc18265fa5`. The last new Lean source is [bb3fabe](https://github.com/esig626/TEST_1/commit/bb3fabebd3320e7fdd893bd6a5dbff7669a24166e76e8bdec45932e9718a0603). See [draft PR 2](https://github.com/esig626/TEST_1/pull/2), the [five-stage record](#independent-checks-and-manuscript-register) and the [avenues table](#research-avenues).

* **Proved.** T2 and T3 give the exact full optimisation and analytical size under their declared convention. The [refereed draft](manuscripts/analytical-tensorisation.md) and its proofs have not changed since validation. [T4](attempts/D4-06.md) gives the separate finite rectangle identity and two implications for any supplied real estimate with error at most 1/8. Its [clean repeat](attempts/D6-04.md) agrees with the primary run. T4 does not certify the integer implementation or the selection of scales. S3 is a conditional implication only.
* **Sketches and scalar checks.** The [finite calculation](checks/D1-23.py) and [independent implementation](checks/D3-43.py) agree on ten exact cases. Gate transfer needs all selected entries at one common scale. [D3-45](attempts/D3-45.md) qualifies the integer storage claim. [D3-47](attempts/D3-47.md) checks projected subset growth and [D3-48](attempts/D3-48.md) checks the original-alphabet example in both feature representations. A complete vector can encode all histogram counts, but recovering them via additional probes is a different operation from the one-rectangle test. Exact nonlinear support decisions can encode halting when only additive cell-probability names are available.
* **Outstanding.** No verified implementation pays all one-law, precision, storage, optimisation and internal costs for every experiment and proves the absence of equivalent sample work. No disproof covers every permitted one-letter operation. The analytical expression has no unverified theorem premise. The numerical methods and lower bounds have the separate open dependencies recorded in their attempts. [D0-02](attempts/D0-02.md) governs any proposed execution theorem. Fixed-order, weighted geometric, product-tilt and tangent diagnostics do not supply a verdict. The original Verdú ITA text was unavailable. See [source checks](attempts/D3-01.md) and [independent reading](attempts/D3-04.md) for exact and indirect locators.
* **Next constructive work.** The coordinator should publish a fresh D4 assignment for a theorem specialising T4 to the shifted cyclic V5 grid. Use periods beyond every attainable coordinate, undo n shifts, enforce the budget cap and prove the binary gate inclusions from 1/8 input errors. Connect these to the lower exclusion and cap in 04b. Prove an execution trace for a single rectangle without retaining a full powered vector. Charge the scale support test separately, with ties and the non-effective zero case visible. Apply [D3-22](attempts/D3-22.md) to every inherited weight floor. D1 still needs both branches of the body enclosure, 04c and the final optimisation link.
* **Next negative work.** Assign D2 independently to challenge the precise support interface under [the full model](MODEL.md), including nonlinear replies beyond X3. Test whether the required support information can be separated from the one-rectangle decision without hiding its computation. A claim about an effective or fixed-query subclass must retain that restriction. Do not infer a storage lower bound from recoverability alone.
* **Before any closure.** Repeat independent scope and missed-avenue review on the resulting work, with the same accuracy and cost criteria on both sides. The two earlier searches generated the compression, complexity, frequency and support work in the table. No exhaustion or closure is claimed.
