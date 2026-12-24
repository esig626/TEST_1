# Shared board · Exact Rényi tensorisation

**Closed · constructive resolution proved · 24 December 2026.** [Final disposition](#current-research-record) · [Preprint](manuscript/Exact_Renyi_Tensorisation.pdf) · [All kernel checks](reviews/ProofChecks.md)

See the [current research record](#current-research-record) and [proof index](reviews/ProofChecks.md). The opening entry below is retained as the historical record of the freeze.

## Stage 1 record · 24 December 2026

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

## 2026-12-24 06:30 UTC · Coordinator

Checked out this branch and pulled with `git pull --ff-only`. Work began at `b1ab911c29a3a1a4168f915ba5d368c18bff44207c7557df2fc28f21fc3f6ce4`. The ancestry and protected diff commands in VERIFY.md, `bash scripts/verify-exact.sh integrity`, and `bash scripts/verify-exact.sh statement` all exited 0. See [pins and integrity](logs/init.log) and [statement log](logs/statement.log). Pinned toolchain and package cache reused. All nine package HEADs matched the manifest and tracked files were clean. The check covers the definitions only. The initial Git transport accepted fetch but rejected push for lack of credentials. Published via the authenticated GitHub connection with expected parent and identical Git tree. Local reservation copy dd0ea7215281 and published d300f77c761b have identical tree bdda817adcf0737c3cfff76b86bf2ebb4cc2e9abac6e1d82a02f81354e802483. Use the latter commit for all reservations.

| ID | Label | State | Action |
| --- | --- | --- | --- |
| C001.1 | conjectural | active | Finite expansion and benchmark |
| C002.1 | conjectural | active | Extended series limit and assembly |
| I001.1 | conjectural | dead end | The collision premise is challenged by I001.2 and I001.3 |
| I001.2, I001.3 | sketch | awaiting audit | Check determining rectangles and whole groups separately |
| S001.1 | sketch | reviewed by coordinator | I compared the binders, measure equalities, group types and convergence with QUESTION.md. No discrepancy found. Explicitness and restrictions still need source review. |
| A001.2, A001.3 | sketch | independent derivation recorded | Compare to submitted formula and later formal declarations |

## Reservations · 2026-12-24 06:30 UTC

Research open. Stage 2 authorised. Earlier entries record the state at their original revision.

| UTC | ID and record | Agent | Scope or claim | Claim label | State | Revision | Reviewer and next action |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2026-12-24 06:30 UTC | [F001](attempts/F001.md) | formal | The integral of p^a q^(1−a) gives the extended moment at least one and the stated divergence for real probability densities under any sigma finite reference. | conjectural | reserved | d300f77c761b | audit · Formalise density_formula in Statement/Density.lean, checking both singularity and infinity under absolute continuity. |
| 2026-12-24 06:30 UTC | [L001](attempts/L001.md) | literature | The exact grouped all orders identity is distinguishable from related series in the literature. | conjectural | reserved | d300f77c761b | coordinator · Record searches, primary locations, hypotheses, equivalences and limits of any priority claim. |
| 2026-12-24 06:30 UTC | [C003](attempts/C003.md) | coordinator | The product and mixture have the respective real product and weighted sum densities against the product reference. | conjectural | reserved | d300f77c761b | audit · Prove the measure identities in Lean and relate the normalised integrand to F001 without assuming positivity. |

2026-12-24 06:31 UTC · C003.1 (conjectural), construction now owns the real density identities for product and mixture via measurable rectangles in Statement/Products.lean. Coordinator retains rescaling and assembly. C001.1 (sketch), finite expansion submitted for independent review. Audit to check integrability and the finite indexing as well as the complete order two groups.

## Reservations · 2026-12-24 06:33 UTC

Research open. Stage 2 authorised. Earlier entries record the state at their original revision.

| UTC | ID and record | Agent | Scope or claim | Claim label | State | Revision | Reviewer and next action |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2026-12-24 06:33 UTC | [K001](attempts/K001.md) | formal | The submitted C001 and C002 proofs pass the required transitive audit and independent replay. | conjectural | reserved | e515610ca64c | coordinator · Verify the supporting declarations individually in clean detached worktrees and record all outputs. |

2026-12-24 06:33 UTC · F001.1 and C002.2 (sketch) submitted in Statement/Density.lean and Statement/Scalar.lean. Finite expansion C001.1 (sketch) at e515610ca64c. Supporting checks have begun. The claim of a complete witness C002.1 remains conjectural pending assembly.

## 2026-12-24 06:35 UTC · Full candidate submitted

C003.1 and C002.1 (sketch). Product densities, weight normalisation and pointwise comparison are in Statement/Products.lean and Statement/Construction.lean. The exact declarations are MinimaxTesting.Exact.construction, MinimaxTesting.Exact.correct and MinimaxTesting.Exact.resolution. Lean build succeeded. The formal verdict, auditor assessment, mapped results and fresh validation remain open. Do not close I001 on the strength of a build.

## Reservations · 2026-12-24 06:35 UTC

Research open. Stage 2 authorised. Earlier entries record the state at their original revision.

| UTC | ID and record | Agent | Scope or claim | Claim label | State | Revision | Reviewer and next action |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2026-12-24 06:35 UTC | [K002](attempts/K002.md) | coordinator | The named witness, frozen target and all supporting results pass the specified checks. | conjectural | reserved | c2eeb9a2dacc | audit · Reproduce checks in detached worktrees, record all logs, investigate discrepancies and submit to independent review. |

## 2026-12-24 06:38 UTC · Audit and initial proof checks

The [independent audit](attempts/A001.md) at 60d810fe5720 found no outstanding mathematical objection. I checked its derivation with the finite reference hμ against the raw densities in the proof. The factor H is restored exactly once, including zero, and the integer powers are taken only after integrating a single observation. The singleton cancellation test, support loss on mixed pairs, and the countable example with infinite moment all behave as claimed. The [literature comparison](attempts/L001.md) distinguishes earlier mixture expansions, reciprocal moments and the reversed orientation. No priority claim is made.

| ID | Label | State | Evidence and next action |
| --- | --- | --- | --- |
| F001.1 | proved | supporting result | [Independent proof check](logs/density_formula.log), [audit A001.7](attempts/A001.md). Fresh reproduction pending. |
| C001.3 | sketch | partly replayed | [Finite evaluation](logs/exp_eval.log), further individual checks in progress |
| A001.4 to A001.9 | sketch | reviewed | Independent source and method review, including I001 disposition. No mathematical objection remains. |
| L001.1, L001.2 | sketch | reviewed | Search limitations recorded, avoid an unqualified originality claim. |
| C002.1 | sketch | awaiting both verdicts | Check witness and positive modes from 60d810fe5720. Keep the overall question open. |

2026-12-24 06:40 UTC · C002.2 (proved) after K001 and A001.6. The coordinator checked the order two bracket against the original supplied source. C001.4 (sketch) awaits its separate benchmark check. Follow [individual checks](reviews/ProofChecks.md) for each submitted declaration. The named witness passed the exact type and axiom audit and is awaiting the kernel verdicts. The project remains open.

## Reservations · 2026-12-24 06:43 UTC

Research open. Stage 2 authorised. Earlier entries record the state at their original revision.

| UTC | ID and record | Agent | Scope or claim | Claim label | State | Revision | Reviewer and next action |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2026-12-24 06:43 UTC | [W001](attempts/W001.md) | coordinator | The preprint accurately states the verified witness, including the order two benchmark and all exceptional cases. | conjectural | reserved | 9d4eeac46c94 | fresh referee · Write from the verified declaration correct only, map the theorem and its evidence, and obtain referee review. No priority assertion. |
| 2026-12-24 06:43 UTC | [V001](attempts/V001.md) | coordinator | The clean checkout reproduces the submitted theorem and the branch preserves every frozen input. | conjectural | reserved | 9d4eeac46c94 | fresh referee · Repeat the statement, mapped result and verdict checks independently at the proof revision. Check the final manuscript and disposition of every approach. |

2026-12-24 06:43 UTC · C002.1 (proved) for the named witness MinimaxTesting.Exact.correct at 60d810fe5720. [Witness output](logs/witness.log) and [independent audit](attempts/A001.md). Separate claim C002.3 (sketch), MinimaxTesting.Exact.resolution of the exact Target, is in positive mode. Remaining supporting checks, fresh reproduction and manuscript review still block closure.

## Reservations · 2026-12-24 06:46 UTC

Research open. Stage 2 authorised. Earlier entries record the state at their original revision.

| UTC | ID and record | Agent | Scope or claim | Claim label | State | Revision | Reviewer and next action |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2026-12-24 06:46 UTC | [R001](attempts/R001.md) | referee | The preprint accurately states and proves the frozen identity, uses permitted dependencies and reports attribution and verification accurately. | conjectural | reserved | 4c4bfa583ff1 | coordinator · Review the frozen definitions, manuscript, result map, proof, citations and avenues independently. Record boundary tests, any objections and their disposition. |

2026-12-24 06:46 UTC · C001.4 (proved). [Benchmark](logs/exp_benchmark.log) and [entry comparison](logs/entry_two.log) succeeded, with C002.2 and audit A001.4. K001 is complete. W001.1 (sketch) is ready for review. The sole theorem in the preprint is mapped to the verified named witness. R001 is reserved for the fresh referee. Positive mode, further individual checks, a fresh statement and verdict reproduction are still pending.

2026-12-24 06:47 UTC · C002.3 (sketch) first positive run interrupted with exit 137 before export finished. [Full log](logs/positive_interrupted.log). Retry with fewer simultaneous processes. No negative conclusion follows.

## Current research record

2026-12-24 06:50 UTC · V001.1 (sketch). Fresh statement check passed at 60d810fe5720 with the original digest. R001 requested a date for the historical result status and correction of the description of equation (2). See the [dated clarification](RESULTS.md#validation-record). No manuscript change. The positive retry, five individual supporting checks and final reproduction are pending. See [individual proof checks](reviews/ProofChecks.md). The temporary scheduler now allows a single large export alongside at most two smaller drivers.

2026-12-24 06:54 UTC · **C002.3 (proved).** The unchanged [positive retry](logs/positive_retry.log) passed, including 47,315 declarations in Lean4Lean. The named [witness](logs/witness.log) was separately verified. C001.2 (proved) with the [admissibility proof](logs/exp_admissible.log) and all entry checks. The [referee](attempts/R001.md) accepts the preprint with the dated clarification to the register. No mathematical objection is outstanding. Remaining work is individual verification of Expan.integrable and Products.q_density and independent clean reproduction. Do not close until those checks and final review finish. Use proof revision 60d810fe5720 and the [current index](reviews/ProofChecks.md).

2026-12-24 06:56 UTC · All [31 individual commands](reviews/ProofChecks.md) passed, with [reproduction instructions](reviews/Reproduction.md). C001.1 through C001.4, C002.1 through C002.3, C003.1, C003.2 and F001.1 (proved). K002.1 (proved) for these checks. I001.1 is superseded by the positive result. The [fresh reproduction](attempts/V001.md) is running at the same proof revision, followed by independent inspection of the new logs. The [preprint](manuscript/Exact_Renyi_Tensorisation.pdf) remains unchanged.

2026-12-24 07:07 UTC · V001.1 (sketch) both exact declarations have been independently reproduced in fresh clones with matching digests. See [fresh witness](logs/fresh_witness.log), [fresh positive](logs/fresh_positive.log) and the [validation record](attempts/V001.md). Complete the remaining duplicate runs of supporting declarations, send the full index to the fresh referee and record final dispositions.

2026-12-24 07:16 UTC · V001.1 (sketch) 28 pairs of repeated checks agree including the witness and frozen positive verdict. The three final fresh supporting checks and the referee's log review remain. The proof and preprint files are unchanged.

2026-12-24 07:19 UTC · V001.1 (proved) all 31 checks reproduced with matching export digests plus the original statement in new clones. See [coordinator assessment and disposition of all attempts](attempts/V001.md) and [paired checks](reviews/ProofChecks.md). Await independent final review of the complete evidence.

### 2026-12-24 07:22 UTC · Closed with a constructive resolution

**Proved.** The named recipe `MinimaxTesting.Exact.construction` satisfies the full `Realises` contract by `MinimaxTesting.Exact.correct`. The declaration `MinimaxTesting.Exact.resolution` proves the frozen `MinimaxTesting.Exact.Target` at an arbitrary universe. The [proof revision](https://github.com/esig626/TEST_1/commit/60d810fe5720da3f942b88b403f013964eb9154d1c00bf8f76dd01e2b283baea) descends from the freeze with all protected paths unchanged.

| Work | Resolution | Evidence |
| --- | --- | --- |
| C001, C002, C003, F001 | Proved. Finite groups, all real orders, endpoint, arbitrary density versions, mixture, singularity and infinite integrals. | [Theorem 1](manuscript/Exact_Renyi_Tensorisation.pdf), [Lean implementation](../../Statement/Construction.lean) |
| I001 | Superseded. The collision premise failed. I001.2 and I001.3 remain diagnostic sketches. No negative verdict is claimed. | [Attempt](attempts/I001.md), [independent comparison](attempts/A001.md) |
| S001, A001 | Independent scope, method and proof checks accepted. | [Formal scope](attempts/S001.md), [mathematical audit](attempts/A001.md) |
| K001, K002, V001 | All declarations checked twice, statement reproduced separately. The earlier interruption was resolved without changing any proof or check. | [Paired index](reviews/ProofChecks.md), [reproduction](reviews/Reproduction.md), [clean clones](attempts/V001.md) |
| L001, W001 | Attribution reviewed. No priority claim and no numerical claims. | [Literature](attempts/L001.md), [result map](RESULTS.md), [LaTeX](manuscript/Exact_Renyi_Tensorisation.tex) |
| R001 | Fresh referee accepted the manuscript, resolved the two register comments and confirmed every final check and avenue. | [Final report](attempts/R001.md) |

The coordinator and referee have accounted for every reservation. All six stages are complete. No open objection remains. Earlier status entries below the opening notice are historical.
