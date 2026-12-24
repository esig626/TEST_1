# Verified results and manuscript register

**Closed · constructive resolution proved · 24 December 2026.** [Final review](#validation-record) · [Preprint](manuscript/Exact_Renyi_Tensorisation.pdf) · [All kernel checks](reviews/ProofChecks.md)

See the [preprint map](#preprint-map--exact-tensorisation-of-rényi-divergence-against-a-mixture-of-product-measures), [individual proof checks](reviews/ProofChecks.md) and [latest validation entries](#validation-record). The opening entry below is retained as the historical record of the freeze.

## Stage 1 record · 24 December 2026

There are no verified results yet. The freeze checks concern propositions alone. Preserve superseded rows and record the cause of any retraction.

## Mathematical results

| Preprint and location | Claim ID | Exact Lean declaration and type | Module and proof revision | Axiom report | Export digest and both replay logs | Independent audit |
| --- | --- | --- | --- | --- | --- | --- |

## Certified computations

| Preprint and location | Claim ID | Exact data and revision | Code and command | Certificate and error bound | Independent code, auditor and result |
| --- | --- | --- | --- | --- | --- |

## Validation

| Preprint revision | Fresh context referee and report | Objections and corrections | Coordinator and fresh checkout | Commands, rerun logs and exit status | Remaining avenues and decision |
| --- | --- | --- | --- | --- | --- |

No manuscript claim may outrun its evidence. Record the exact extent of any impossibility result. No final ruling is possible without a complete result, independent review, proof replay and a documented disposition of every outstanding avenue.

## Supporting check at 2026-12-24 06:38 UTC

F001.1 (proved). [MinimaxTesting.Exact.density_formula](../../Statement/Density.lean) gives the extended density integral, its lower bound one and equality with the frozen divergence for probability measures represented by the stated real functions. Source revision `c2eeb9a2dacceb195f8a37c493c05c65c737c840f2d75715071bc6b95b1205b2`. [Audit A001.7](attempts/A001.md) and [axioms, digest and replays](logs/density_formula.log). No manuscript or final verdict recorded at this stage.

## Supporting checks at 2026-12-24 06:40 UTC

C002.2 (proved). [MinimaxTesting.Exact.scalar_series](../../Statement/Scalar.lean) proves coefficient nonnegativity, the exact coefficient at order two and the series identity throughout the closed unit interval. Revision `c2eeb9a2dacceb195f8a37c493c05c65c737c840f2d75715071bc6b95b1205b2`. [Audit A001.6](attempts/A001.md) and [axioms, digest and replays](logs/scalar_series.log). The [individual checks](reviews/ProofChecks.md) link to each checked type and list work still pending.

## Verified witness

C002.1 (proved). [Statement.Construction](../../Statement/Construction.lean), `MinimaxTesting.Exact.correct : MinimaxTesting.Exact.Realises.{u} MinimaxTesting.Exact.construction`. Source `60d810fe5720da3f942b88b403f013964eb9154d1c00bf8f76dd01e2b283baea`. [Independent audit A001.8](attempts/A001.md) and [witness check](logs/witness.log), SHA256 `2bf82b60800f812abb9e28f107b671a0cac591e00828adb82d617edf2b2db61a`. Existence at the frozen verdict type is checked separately.

## Preprint map · Exact tensorisation of Rényi divergence against a mixture of product measures

[PDF](manuscript/Exact_Renyi_Tensorisation.pdf) · [LaTeX](manuscript/Exact_Renyi_Tensorisation.tex) · [individual declarations, exact source types and replay logs](reviews/ProofChecks.md) · [independent review of the mathematics](attempts/A001.md) · [literature comparison](attempts/L001.md)

| Preprint and location | Claim and label | Exact Lean declaration and type | Module and proof revision | Axioms | SHA256 and both kernel logs | Independent audit |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 1, equations (1) to (4), including the order two specialisation in the proof | C002.1, proved | `MinimaxTesting.Exact.correct : MinimaxTesting.Exact.Realises.{u} MinimaxTesting.Exact.construction` | [Statement.Construction, 60d810fe5720da3f942b88b403f013964eb9154d1c00bf8f76dd01e2b283baea](https://github.com/esig626/TEST_1/blob/60d810fe5720da3f942b88b403f013964eb9154d1c00bf8f76dd01e2b283baea/Statement/Construction.lean) | propext, Classical.choice, Quot.sound | [2bf82b60800f812abb9e28f107b671a0cac591e00828adb82d617edf2b2db61a](logs/witness.log) | [A001.4 to A001.8](attempts/A001.md) |

Theorem 1 is the sole labelled mathematical result. Definitions (1) and (2) use `Expan.recipe`, `Expan.entry`, `Expan.scalar` and `binCoeff`. The finite identity (3) is `Expan.eval`. The integral representation (4) is the local equality `hz` with `hpoint` and `hg` in `correct`. Nonnegativity of each group is `hg0` there. The endpoint is `scalar_series`, and the independent definition of divergence is connected by `density_formula`. The order two identity uses `Expan.benchmark` with the coefficient supplied by `scalar_series`. These statements are all in the witness export. Links to separate checks are in the individual index. There are no computations, other theorems, propositions, lemmas or corollaries in the preprint.

## Validation record

**2026-12-24 06:50 UTC · Editorial clarification following R001.** The opening record describes the freeze. For the map of [the preprint at e54ba7b6661b](https://github.com/esig626/TEST_1/tree/e54ba7b6661bbba02ac19062af0b9aa3c4faefa05e785a119a302b6f9c6ffa9b/research/exact/manuscript), equation (1) defines the group and equation (2) states the divergence identity. Read the phrase “Definitions (1) and (2)” in the original map accordingly. The mathematical statement, source and PDF are unchanged. [Fresh statement check](logs/fresh_statement.log) at 60d810fe5720 repeated the original digest and 24,999 declarations.

### Verdict and referee review · 2026-12-24 06:54 UTC

C002.3 (proved). [Statement.Construction](https://github.com/esig626/TEST_1/blob/60d810fe5720da3f942b88b403f013964eb9154d1c00bf8f76dd01e2b283baea/Statement/Construction.lean), `MinimaxTesting.Exact.resolution : MinimaxTesting.Exact.Target.{u}`. The existential witness is the definition used in Theorem 1. [Axiom list and both replays](logs/positive_retry.log), export `de7b23fc2bd891238341b8a55fa207a23b7c7fbda4ae29f71614e65d506e09b6`, exit 0. [Earlier interruption](logs/positive_interrupted.log) and [retry record](attempts/K002.md). [Independent source audit](attempts/A001.md).

| Preprint revision | Fresh context referee | Objections and corrections | Coordinator | Remaining validation |
| --- | --- | --- | --- | --- |
| [e54ba7b6661bbba02ac19062af0b9aa3c4faefa05e785a119a302b6f9c6ffa9b](https://github.com/esig626/TEST_1/tree/e54ba7b6661bbba02ac19062af0b9aa3c4faefa05e785a119a302b6f9c6ffa9b/research/exact/manuscript) | [R001](attempts/R001.md), accepted | Two editorial points in this register resolved at 659ef5d9ea1d. No preprint change. | [V001](attempts/V001.md) | Finish individual checks, clean reproductions and referee log review. |

### Supporting verification · 2026-12-24 06:56 UTC

All 29 supporting declarations and both exact declarations passed individual checks. The [declaration index](reviews/ProofChecks.md) gives a source link to the type, revision, axioms, digest and log for each. [Reproduction commands](reviews/Reproduction.md) use the protected scripts unchanged. The [full record](attempts/K002.md) preserves the first interrupted positive run and the successful retry.

### Fresh verdict checks · 2026-12-24 07:07 UTC

| Declaration | Proof revision | Initial run | Fresh clone | Result |
| --- | --- | --- | --- | --- |
| `MinimaxTesting.Exact.correct` | 60d810fe5720 | [witness](logs/witness.log) | [witness](logs/fresh_witness.log) | Same digest, both kernels accepted, 47,313 declarations |
| `MinimaxTesting.Exact.resolution` | 60d810fe5720 | [positive](logs/positive_retry.log) | [positive](logs/fresh_positive.log) | Same digest, both kernels accepted, 47,315 declarations |

The full revision, export digests and allowed axioms appear in the linked logs. The [fresh statement](logs/fresh_statement.log) also has the original digest. Intermediate results are recorded separately in the [index](reviews/ProofChecks.md).

### Complete coordinator reproduction · 2026-12-24 07:19 UTC

The [index](reviews/ProofChecks.md) contains both successful runs for each of the 31 proof declarations, including the two exact declarations and all 29 auxiliary results. All 31 pairs agree on the exported digest, permitted axioms and Lean4Lean count. Both kernels accepted every export and both comparisons of each export succeeded. The frozen statement also reproduced independently. [V001](attempts/V001.md) records the four clean clones, pins, checks and disposition of every avenue. The proof revision and the submitted preprint have not changed.

### Final validation · 2026-12-24 07:22 UTC

**Theorem 1 and the frozen positive target are proved.** The [fresh referee](attempts/R001.md) accepted the preprint and inspected the complete [evidence revision](https://github.com/esig626/TEST_1/commit/c389f1d6f34c5d410ff54f812e4bbcea67d8edeafbb6ac0fdaefd560d5cccaf8). All 62 proof rows and both statement runs agree in their respective pairs. The report confirms the four fresh clones, unaltered inputs, permitted axioms and matching digests. An additional timing message in the pointwise log was checked and has no effect on the successful result. Both register comments are resolved. [Disposition of all avenues](BOARD.md#current-research-record). No further verification, manuscript correction or referee action is outstanding.
