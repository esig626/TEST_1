# Verified results and manuscript register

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
