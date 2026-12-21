# Attempt record

[Board](../BOARD.md) · [Preprint](../manuscripts/sampling.md) · [Formal map](../manuscripts/sampling.md#formal-record)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W11_samplingpaper_01 / W11 |
| Agent and date claimed | samplingpaper, 2026-12-21 |
| Starting revision | `f161f8a07185f7fdb91b7d336ad18b3d78494b4ef58a8d8818a187047912503b`, assignment published at `a2e1b67` |
| Exact question and method | Write the verified one-observation sampling, approximation and ideal finite budget argument, with the fixed-reply access model explicit. |
| Dependencies and their verification status | Computation at 4639118, T13–19, validated analytical comparisons, Streaming. |

## Claims and history

The following labels refer to the mathematical results at the recorded sources. Validation of the manuscript is a separate step. All proofs and references are mapped in [the formal record](../manuscripts/sampling.md#formal-record).

| Claim | Scope and exact type | Label | Dependencies |
| --- | --- | --- | --- |
| W11-P, Lemmas 2–3 | For every frozen cell, the finite pushforward and fixed prefix law give the stated path errors. For every code ordering, with exact endpoints and uniform prefix error $\delta\ge0$, $0\le\beta\le1$, the summed unnormalized error is at most $6n(d+2)^M M^{n+2}\delta$ for unit-interval tests on the box. [SamplingClaims](../../Statement/ComputationBase.lean#L17-L42), [per_pair_control](../../Statement/RoundedProposal.lean#L49) and [proposal_error](../../Statement/ProposalError.lean#L31) include the exact restrictions on the positive mass estimate. | proved | [T13](T13_coord_10.md), [T15](T15_pushforward_01.md), [T16](T16_coord_11.md), [W9](W9_optimizer_01.md) |
| W11-C, Lemma 4 | [SamplingClaims, lines 44–95](../../Statement/ComputationBase.lean#L44-L95). The stated pair digits give a two-exponent table with $(n+1)(nd+1)^2$ padded slots. The pooled draw recovers $P(\varphi)/A'$ for every vector test at positive total. Both ordered orientations contribute half their own unnormalized mass. | proved | [T14](T14_convolution_01.md), T15–16 |
| W11-S, Lemma 5 and Theorem 1 | [General sampler](../../Statement/ComputationBase.lean#L96-L116) under (11), (14) and the horizon condition, and [concrete parameters](../../Statement/ComputationBase.lean#L118-L140). The zero case returns good zero. For any off-diagonal overlap at least $2^{-b}$, natural $b$, integer $K>0$, arbitrary codes and fixed admissible replies, (2) gives failure of [good](../../Statement/SamplingRisk.lean#L13-L16) with probability at most $1/K$ for fresh ideal draws. | proved | T13–17, [T19](T19_coord_13.md), [W4](W4_coord_04.md), W9 |
| W11-G, Lemmas 6–7 | [GainGuarantees](../../Statement/GainGuarantees.lean#L11-L61), [AverageGuarantees](../../Statement/GainAverage.lean#L116-L126). For positive integer $M,Q$ and nonnegative data, the pulled rounded gains err by at most $1/Q$. For natural numerators with positive denominators the integer tests, update, operand bounds and exact average with final denominator factor $N$ apply to every represented sequence and positive horizon. | proved | [T17](T17_gain_01.md) |
| W11-R, Lemma 8 | [Random.Guarantees](../../Statement/RandomResult.lean#L10). For arbitrary integer frequencies with positive total and fixed exact prefix, bounded attempts and bisection give the stated tape counts. Single-call conditioning is for positive caps only. In the adaptive tree, unconditional successful masses dominated by ideal probabilities with deficit at most $\rho$ lose at most $H_0\rho$ in the unit test at depth $H_0$. | proved | [T18](T18_random_01.md). The endpoint formula linking to [W12](W12_tapepaper_01.md) uses [Counts.numerator_eq](../../Statement/CountsPrefix.lean#L25-L32). |

2026-12-21. After publication of W11, I read the frozen problem, brief, board, T13–19 and audits A12–13. I compared the joint propositions and their dependencies with the manuscript. The proof of approval uses the input experiment as witness on the sufficient interval (16). The exported event only asks for some matching witness. The manuscript preserves this distinction and uses no separate execution theorem. A fixed cumulative function is required before randomness. Approximate replies are real in the ideal theorem, and a dyadic input grid can give rational corrected endpoints. There is no numerical evidence in the paper.

## Tightness and cost

Fix an arbitrary array before comparing positive rates, using only admissible linear cells. Write $B$ for the full mixture, $r$ for the frozen risk. For finite conclusions on $y$ assume the good event, and for a path assume eventual approval. The references are [W4](../manuscripts/fourier.md#formal-record), [W3](../manuscripts/mixture-gap.md#formal-record) and [§8](../manuscripts/sampling.md#8-statistical-implications-and-limits-of-the-guarantee).

| Test | Full mixture | W11-S and scope |
| --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B\le r$ | Same inequalities for $y$, hence $1-\sqrt{1-B}\le y\le1-(1-B)^2$. Finite sufficient and necessary tests are separate. |
| Error exponents | Both lower and upper limits match $r$ on each grid. | Both match on exponential paths and both match on linear paths, with simultaneous zeros and $-\log0=+\infty$. |
| Success exponents | Possible factor-two loss on exponential paths. Both limits vanish on linear paths. | Both limits match on exponential paths by $1-r\le1-y\le3(1-r)$. Both vanish on linear paths. |
| Endpoint rates | Each endpoint set agrees with the corresponding risk set including boundaries under either law. | The same holds separately on exponential and linear grids when every path has eventual approval. A single-cell probability does not imply this hypothesis. |

Use [the exact substitution table](../manuscripts/sampling.md#exact-dependence-on-the-growth-law). The ideal scale or all-zero case must be supplied. Each prefix is a probability of a joint density predicate on one observation. Access to the law, the ordering and exact threshold comparisons are external.

| Quantity | General | Exponential $m_E=\lceil e^{n\gamma}\rceil$ | Linear $m_L=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| Joint slots | $(d+2)^M$ | $(d_E+2)^{m_E}$ | $(d_L+2)^{m_L}$ |
| Simplex coordinates, constraints | $M,M+1$ | $m_E,m_E+1$ | $m_L,m_L+1$ |
| Prefix tolerance | $2^{-s}$ | $2^{-s_E}$ | $2^{-s_L}$ |
| Ideal draws | $M^2Q^3+2KQ^2$ | $440^3m_E^{11}+2K_E\,440^2m_E^6$ | $440^3m_L^{11}+2K_L\,440^2m_L^6$ |
| Padded slots per pair | $(n+1)(nd+1)^2$ | $(n+1)(nd_E+1)^2$ | $(n+1)(nd_L+1)^2$ |

The pair-first ordering gives grouped mass from two endpoints and a within-block cumulative value from one additional endpoint. These are identities. The joint sampling and arithmetic statements leave total query counts, time and storage for an implementation unassessed. See [A13-C](A13_arithmetic_01.md#a13-c-cost-scope-and-recovery) for separate informal estimates. No impossibility claim is made.

## Independent audit

[A12](A12_sampling_01.md) checked adverse replies, empty bins, opposite orientations, zero denominators and the normalized expectation. [A13](A13_arithmetic_01.md) checked the final probability bound, budgets, integer comparison signs, cap conditioning and average size. Their records include primary comparisons and separate exact diagnostics. Neither the diagnostics nor their implementation estimates are quoted as verified claims.

## Formal verification and outcome

The [pinned environment](../ENVIRONMENT.md) uses Lean 4.37.0-rc1 and Lean4Lean. The following logs report only `propext`, `Classical.choice` and `Quot.sound`, acceptance by both kernels and exit 0. For each row the command is `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y` with the indicated substitutions.

| Claims | Exact type | Source revision | X | Y | Log |
| --- | --- | --- | --- | --- | --- |
| W11-P/C/S/G/R | [Joint theorem](../../Statement/Computation.lean#L87-L98) with the base types above | `46391183f3f36a29d6eaf2aac7d5a4d5a622d1634e93b7ec46aabc2cf3bf55a0` | Computation | computation | [54,626 declarations](../logs/computation-4639118.log) |
| W9 background | [Streaming](../../Statement/Streaming.lean#L15-L78) | `e6d5475` | Streaming | streaming | [53,559 declarations](../logs/streaming-e6d5475.log) |
| W4 background | [Synthesis](../../Statement/Synthesis.lean#L17) | `01d1a31` | Synthesis | FourierTests.synthesis | [53,521 declarations](../logs/synthesis-01d1a31.log) |
| W3 background | [GapRecovery](../../Statement/GapRecovery.lean#L84) | `722fa9d` | GapRecovery | Gap.recovery | [34,401 declarations](../logs/gap-722fa9d.log) |

The [draft](../manuscripts/sampling.md) is ready for an independent fresh-context referee. The coordinator handles publication and clean repetition at the recorded revision. No additional Lean run was started for this writing assignment. The separate [finite tape work](W12_tapepaper_01.md) treats composition with the actual integer rows and joint confidence.

## Referee decision

[Fresh review](V11_samplecheck_01.md) of `8e3fccd` led to corrections at `f7e021a`. The revised paper clarifies the rounded gain, integer thresholds, diagonal convention and conditional branch masses. The referee accepted the changes. Independent validation is running in a separate checkout of `4639118`.

## Final validation

**Validated 2026-12-21.** The [fresh referee](V11_samplecheck_01.md) accepted the manuscript at `f7e021a`. The coordinator independently ran `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` in the [pinned environment](../ENVIRONMENT.md) at detached revision `4639118`. All frozen checks passed. The transitive axiom list was `[propext, Classical.choice, Quot.sound]`. Lean accepted and Lean4Lean replayed 54,626 declarations with exit 0. See the [log](../logs/clean-computation-4639118.log). No open referee objection remains in this scope.
