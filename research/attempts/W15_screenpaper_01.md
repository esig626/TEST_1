# W15 · Screening and simultaneous minimax guarantees

[Board](../BOARD.md#work-available) · [Manuscript](../manuscripts/screening.md) · [Proof map](../manuscripts/screening.md#formal-record)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W15_screenpaper_01 / W15 |
| Agent and date claimed | screenpaper, 2026-12-21 |
| Starting revision | 211bc2943908f6b29f72c0b4f42a13b8797f1611b01764b527ddc53dc4bbd0b8 |
| Exact question and method | Give the all-cell probability statements for actual completed outputs, scale promise and general pilot, precise finite limitations, asymptotic guarantees and costs. |
| Dependencies and their verification status | Classification, T31, T38 and T40 at c81c698. W4, W5 and W9–12. |

## Claims

The coordinator published the claim at `7018ba981b27f462950c0713e1cccabcfb2ac77627d6faa5f8ad93dd51509326` on `research/strong-converse`. The labels below apply to the exported mathematical results. Final review of the exposition and the independent repeat are separate.

Fix $n\ge1$, $M\ge2$, arbitrary laws on one measurable space per cell, the frozen error $r$, full mixture converse $B_{\rm mix}$ and Fourier bound $T$ with the mean law and order $M+2$. Write $a_{ij}$ for the integral of the minimum of two densities under that law. Use fixed off-diagonal readings accurate to $2^{-b}$ and define quiet by all readings $\le2^{1-b}$. Fix integers $L\ge1$, $Q\ge440M^3$ and $K=2Ln(n+1)M(M+1)$. Only active cells need [Pilot.Replies](../../Statement/PilotProgram.lean#L28) at $b,Q$. This includes closeness and the endpoint requirements on every cumulative prefix and pair, with dyadic numerators in range on distinct pairs. The diagonal has a true-CDF extension and is skipped. Functions are fixed across all random tapes.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument and dependencies |
| --- | --- | --- | --- |
| W15-P, Theorem 1 | Every such cell and all admissible readings. Active implies a pair with $a_{ij}\ge2^{-b}$. If all distinct overlaps vanish or one reaches $2^{-b_0}$, take $b=b_0+2$ and quiet is equivalent to all vanishing. Without a promise take $b=\ell(4M)+n^2+s_0$, $s_0\ge0$ integral. Quiet implies $r<2^{-n^2-s_0}$ and gives the two stated decisions when $2^{-s_0}\le\min(\varepsilon,1-\varepsilon)$. | proved | [T31](T31_coord_19.md), [T38](T38_coord_22.md), [T40](T40_coord_24.md) and [C1](C1_cert_01.md). |
| W15-D, Theorem 2 | In either mode each active cell has a uniform tape subset of mass at least $1-2/K$ on which the actual paid program returns a numerator and a positive denominator with $0\le T-y\le\min(110M^2r/Q,220M^2T/Q,r/(4M))$. The one-letter dyadic inputs have witnesses at all precisions. | proved | [T27](T27_coord_17.md), [T33](T33_coord_20.md), [T39](T39_coord_23.md), [T40](T40_coord_24.md), [W14](W14_executionpaper_01.md). |
| W15-G, Theorem 3 | Any array of finite answer laws has measurable index maps with uniform marginals under one uniform real. For each fixed compatible set of certified inputs with common $L$, some measurable event of mass at least $1-1/(2L)$ gives soundness at every admissible cell. Almost surely soundness holds eventually in $n$, uniformly in $M\ge2$. | proved | [Joint.JointGrid](../../Statement/JointGrid.lean#L14), [T40](T40_coord_24.md), [T22](T22_allcells_01.md) and [T23](T23_allcells_02.md). Apply [DecisionClaims](../../Statement/Resolution.lean#L27) to supply the certified inputs. |
| W15-F, Theorem 4 | On that event active and promised cells have [Bounds](../../Statement/AllCellsTests.lean#L33) and [Direct](../../Statement/JointLaw.lean#L25). For every path with no designated exception at any admissible cell and every $0<\varepsilon<1$, [Samples](../../Statement/AllCellsTests.lean#L58) holds for admissible sizes and their permanent tails. Exact threshold equivalences hold deterministically in every cell by quantifying over every power $k+2$ with integer $k\ge0$. | proved | [W4](W4_coord_04.md), [T30](T30_coord_18.md), [T40](T40_coord_24.md). |
| W15-L, Theorem 5 | On the same event and also almost surely, for both ceiling grids and all $\gamma>0$ simultaneously, [FourierTests.Tests](../../Statement/FourierTests.lean#L76) holds with $y$ as the third sequence. No promise is needed. Each array is fixed across growth laws and rates before taking the probability statements. | proved | [T31](T31_coord_19.md), [T38](T38_coord_22.md), [T40](T40_coord_24.md). |
| W15-C, §7 | At all active inputs satisfying the hypotheses, every tape, including any rejected one, satisfies the charged bounds in [Constraint](../../Statement/PathDelivery.lean#L19). For every numerical resource input, [Measured](../../Statement/ResourceBounds.lean#L95) includes the polynomial bound on `allBudgets` with one degree for both paths. | proved | [T36](T36_coord_21.md) and [T39](T39_coord_23.md). |

## Attempt history

| Date and revision | Step | Outcome and scope |
| --- | --- | --- |
| 2026-12-21, `7018ba9` | Read the assignment, frozen experiment, brief, board and verification record. Checked the Lean sources against `c81c698` and followed T31, T38 and T40 through the joint export. | The numerical `Screened` event from T38 alone allows a zero after rejection at tiny risk. W15-G uses the answer before the numerical projection. |
| 2026-12-21, `c81c698` | Traced the allowed replies, pilot thresholds, gain event, integer ratio and quantifiers in [JointLaw](../../Statement/JointLaw.lean) and [JointGrid](../../Statement/JointGrid.lean). | A witness subset of tapes gives a sufficient event. The failure of soundness is contained in the exceptional set's inverse image. No equality is claimed. |
| 2026-12-21, `c81c698` | Compared the sample inclusions, exact order result, limits and counters with the audits. | Kept the finite quiet exception explicit. Used the verified budget expressions and both substitutions. No elapsed-time or peak-memory theorem. |

## Tightness and cost

For each fixed array let $m_E=\lceil\exp(n\gamma)\rceil$ and $m_D=\lceil n\gamma\rceil$ where admissible. The finite results concern the simultaneous event in W15-G. The limits also hold almost surely. In the exponent rows both limits mean the liminf and limsup of $-\log(\cdot)/n$ with $-\log0=+\infty$.

| Test | Full optimized mixture versus $r$ | Numerical bound versus mixture and $r$ |
| --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B_{\rm mix}\le r$ by [F1](F1_formal_01.md). | W15-F gives the same bracket and $1-\sqrt{1-B_{\rm mix}}\le y\le1-(1-B_{\rm mix})^2$ on active and promised cells. A positive quiet risk without a promise violates the lower bracket. W15-P supplies an upper certificate. |
| Error exponent | Both limits agree with $r$ on $m_E$ and $m_D$. | W15-L gives both limits equal to those of $r$ and $B_{\rm mix}$ on $m_E$ and $m_D$, including exact zeros. |
| Success exponent | [W3](W3_coord_03.md) allows exponent $\gamma/2$ for the complement with true exponent $\gamma$ on $m_E$. Both limits vanish on $m_D$. | W15-L gives both limits equal to those of $1-r$ on $m_E$. On $m_D$ both vanish. |
| Rates giving either endpoint | Both sets and every boundary membership agree with $r$ on each of $m_E$ and $m_D$. | W15-L gives the same endpoint sets and boundary memberships on each grid, and equivalence of every real limit of $y$ and $r$. |

Use the [exact schedules](../manuscripts/screening.md#7-precision-and-cost-per-cell) per cell. For $m=M,m_E,m_D$ use the subscript $m$ for substitution into the formulas there. Write $q=Q-440m^3$, $b_m=b_0+2$ or $\ell(4m)+n^2+s_0$ and $j=b_0+2$ or $s_0$, respectively. Let $Z_m=n+m+j+L+q+2$. The cumulative budget $C_{{\rm calls},m}$ counts queries, and $s_m$ is their fractional precision.

| Quantity | General cell | Exponential | Linear |
| --- | --- | --- | --- |
| Analytical formula | One single-observation integral family, two dimension-$M$ Euclidean integrals, $M$ weights, $M+1$ simplex constraints, two scalar parameters | Replace $M$ by $m_E$ | Replace $M$ by $m_D$ |
| Ordered pilot reads, cumulative calls on an active run | $M(M-1)$ at $b_M$ bits, at most $C_{{\rm calls},M}$ at $s_M$ bits | $m_E(m_E-1)$ at $b_{m_E}$, at most $C_{{\rm calls},m_E}$ at $s_{m_E}$ | $m_D(m_D-1)$ at $b_{m_D}$, at most $C_{{\rm calls},m_D}$ at $s_{m_D}$ |
| Optimizer horizon and tape | $N_M$, $H_MB_MR_M$ bits | $N_{m_E}$, $H_{m_E}B_{m_E}R_{m_E}$ bits | $N_{m_D}$, $H_{m_D}B_{m_D}R_{m_D}$ bits |
| Scheduled weighted work and storage | At most $2\,\mathrm{work}_M$ charged on a tape. Both $\mathrm{work}_M$ and $\mathrm{store}_M$ are at most $Z_M^k$. | $Z_{m_E}^k$ bounds both schedule functions | $Z_{m_D}^k$ bounds both schedule functions |

The inputs, setup, reward update, tape, operand widths and storage model are in [W14](../manuscripts/execution.md). Pilot comparisons have a separate reserve. No bound on the cost of evaluating an arbitrary law integral, acquiring a promise, allocating objects in a compiler or constructing an infinite coupled array is asserted.

## Impossibility and recovery

W15 establishes a limitation of this pilot without a scale promise. On the [W5](W5_coord_05.md) family, substituting the off-diagonal minimum into `Precision.reveal_eval` gives overlap $t$. Choosing $t=3\delta$ and readings $2\delta$ makes the pilot quiet at strictly positive risk by `Realization.reveal_risk`. The first gap is the inference from an upper bound on all overlaps to exact vanishing. In promised mode, a positive maximum must reach $4\delta$ and forces a high reading. One positive pair suffices. We assert no minimality.

The separate W5 randomized obstruction covers real additive queries of an observation and its normalized joint density vector with positive tolerances, all admissible reply tables, fixed seed law, measurable positive-output events and almost sure finite dependence at a strictly interior zero-input table. It precludes uniformly separating zero and positive risk with confidence above one half in that model. The proof allows a general readout only under its `Enough` premise. We draw no unrestricted conclusion about oracles that promise exact flooring. The analytic [W4 bound](../manuscripts/fourier.md) retains the finite guarantee independently of computational access.

## Independent audit

* [A18](A18_order_01.md) covers direct precision, all orders and deterministic pilot limits. [A23](A23_screenaudit_01.md) identified the distinction between numerical screening and a completed active run.
* [A24](A24_chargeaudit_01.md) checked the option-valued execution, reindexing of complete and rejected tapes, validity implications, pilot tie and marginal tail proof. [A27](A27_coverage_01.md) reviewed the external access, cost model and the omitted width reserve in earlier informal projections. This manuscript uses the verified counters with that reserve. The audits include independent exact diagnostic code. No numerical diagnostic is a premise here.
* The source checks cover [Saad et al., §4, Algorithm 3](https://arxiv.org/pdf/2003.03830#page=5) for a dyadic rejection draw and strict cumulative lookup, [Vákár and Ong, §10, Lemmas 5–6](https://arxiv.org/pdf/1810.01837v2#page=29) for uniform randomization including failure, and [Howard et al., Appendix A.1, equation (46) and the following paragraph](https://arxiv.org/pdf/1810.08240v10#page=26) for a summable union bound restricted to a tail. They provide context for individual steps. We make no priority claim.
* Fresh review of the completed manuscript remains with the coordinator to arrange. No new formal declaration or numerical computation is proposed.

## Formal verification

These are the archived checks in the [pinned environment](../ENVIRONMENT.md), Lean 4.37.0-rc1 on Linux AArch64 with Lean4Lean and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Each log records only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms, Lean acceptance and successful independent kernel replay. For the joint assertion see the [complete type](../../Statement/Classification.lean#L28-L33), its [components](../../Statement/Resolution.lean#L15-L45) and the [theorem map](../manuscripts/screening.md#formal-record). The [verification index](../VERIFICATION.md) lists repeats and links to full archived output where applicable.

| Claim | Exact type, module and declaration | Revision | Reproduction command | Evidence |
| --- | --- | --- | --- | --- |
| W15-P/D/G/F/L/C | [Statement.Classification](../../Statement/Classification.lean#L28), `MinimaxTesting.classification` | `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127` | `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` | [55477 declarations, exit 0](../logs/classification-c81c698.log) |
| W15-P/D | [Statement.Certified](../../Statement/Certified.lean#L13), `MinimaxTesting.Experiment.certified` | `18ee791a461ab66abaf9a48fe90da1667b3128b78eff7f3a821ed72e6d85aa2b` | `bash scripts/verify.sh theorem Statement.Certified MinimaxTesting.Experiment.certified` | [53564 declarations, exit 0](../logs/certified-18ee791.log) |
| W15-P, precision caveat | [Statement.Precision](../../Statement/Precision.lean#L544), `MinimaxTesting.Precision.results` | `2c59026abdf48ffa9f4e25057970fcfa4f5f85b48d460e7bad82024af7020150` | `bash scripts/verify.sh theorem Statement.Precision MinimaxTesting.Precision.results` | [28011 declarations, exit 0](../logs/precision-2c59026.log) |
| W15-D | [Statement.Streaming](../../Statement/Streaming.lean#L15), `MinimaxTesting.streaming` | `e6d54751e28e28951636cb60de9268a63b46d5d1851686dbfeaf93e30be90d79` | `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` | [53559 declarations, exit 0](../logs/streaming-e6d5475.log) |
| W15-D/G/F | [Statement.Computation](../../Statement/Computation.lean#L87), `MinimaxTesting.computation` | `46391183f3f36a29d6eaf2aac7d5a4d5a622d1634e93b7ec46aabc2cf3bf55a0` | `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` | [54626 declarations, exit 0](../logs/computation-4639118.log) |
| W15-F/L | [Statement.Formal](../../Statement/Formal.lean#L13), `MinimaxTesting.mixtureProof` | `a0bfb55accb2d54f9ab00e650e0eddb715938a50bee3c34c0093ef02cefcfa5a` | `bash scripts/verify.sh f1 Statement.Formal MinimaxTesting.mixtureProof` | [34981 declarations, exit 0](../logs/f1-a0bfb55.log) |
| W15-D/F/L | [Statement.Synthesis](../../Statement/Synthesis.lean#L17), `MinimaxTesting.FourierTests.synthesis` | `01d1a31912cdc900ff6f8273a8f94041d87ea8f5db9fff3035515855ced43e8c` | `bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis` | [53521 declarations, exit 0](../logs/synthesis-01d1a31.log) |
| W15-L, benchmark gap | [Statement.GapRecovery](../../Statement/GapRecovery.lean#L84), `MinimaxTesting.Gap.recovery` | `722fa9d6189265c2eae6b7b4b1d065931afb326a613cb598daa33fc8139383af` | `bash scripts/verify.sh theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [34401 declarations, exit 0](../logs/gap-722fa9d.log) |

## Outcome

Drafted [screening.md](../manuscripts/screening.md) from the verified results. The [board](../BOARD.md#research-avenues) tracks the scope of the related [W13](W13_ratepaper_01.md) and [W14](W14_executionpaper_01.md) manuscripts. The fresh manuscript referee and the coordinator's independent repeat of Classification at `c81c698` remain separate validation steps. No Lean jobs were run for this writing assignment.

## Final validation

**Validated 2026-12-21.** The [independent referee](V15_screenverify_01.md) accepted the manuscript at `3080879`. The coordinator reran `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` at detached clean revision `c81c698` in the [pinned environment](../ENVIRONMENT.md). Both frozen checks passed. The transitive audit reported `[propext, Classical.choice, Quot.sound]`. Lean accepted and Lean4Lean replayed 55,477 declarations with exit 0. See the [clean log](../logs/clean-classification-c81c698.log). The [verification index](../VERIFICATION.md) records the repeats for the other cited targets. No open referee objections remain in the stated scope.
