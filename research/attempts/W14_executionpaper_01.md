# W14 · Integer execution of the Fourier estimator

[Board](../BOARD.md#work-available) · [Manuscript](../manuscripts/execution.md) · [Source map](../manuscripts/execution.md#formal-record) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W14_executionpaper_01 / W14 |
| Agent and date claimed | executionpaper, 2026-12-21 |
| Starting revision | 47604c5bac68719e3493fb05e485770551c82112f13e0124a084ffea59384a91 |
| Exact question and method | Describe the active estimator, exact schedule, charged path, operand bounds, and arithmetic and storage model with explicit substitutions. |
| Dependencies and their verification status | Classification, T27–29, T32–37 and T39 at c81c698. W9, W11–12 and A27. |
| Published assignment | `211bc2943908f6b29f72c0b4f42a13b8797f1611b01764b527ddc53dc4bbd0b8` on `research/strong-converse` |

## Claims

The labels concern the verified mathematical scopes. The manuscript is awaiting independent review. Write $r$ for the frozen minimax error, $B_{\rm mix}$ for the full optimized mixture, $T$ for the order $M+2$ Fourier score of the supplied experiment under its mean law and $S=1-r$. Use [§§1–2](../manuscripts/execution.md#1-experiment-and-accuracy) for the definitions of the parameters, the radix positions and the precise reply condition.

For W14-A through W14-D, fix any experiment on any measurable space with $n\ge1,M\ge2$, any integer $b\ge0$ witnessed by one distinct pair with mean-law overlap at least $2^{-b}$, any integers $K\ge1,Q\ge440M^3$ and **any fixed** replies satisfying (4). This includes the endpoint and diagonal hypotheses of `Pilot.Replies`. Only off-diagonal replies must be dyadic. The program takes the integer numerators, fixed independently of the fair tape.

| Claim ID | Statement | Label | Proof scope |
| --- | --- | --- | --- |
| W14-A | At least a fraction $1-2/K$ of the $2^{HBR}$ tapes complete with $y$ approved and $0\le T-y\le\min(110M^2r/Q,220M^2T/Q,r/(4M))$. This counts every abort as failure. | proved | [Theorem 1](../manuscripts/execution.md#4-proof-of-theorem-1), [T27](T27_coord_17.md), [T33](T33_coord_20.md) and [T39](T39_coord_23.md) |
| W14-B | The ordered conditional letter search agrees with full prefix inversion. For $q=M(M-1),U=(d+1)^2,V=(nd+1)^2$, the shared forward schedule has $2qU$ calls, $q(3U+(n+1)V)$ writes and $qnVU$ summands. Terminal assembly adds $4nd+n+2+qV$ products and $qV+M^2$ additions. The program has the exact capped mean for every test of its accumulated gain extended by zero on abort. | proved | [§2](../manuscripts/execution.md#2-from-one-observation-to-a-sampled-word), [T28](T28_interval_01.md), [T29](T29_table_01.md), [T32](T32_table_02.md), [T33](T33_coord_20.md) |
| W14-C | For every tape short-row scans, interval probes and trials fit `draw` per visited draw. Each completed word fits `decode` and `gain`. At every completed prefix the `Safe` register invariant holds. The bounds on the eager arithmetic and all searched trials are in §6. | proved | [§5](../manuscripts/execution.md#5-charges-on-every-tape), [T34](T34_register_01.md), [T35](T35_radix_01.md) and [T37](T37_scans_01.md) |
| W14-D | Every tape preserves the prescribed payout option, makes at most $2qU+Nn(M-2)\ell(d+2)$ prefix calls, and has $\mathcal U\le2\,\mathrm{units}$ and $\mathcal U P^2\le2\,\mathrm{work}$. Each completed pair has both entries below $2^P$ and positive denominator. | proved | [Theorem 2](../manuscripts/execution.md#5-charges-on-every-tape), [T36](T36_coord_21.md) and [T39](T39_coord_23.md) |
| W14-P | One $k$ bounds `allBudgets` by $(n+M+b+K+Q+2)^k$ for all nonnegative integer inputs, including the two transformed schedules and pilot term. The same $k$ works after both growth substitutions for every $\gamma>0$. | proved | [Theorem 3](../manuscripts/execution.md#7-the-two-growth-laws), [T36](T36_coord_21.md) |

## Attempt history

| Date and revision | Step | Result and qualifications |
| --- | --- | --- |
| 2026-12-21, `211bc29` | Read the frozen problem, brief, board, verification index, earlier manuscripts and independent reviews. Compared local Lean sources with `c81c698`. | No source differences. The first replay covers the joint theorem. The previous tree law alone did not count a concrete execution. |
| 2026-12-21, same working base | Followed the prefix correction, table, actual word draws, gain search, payout, widths and charge through the joint source. Drafted the manuscript and checked local links. | Used the schedule including its final $+P$ in `units`. No runtime measurements, peak allocation claims or numerical examples. Independent manuscript review and clean repeat remain separate. |

## Tightness and cost

The [Fourier comparisons](../manuscripts/fourier.md), [mixture result](../manuscripts/mixture.md), [scalar gap](../manuscripts/mixture-gap.md) and [approved-score transfer](../manuscripts/tapes.md#6-consequences-for-the-four-tests) are earlier results. W14 gives a per-cell event. The rows concerning limits use eventual approval on the relevant path, or the joint hypotheses of the [screening work](W15_screenpaper_01.md). Fix one experiment per cell before varying the growth law or rate.

| Test | Full mixture | Accurate fraction |
| --- | --- | --- |
| Finite | $1-\sqrt S\le B_{\rm mix}\le r$ | Equation (3) gives the same bracket for $y$ and $1-\sqrt{1-B_{\rm mix}}\le y\le1-(1-B_{\rm mix})^2$. |
| Error exponent | Both extended liminf and limsup match $r$ on exponential and linear paths. | Both match $r$ on each path under eventual approval, including zero terms. |
| Success exponent | On the exponential grid the scalar complement can have exponent $\gamma/2$ when $S$ has exponent $\gamma$. On the linear grid both lower and upper exponents vanish. | $S\le1-y\le9S/4$ gives equality of lower and upper exponents with $S$ on each grid, hence zero on the linear grid. |
| Rates | On each grid both endpoint sets agree with the risk sets including boundary membership. | On each grid eventual approval preserves both endpoint sets and all real limits. Simultaneous assertions for all rates require the joint event or an appropriate uniform tail. |

The analytical formula has one parameterized single-observation integral, two $M$-dimensional Euclidean integrals, sums over $M$ coordinates, $M$ simplex weights with $M$ signs and one normalization, and two extra scalars. It is distinct from the numerical schedule. For $m=E=\lceil\exp(n\gamma)\rceil$ or $m=F=\lceil n\gamma\rceil\ge2$, use these same dimensions with $M=m$. At an active cell the requested probabilities of the joint density codes need precision $2^{-s_m}$, with the exact $s_m,N_m$, call bound, tape length, operand width $P_m$, charge and storage substitutions in [§7](../manuscripts/execution.md#7-the-two-growth-laws). For the original inputs the polynomial bounds are $(n+E+b+K+Q+2)^k$ and $(n+F+b+K+Q+2)^k$. The scale exponent $b$ need not be bounded in terms of $n,M$. Increasing $Q$ shrinks the relative error in (2). Polynomial dependence uses numerical $Q,K$.

The [model in §6](../manuscripts/execution.md#indexed-arithmetic-model) uses shared indexed arrays with arithmetic addressing, a padded tape and reused scratch. The proof bounds the specified counters and polynomial storage schedule. Add the costs of obtaining the scale and preparing and evaluating the external one-observation integrals, including their own memory and communication. No simulation of a compiled machine is asserted.

## Impossibility and recovery

This is a constructive result. No computational lower bound follows from the large reserves. A fixed finite additive tolerance for all experiments is outside W14-A. The [precision obstruction](../manuscripts/precision.md) has separate reply quantifiers. The pilot and its quiet-cell qualification are treated by [W15](W15_screenpaper_01.md).

## Independent audit

* [A18](A18_order_01.md) checked approval versus direct error, and [A19](A19_runtime_01.md) reconstructed the conditional search, integer pool and actual program law.
* [A20](A20_runtime_02.md) checked unreduced registers and eager arithmetic. [A21](A21_costview_01.md) checked the digit positions, short-row traces and precision parameters.
* [A24](A24_chargeaudit_01.md) challenged repeated preparation, scale formation and abort costs. The audited schedule shares one pool and charges the scale. [A27](A27_coverage_01.md) identified the omitted reserve in informal growth estimates and checked fixed replies and memory assumptions. Only the exact schedule and its verified polynomial bound are used here.
* The reviews contain independent exact diagnostics. No numerical evidence enters the manuscript. For context I checked [Saad et al., §4, Algorithm 3](https://arxiv.org/pdf/2003.03830#page=5), [Cesa-Bianchi et al., §3, Lemma 2 and (6)–(7)](https://arxiv.org/pdf/math/0602629#page=8), [Nipkow, §4, pp. 3–5](https://www.proof.cit.tum.de/~nipkow/pubs/aplas17.pdf#page=3) and [Cook and Reckhow, §4, Theorem 2(a)](https://www.cs.utoronto.ca/~sacook/homepage/rams.pdf#page=8). These concern rejection, multiplicative updates, shared counters and cost conventions respectively. The proof of the combined estimator is in the linked declarations.

## Formal verification

The [source map](../manuscripts/execution.md#formal-record) gives the exact component declarations. Names below have prefix `MinimaxTesting`. The joint export at `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127` includes [Components, PathClaims and resolution](../../Statement/Resolution.lean) via [execution](../../Statement/Execution.lean). For every row the linked log records the transitive axiom list `propext`, `Classical.choice`, `Quot.sound`, acceptance by Lean and Lean4Lean and exit 0. Use the [pinned toolchain](../ENVIRONMENT.md), Lean 4.37.0-rc1 at `0b77e12952ad39077d80d8bd6b66d601f225c321`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and the bundled Lean4Lean. Prepend `bash scripts/verify.sh` to the command arguments below.

| Claims | Exact type and declaration | Arguments | Revision, log and reviewer |
| --- | --- | --- | --- |
| W14-A through W14-P | [classification](../../Statement/Classification.lean#L28-L32), including [Delivered](../../Statement/PathDelivery.lean#L50), [Billed](../../Statement/PathCharge.lean#L61), [Measured](../../Statement/ResourceBounds.lean#L95) and [Payment](../../Statement/ResourcePay.lean#L53) | `theorem Statement.Classification MinimaxTesting.classification` | [c81c698](../logs/classification-c81c698.log), 55,477 declarations. A18–21, A24 and A27 as scoped above. |
| Comparison | [mixtureProof](../../Statement/Formal.lean) | `f1 Statement.Formal MinimaxTesting.mixtureProof` | [a0bfb55](../logs/f1-a0bfb55.log), [V1](V1_referee_01.md) |
| Comparison | [FourierTests.synthesis](../../Statement/Synthesis.lean) | `theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis` | [01d1a31](../logs/synthesis-01d1a31.log), [V4](V4_referee_04.md) |
| Scalar gap in this record | [Gap.recovery](../../Statement/GapRecovery.lean) | `theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [722fa9d](../logs/gap-722fa9d.log), [V3](V3_referee_03.md) |
| Precision scope in this record | [Precision.results](../../Statement/Precision.lean) | `theorem Statement.Precision MinimaxTesting.Precision.results` | [2c59026](../logs/precision-2c59026.log), [V5](V5_referee_05.md) |
| W14-A | [streaming](../../Statement/Streaming.lean) | `theorem Statement.Streaming MinimaxTesting.streaming` | [e6d5475](../logs/streaming-e6d5475.log), [V9](V9_referee_09.md) |
| W14-A and W14-B | [computation](../../Statement/Computation.lean) | `theorem Statement.Computation MinimaxTesting.computation` | [4639118](../logs/computation-4639118.log), [V11](V11_samplecheck_01.md), [V12](V12_tapecheck_01.md) |

## Outcome

[W14](../manuscripts/execution.md) is drafted from the verified active-cell results. Remaining checks are fresh manuscript review and the coordinator's independent clean repeat at `c81c698`. See the [verification index](../VERIFICATION.md), [board](../BOARD.md#manuscripts-and-final-review) and [W15](W15_screenpaper_01.md) for subsequent status and extent of the joint conclusions.

## Final validation

**Validated 2026-12-21.** The [independent referee](V14_execverify_01.md) accepted the manuscript at `607bd36`. The coordinator reran `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` at detached clean revision `c81c698` in the [pinned environment](../ENVIRONMENT.md). Both frozen checks passed. The transitive audit reported `[propext, Classical.choice, Quot.sound]`. Lean accepted and Lean4Lean replayed 55,477 declarations with exit 0. See the [clean log](../logs/clean-classification-c81c698.log). The [verification index](../VERIFICATION.md) records the repeats for the other cited targets. No open referee objections remain in the stated scope.
