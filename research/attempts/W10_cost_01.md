# W10 · Deterministic query cost for fine accuracy

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W10_cost_01 / [W10](../BOARD.md#work-available) |
| Agent and date claimed | cost, 2026-12-21 |
| Starting revision | `ebb162eb195eaa42bba14e3c0fc522753b54ded89e6c5b1785443abc8d406186` |
| Published claim | `9dae4ff` on `research/strong-converse` |
| Exact question and method | Present the verified deterministic query lower bounds in [query-cost.md](../manuscripts/query-cost.md), including absolute and relative errors on both paths and the surviving coarse estimate. |
| Dependencies and verification | [CostObstruction](../../Statement/CostObstruction.lean#L258-L270) at `e6d5475` passed [both kernels](../logs/cost-obstruction-e6d5475.log). [A11](A11_cost_02.md) reviews the scope and links the earlier independent reviews. |

## Claims

Write $R$ for the unrestricted minimax risk and $T$ for the power converse of order $M+2$ under the mean law. The [manuscript](../manuscripts/query-cost.md#8-formal-correspondence) maps each proof step to the source. The links in this table give the exact types within the joint declaration. The tree receives [exact scalar integrals](../../Statement/AgreementMask.lean#L24-L30) and has [arbitrary deterministic continuation](../../Statement/AgreementTrace.lean#L17-L31). Matching refers to the joint word marginals at any two positions, including repeats.

| ID | Scope | Label | Sources |
| --- | --- | --- | --- |
| W10-W | [WordResults](../../Statement/CostObstruction.lean#L21-L78). Under (6), every affine depth-$k$ tree has identical output on uniform words and some matched law whose probability of zero agreements differs by at least $1/(8t!)$. | proved | [I8](I8_correct_01.md), [I9](I9_agree_01.md), [I10](I10_agree_02.md), [I13](I13_agree_03.md) |
| W10-M | [MaskResults](../../Statement/CostObstruction.lean#L86-L113). Every translated design gives affine replies, uniform optimality, a blank-event lower bound and the series under separation. The word masks work at $M\ge4q^6$ for every finite nonempty alphabet of size $q$. | proved | [I11](I11_mask_01.md) |
| W10-B | [BinarySampleResults](../../Statement/CostObstruction.lean#L121-L159). For $n=2$, $\rho=1/2$ and (6) on these masks, the risk gap is at least $1/(32q^2t!)$. With $M>80q^2t!$ one real output fails for both targets at $1/(4M)$ on a single input. Includes arbitrarily large $M=q^8$ at each depth $M^a$, $a\ge1$. | proved | [I14](I14_agree_04.md) |
| W10-H | [TailResults](../../Statement/CostObstruction.lean#L167-L187). Under matching, (9) holds at all indicated orders. For $n\ge2$, $m\ge2$, $m^2\le q$ and $\rho=mq^2/(n+mq^2)$ the normalized remainder in (12) lies in $[0,9/m]$. | proved | [I15](I15_mask_02.md) |
| W10-A | [AbsoluteResults](../../Statement/CostObstruction.lean#L232-L254), [Difficult](../../Statement/AgreementPaths.lean#L20-L32). Theorem 1 absolute row and both path budgets. Proposition 4 gives the common public estimate and the gap simultaneously under the displayed field and budget conditions. | proved | [I16](I16_agree_05.md) |
| W10-R | [RelativeResults](../../Statement/CostObstruction.lean#L195-L224), [RelativeHard](../../Statement/MaskRelativePaths.lean#L21-L38). Equation (1) for arbitrary experiments, Proposition 5 separation and Theorem 1 relative row with the two floors and both path budgets. | proved | [I17](I17_mask_03.md) |

## Attempt history

On 2026-12-21 after publication at `9dae4ff`, I compared the six propositions and their proofs with the manuscript, checked the threshold arithmetic and followed the two nested existence statements down to the oracle. The public design is fixed before a procedure is chosen. For each procedure a failing matched input may depend on its path under the uniform law. Both errors refer to one scalar on the same input. Each path conclusion is eventual at a fixed positive rate. The absolute and relative constructions use different informative probabilities. The relative example's limiting exponents in I17-X and the additional coarse estimate A11-C are outside the joint conclusions and omitted.

## Tightness and cost

For comparison the verified [mixture](../manuscripts/mixture.md), [Fourier](../manuscripts/fourier.md) and [equal-table](../manuscripts/mixture-gap.md) results use a fixed array indexed by $(n,M)$ before varying the positive rate. Write $B$ for the full mixture converse. Both exponent limits below mean liminf and limsup separately with $-\log 0=+\infty$.

| Test | $B$ compared with $R$ | $T$ compared with $R$ and $B$ | Consequence of W10 |
| --- | --- | --- | --- |
| Finite | $1-\sqrt{1-R}\le B\le R$ | Same comparison for $T$, hence $1-\sqrt{1-B}\le T\le1-(1-B)^2$ | Fine precision fails at the stated budgets. W10-A still gives (11) for every matched law on its specified design. |
| Error exponent | Both limits agree on the exponential path and on the linear path. | Both agree with $R$ and $B$ in each regime. | No exponent obstruction. |
| Success exponent | Both can lose half on the exponential path. Both vanish on the linear path. | Both agree with $R$ on the exponential path and vanish on the linear path. | No exponent obstruction. |
| Rates of convergence to zero and one | Each set and each boundary membership transfers on both paths. | Same for $T$ on each path. | No incompatibility of rate sets or their boundaries. |

For $n\ge2$, $a\ge1$, the finite budget uses the respective size thresholds in Theorem 1. On the two paths below use natural $a\ge0$ and $t=32(3a+1)+1$ for relative precision. The linear path includes only valid label counts.

| Quantity | General $n,M$ | Exponential $M=\lceil e^{n\gamma}\rceil$ | Linear $M=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| Excluded scalar calls | $k\le M^a$, $t=32a+1$ | $(n+\lceil e^{n\gamma}\rceil)^a$ eventually | $(n+\lceil n\gamma\rceil)^a$ eventually |
| Absolute and relative tolerances on separate designs | $1/(4M)$ and $1/(128t!)$ | $1/(4\lceil e^{n\gamma}\rceil)$ and $1/(128t!)$ | $1/(4\lceil n\gamma\rceil)$ and $1/(128t!)$ |
| Matching and optimization | $q^q$ word masses, at most $k+q^4+1$ linear conditions including normalization, uniform optimum over the $M$ weights | $q^8\le\lceil e^{n\gamma}\rceil\le q^{16}$ | $q^8\le\lceil n\gamma\rceil\le q^{16}$ |
| Preparation, arithmetic, memory | Free in the model. Each reply is an exact real. | Same | Same |

## Impossibility and recovery

These bounds exclude deterministic estimation of either target within the specified budgets and tolerances. The degree is fixed before selecting the relative tolerance. The proof leaves open a polynomial degree depending on a prescribed accuracy, richer inputs, randomized guarantees and methods aimed only at the four comparisons. It gives no complexity lower bound for computing $B$. Distinguishing the two matched inputs is necessary for the accuracy demanded in the corresponding separation. Their probabilities of zero agreements differ, and all masses together suffice through (4). No minimality is claimed. See [I12](I12_coord_08.md) and the [research avenues](../BOARD.md#research-avenues) for other objectives.

## Independent review and verification

[A7](A7_scope_01.md) and [A8](A8_methods_01.md) checked the correction and agreement steps. [A9](A9_discrepancy_01.md) reviewed projection, permutation, masks and transcripts. [A11](A11_cost_02.md) checked both precision transfers, the thresholds, path quantifiers and exact diagnostics. The [primary literature comparison](../manuscripts/query-cost.md#7-relation-to-previous-work) identifies the reference transcript, exact adaptive model, weight enumerator, projection bound, fixed-prior entropy identities and explicit binary approximation scheme by equation or theorem number. No numerical observations enter the claims.

| Claims | Exact type | Revision, module and declaration | Reproduction | Audit, kernels and status |
| --- | --- | --- | --- | --- |
| W10-W/M/B/H/R/A | [Six conjuncts](../../Statement/CostObstruction.lean#L21-L270) | `e6d54751e28e28951636cb60de9268a63b46d5d1851686dbfeaf93e30be90d79`, `Statement.CostObstruction`, `MinimaxTesting.costObstruction` | `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` with [Lean 4.37.0-rc1, pinned Mathlib and bundled Lean4Lean](../ENVIRONMENT.md) | [Log](../logs/cost-obstruction-e6d5475.log). Frozen files passed. Only `propext`, `Classical.choice` and `Quot.sound`. Lean accepted, Lean4Lean checked 45,393 declarations, exit 0. Scope review A11. |

## Outcome

The manuscript awaits a fresh referee and the coordinator's independent clean repeat at `e6d5475`. This attempt records the existing replay and adds no Lean jobs or separate verification claims. The general research question remains open.

## Final validation

**Validated 2026-12-21.** The [fresh referee](V10_referee_10.md) accepted the manuscript at `5c9de2f`. The coordinator independently ran `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md) at detached revision `e6d5475`. All frozen checks passed. The transitive axiom list was `[propext, Classical.choice, Quot.sound]`. Lean accepted and Lean4Lean replayed 45,393 declarations with exit 0. See the [log](../logs/clean-cost-obstruction-e6d5475.log). No open referee objection remains in this scope.
