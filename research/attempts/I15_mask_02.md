# I15. Contributions outside two informative observations

[Board](../BOARD.md) · [I11](I11_mask_01.md) · [I13](I13_agree_03.md) · [L2-R](L2_lit_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I15_mask_02 / I15 |
| Agent and date claimed | mask, 2026-12-21 |
| Claim published | f825241 |
| Starting revision | b88b12a54e442fef93b044560cabbd9687d26b260d0b95c7c80fd239ffaaa216 |
| Exact question and method | Prove the high-order gap bound under uniform two-coordinate marginals and derive a finite tail bound for the L2-R regime. |
| Dependencies and their verification status | I11 realization at b88b12a and I13 SamePairs, compiled. L2-R sketch. |

## Claims

Use the I11 word masks on a nonempty finite alphabet F of size q, with $M≥4q^6$. The hidden word law P has the two-coordinate marginals of the uniform law, including repeated positions, as in I13. For the unrestricted minimax risk write $p=0$. For the optimized power score at the mean law take any real $p≥1$. Let $g_p$ and $m_l$ be the deficit on surviving labels and the expected unshifted word deficit from [I11](I11_mask_01.md). These statements remain sketches until independent review, axiom audit and both kernel checks.

| Claim | Exact quantifiers and statement | Label | Evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I15-P | For any fixed first word and l ≥ 0 further iid words from P, the expected number of unordered pairs of surviving labels equals $\binom q2 q^{-2l}$. Hence $0≤m_{l+1}≤\binom q2 q^{-2l}$ and $m_{l+2}≤q^{-2l}/2≤1/2$. | sketch | [MaskPairs](../../Statement/MaskPairs.lean) | I11 encoding, I13 marginals |
| I15-B | For every n ≥ 2, b,a,q positive, $r=na/b$, $d=r/q^2≤1/2$ and the coefficient hypotheses below, the normalized sum of terms outside l = 2 is in $[0,4/r^2+4q/r+d/3]$. | sketch | [MaskTail](../../Statement/MaskTail.lean) | Binomial coefficients |
| I15-R | For any n ≥ 2 and real $m≥2$ with $m^2≤q$, take $ρ=mq^2/(n+mq^2)$, $w=\binom n2(1-ρ)^{n-2}(ρ/q)^2$. Then $1-ρ≥1/(1+mq^2)$, $w>0$, and the actual optimized target divided by w minus $m_2$ is in $[0,9/m]$. | sketch | [MaskNormalized](../../Statement/MaskNormalized.lean) | I11, I15-P and I15-B |

Fixing the first word restricts the common labels to its q-element mask. Any pair in that mask fixes two different positions and their symbols by injectivity. I13 makes the probability of retaining the pair in one further word exactly $q^{-2}$. Summing the l-fold product over pairs gives I15-P. For k survivors the deficit is bounded above by $k-1_{k>0}≤\binom k2$. No conditional independence within a word beyond the two-position marginals is needed.

For I15-B put $b_l=\binom nl b^{n-l}a^l$. Let $0≤z≤1$, $m_l≥0$ for all $l≥1$, $m_1≤q$ and $m_{k+2}≤q^{-2k}/2$ for all $k≥0$. Remove $b_2 m_2$ from $b^n z+\sum_{l=1}^n b_l m_l$. The first two terms are at most $b_2(4/r^2+4q/r)$ by $n^2≤4\binom n2$. For $k≥1$, $k+2≤n$, multiplying by $(k+2)!$ and factoring off two choices yields

$$
b_{k+2}≤ b_2\frac{2 r^k}{(k+2)!},
\qquad b_{k+2}m_{k+2}≤ b_2\frac{d^k}{(k+2)!}.
$$

Since $d≤1/2$, the finite sum of these latter factors is at most $2d/6$. This includes the empty sum at n = 2. Substituting $b=1-ρ$, $a=ρ/q$, $z=g_p(M)/M$ gives $r=mq$, $d=m/q≤1/m$ and I15-R. Taking $m=\lfloor\sqrt q\rfloor$ recovers L2-R for q ≥ 4. A large fixed m also gives a uniform tolerance on every alphabet satisfying the displayed condition.

## Attempt history

| Date and revision | Work | Outcome | Gap | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21 after f825241 | Count surviving pairs conditional on the first word | Development compile passed | Requires two-position marginals | All l and all rates |
| Same | Divide the binomial sum by a positive two-word coefficient | Finite factorial and geometric bounds compile | Small ratio hypothesis d ≤ 1/2 | No asymptotic estimates in n |
| Same | Substitute the L2-R rate and bundle the result | Joint development compile passed | Audit and replay pending | Explicit dependence on n, q, m and M |

## Tightness and cost

The comparison with the original mixture and all four tests are unchanged from [I11](I11_mask_01.md). The result estimates one contribution to a candidate lower-bound witness. It does not itself generate an estimator.

| Test | Full mixture compared with risk | Optimized score compared with risk | Effect of I15 |
| --- | --- | --- | --- |
| Finite guarantee | F1 | X1 at p = M + 2 | No disjoint finite comparison intervals |
| Error exponent | Both limits agree on exponential and linear grids | Same by X1 | No discrepancy |
| Success exponent | I3 permits exponential loss, linear limits vanish | Both limits agree on both grids | No discrepancy |
| Endpoint sets | F1 preserves both sets and boundaries on both grids | Same by X1 | No discrepancy |

The analytical estimate $9/m$ and the overlap floor use constant formulas and no law calls under the stated promise, in both grids. Computing w by repeated squaring needs $O(\log n)$ exact operations and constant scalar memory. At the original $q\asymp M^{1/8}$ and $m=\lfloor\sqrt q\rfloor$, specifying a dyadic floor from the blank probability uses $O(\log M)$ bits for one observation or $O(n\log M)$ for all blanks. These are respectively $O_γ(n)$ and $O_γ(n^2)$ in exponential growth, or $O_γ(\log n)$ and $O_γ(n\log n)$ in linear growth. No numerical guarantee for an unknown $m_2$ follows from these costs. See I11 for the cost of direct enumeration.

## Impossibility and recovery

The gap witness still needs an adaptive transcript and different values of $m_2$. I13 supplies a common transcript and a difference in no-agreement probability. I14 identifies the latter with $m_2$ for the maximum. [I17](I17_mask_03.md) will use these facts and the finite tail bound. The input class and excluded guarantees are separate from the finite comparison and exponent questions.

## Independent audit

Pending independent review, including the coefficient normalization and matching against I13.

## Formal verification

Lean 4.37.0-rc1 with the [recorded toolchain](../ENVIRONMENT.md). Full checks use `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.Mask.<declaration>`. The joint target is `bash scripts/verify.sh theorem Statement.MaskTailResult MinimaxTesting.Mask.tail_estimates`.

| Claim | Exact type in source, namespace MinimaxTesting.Mask | Revision | Development command | Axiom audit and both replays | Reviewer |
| --- | --- | --- | --- | --- | --- |
| I15-P | [MaskPairs.surviving_pairs](../../Statement/MaskPairs.lean) | 198ca2a | `bash .lake/obj MaskPairs`, exit 0 | pending | pending |
| I15-P | [MaskPairs.moment_bounds](../../Statement/MaskPairs.lean) | 198ca2a | `bash .lake/obj MaskPairs`, exit 0 | pending | pending |
| I15-P | [MaskPairs.moment_geometric](../../Statement/MaskPairs.lean) | 198ca2a | `bash .lake/obj MaskPairs`, exit 0 | pending | pending |
| I15-P | [MaskPairs.moment_half](../../Statement/MaskPairs.lean) | 198ca2a | `bash .lake/obj MaskPairs`, exit 0 | pending | pending |
| I15-B | [MaskTail.bin_ratio](../../Statement/MaskTail.lean) | e18a329 | `bash .lake/obj MaskTail`, exit 0 | pending | pending |
| I15-B | [MaskTail.off_pair_bounds](../../Statement/MaskTail.lean) | e18a329 | `bash .lake/obj MaskTail`, exit 0 | pending | pending |
| I15-R | [MaskNormalized.wordRate_blank](../../Statement/MaskNormalized.lean) | e18a329 | `bash .lake/obj MaskNormalized`, exit 0 | pending | pending |
| I15-R | [MaskNormalized.normalized_remainder](../../Statement/MaskNormalized.lean) | e18a329 | `bash .lake/obj MaskNormalized`, exit 0 | pending | pending |
| I15-joint | [MaskTailResult.tail_estimates](../../Statement/MaskTailResult.lean) | e18a329 | `bash .lake/obj MaskTailResult`, exit 0 | pending | pending |

## Outcome

All four modules compiled without warnings in development. The I15 claims remain sketches. The next mathematical step is the [I17](I17_mask_03.md) assembly for deterministic relative error.

## Joint replay update

On 2026-12-21 the [exact conjunct `TailResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
