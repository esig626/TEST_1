# W9 · Pairwise overlap and finite optimization

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W9_optimizer_01 / W9 |
| Agent and date claimed | optimizer, 2026-12-21 |
| Starting revision | `790d11297a2c0b9e5a35e9ca890628d82a1955e90a3d77ec25198cf2dcca3e5d` |
| Published claim | `fc66bec` on `research/strong-converse` |
| Exact question and method | Present the verified Streaming theorem with the full hypotheses, proof maps and scope of the finite concentration bound. |
| Dependencies and verification | The [joint type](../../Statement/Streaming.lean#L15-L79) at `e6d5475` includes the parts of T9–12 used in [optimizer.md](../manuscripts/optimizer.md). The proof uses earlier Fourier, overlap and mixture comparisons. The [log](../logs/streaming-e6d5475.log) reports both kernels accepted. |

## Claims and history

Each row concerns only the indicated conjunct at `e6d5475`. The [formal record](../manuscripts/optimizer.md#formal-record) maps each result and its proof to the corresponding declarations. The attempt records also discuss approaches beyond those conjuncts.

| Claim | Exact scope | Label | Source |
| --- | --- | --- | --- |
| W9-A, Theorem 1 | [Lines 16–35](../../Statement/Streaming.lean#L16-L35). Every frozen experiment. The normalized deficit identity holds for every nonnegative vector and simplex weight. The mass identity allows any reference probability. Under domination, $r\le A\le M(M-1)r$ and the weighted score identity holds. For $0\le20M^3\epsilon\le1$, $A/2\le\widehat A\le2A$ and $\lvert s-T\rvert\le\epsilon A$, the clipped lower endpoint is approved, accurate and satisfies $1-y\le3(1-r)$. | proved | [T9](T9_coord_05.md) |
| W9-D, Theorem 2 | [Lines 36–53](../../Statement/Streaming.lean#L36-L53). For $M\ge1$, any finite probability vector and nonnegative data, $0<\eta\le1$, the smoothed mean gain supports the smoothed objective. A fixed gain map in $[0,M/\eta]^M$ within $\eta$ in every coordinate for every weight gives the interval $[P-4\eta,P+\eta]$ at every positive horizon $N$ with $N\eta^3/M\ge\log M$. | proved | [T10](T10_coord_06.md) |
| W9-F, Theorem 3 | [Lines 54–64](../../Statement/Streaming.lean#L54-L64). Same data and horizon. A fixed map satisfying the cap and coordinate tolerance for every weight and each individual vector, under fresh draws from that law, gives probability at most $2/(N\eta^2)$ of leaving $[P-6\eta,P+2\eta]$. | proved | [T11](T11_coord_07.md) |
| W9-G, Theorem 4 | [Lines 65–78](../../Statement/Streaming.lean#L65-L78). All positive integer $J$ and nonnegative integer powers for the ratio bounds. For $0\le\beta\le1$, every natural depth and real threshold and input, the grid returns zero or a listed value. Under the mean law of every frozen experiment and for every simplex weight, the rounded mass and deficit satisfy the four displayed inequalities of Theorem 4. | proved | [T12](T12_coord_09.md) |

On 2026-12-21 after publication of the claim, I checked the source and replay, reconstructed the constants and drafted the manuscript. Applying the optimizer to a risk estimate still requires control of $\widehat A P-T$ for the supplied finite objective. The grid bounds compare integrals and leave the sampling procedure unspecified. The zero mass case requires no division in W9-A. A single estimate cannot be certified by the tail probability alone. No numerical evidence enters the manuscript.

## Tightness and cost

The following is context from [F1](F1_formal_01.md), [I3](I3_formal_02.md) and the separate [Fourier transfer](P1_coord_01.md). W9-A assumes the stated accuracy of the inputs. For limits assume eventual approval on the path under consideration. Fix one array before varying the positive rate $\gamma$. The exponential path uses $\lceil e^{n\gamma}\rceil$ and the linear path $\lceil n\gamma\rceil$ on admissible rows.

| Test | Full mixture $B$ | W9-A under its hypotheses |
| --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B\le r$ | Same comparison for $y$. In particular $1-\sqrt{1-B}\le y\le 1-(1-B)^2$. |
| Error exponents | Lower and upper limits match $r$ on both paths. | Both match on the exponential path and both match on the linear path. The factor two includes common zeros with $-\log0=+\infty$. |
| Success exponents | Exponential paths can lose a factor of two. Both linear limits are zero. | Both limits match the true success exponents on exponential paths by the factor three. Both are zero on linear paths by uniform guessing. |
| Limits zero and one | Each rate set is preserved on each path, including its boundary membership. | Same for exponential and for linear growth wherever eventual approval holds. W9-F alone gives no simultaneous event or eventual approval. |

For cost, W9-D assumes an oracle for an $M$-coordinate mean direction and W9-F assumes fresh finite samples and an individual gain oracle. Both work on the simplex with $M$ sign constraints and one normalization. The stated horizon and failure bound give the following input counts. Write $m$ for the actual ceiling on each path. The displayed substitutions describe the mathematical recursions. No bit complexity is asserted.

| Quantity | Fixed $n,M$ | Exponential | Linear |
| --- | --- | --- | --- |
| Finite input and grid | $D$ vectors of length $M$, $D$ masses. Up to $(d+2)^M$ joint one-observation grid slots. | $Dm$ coordinates, up to $(d+2)^m$ slots | $Dm$ coordinates, up to $(d+2)^m$ slots |
| W9-D smallest admissible integer horizon | $\max(1,\lceil M\log M/\eta^3\rceil)$ mean gain calls | Replace $M$ by $\lceil e^{n\gamma}\rceil$ | Replace $M$ by $\lceil n\gamma\rceil$ |
| W9-F sufficient horizon for failure $\le\xi$, $0<\xi<1$ | Also take the maximum with $\lceil2/(\xi\eta^2)\rceil$. One fresh draw and one gain per step. | Same maximum with exponential $m$ | Same maximum with linear $m$ |

The conjunction leaves $D$, the cost of access to the laws, scale precision, preparation work, arithmetic cost and memory unbounded. Integral identities over the product space serve the proof. W9 gives no computational lower bound. The [A10 cost discussion](A10_online_01.md#tightness-and-cost) describes separate conditional estimates.

## Review and primary sources

[A7-P](A7_scope_01.md#independent-audit-of-t9) checked the mass, domination and tolerance. [A8-M/G/F](A8_methods_01.md) checked regret, supporting coefficients and mean optimization. [A10-O/G](A10_online_01.md) checked the individual gain assumptions, boundary cases, common grid and combined declaration. Their diagnostics are distinct from the proof. The manuscript uses the following primary references for context, with no priority claim.

- [Muga and van der Zee, equation (2.4), p. 13](https://arxiv.org/pdf/1511.04400#page=13) gives the duality map before division by the norm.
- [Cesa-Bianchi, Mansour and Stoltz, §3, Lemma 2 and (6)–(7), pp. 8–9](https://arxiv.org/pdf/math/0602629#page=8) gives the Prod update and quadratic regret correction.
- [Cesa-Bianchi, Conconi and Gentile, §2, Lemma 1, PDF p. 3](https://papers.nips.cc/paper_files/paper/2001/file/01931a6925d3de09e5f87419d9d55055-Paper.pdf#page=3) centers bounded losses at their conditional means.
- [Bhattacharyya et al., §5, Definition 7 and Algorithm 1, pp. 5–6](https://arxiv.org/pdf/2502.10527#page=5) use geometric bins and conditional means for a binary product likelihood ratio.

## Verification and outcome

| Claims | Exact Lean type | Source, module and declaration | Command and tool versions | Log and status |
| --- | --- | --- | --- | --- |
| W9-A/D/F/G | [Streaming.lean, lines 15–78](../../Statement/Streaming.lean#L15-L78) | `e6d54751e28e28951636cb60de9268a63b46d5d1851686dbfeaf93e30be90d79`, `Statement.Streaming`, `MinimaxTesting.streaming` | `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` with [pinned Lean 4.37.0-rc1 and Lean4Lean](../ENVIRONMENT.md) | [Frozen checks passed, only propext, Classical.choice and Quot.sound, both kernels accepted 53,559 declarations, exit 0](../logs/streaming-e6d5475.log) |

The draft awaits a fresh referee and the coordinator's independent clean repeat at the recorded source. Continue the [sampling work](../BOARD.md#research-avenues) separately. No guarantee for an implementation or for unconditional estimation of the original score is claimed here.

## Final validation

**Validated 2026-12-21.** The [fresh referee](V9_referee_09.md) accepted the manuscript at `07789c2`. The coordinator independently ran `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` in the [pinned environment](../ENVIRONMENT.md) at detached revision `e6d5475`. All frozen checks passed. The transitive axiom list was `[propext, Classical.choice, Quot.sound]`. Lean accepted and Lean4Lean replayed 53,559 declarations with exit 0. See the [log](../logs/clean-streaming-e6d5475.log). No open referee objection remains in this scope.
