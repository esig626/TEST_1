# W13. Joint limit sets and exact sample size tests

[Manuscript](../manuscripts/rate-sets.md) · [Shared board](../BOARD.md#research-avenues) · [Verification index](../VERIFICATION.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W13_ratepaper_01 / W13 |
| Agent and date claimed | ratepaper, 2026-12-21 |
| Starting revision | 23b7b7de1d289115d8c978726ac6ce5172195008d21f93a0763ecea8ada7cdb7 |
| Exact question and method | Write the interval classification for every limit on both grids and the all-orders equality tests, including the proof and effective scope. |
| Dependencies and their verification status | Classification, R3–4 and T30 at c81c698. W4 and W7. |

## Claims

The [manuscript](../manuscripts/rate-sets.md) uses one array indexed by $n\ge1,M\ge2$ fixed before either growth law or any $\gamma>0$ is chosen. Its $r$ is `Experiment.minimaxRisk`, $B$ is the unrestricted `Experiment.mixtureConverse` and $T_k$ is `Experiment.orderConverse` with $p=k+2$. The same dominating probability and experiment are used for all orders in a cell. Put $a_k=1-1/(k+2)$ and $T=T_M$.

| Claim | Statement and proof | Label | Evidence |
| --- | --- | --- | --- |
| W13-O | For any cell and dominating probability, $a_k r\le T_k\le r$ and $1-T_k\le\min\{(1-r)^{a_k},M^{1/(k+2)}(1-r)\}$ for every natural $k$. The limit and supremum equal $r$. For every real $\varepsilon$, $r\le\varepsilon$ iff every $T_k\le\varepsilon$, and $r\ge1-\varepsilon$ iff every $T_k\ge a_k(1-\varepsilon)$. Theorem 1 uses the integrated power norm, attained dual and squeeze. | proved | [T30](T30_coord_18.md), `Experiment.OrderClaims` |
| W13-S | At $0<\varepsilon<1$, substitute fixed $M$ or either specified ceiling in W13-O. The sufficient, exact and necessary sets in the manuscript are nested for each target, as are their permanent sets. The one-order score gaps are $\varepsilon/(M+2)$ and $\min\{(1-\varepsilon)/(M+2),\varepsilon\}$. | proved | W13-O and [W4](W4_coord_04.md), `FourierTests.sample_sets` |
| W13-F | For both grids, every real $x$ and any real table $q$, `region` is the set of positive rates giving path limit $x$. With $q=T$ it gives all limits of the fixed risk array, even with unrelated spaces and laws across cells. Theorem 2 uses exact half-open ceiling intervals, the countable tolerance test and $0\le r-T\le1/(M+2)$. | proved | [R4](R4_coord_26.md), `Regions` |
| W13-I | All jointly attainable sets over the two grids and all real targets are precisely the families represented by two cell tables in $[0,1]$, each shared by all targets on its grid. One family on the naturals has risk $q_g(n,m(n))(1-1/m(n))$ eventually along every fixed positive-rate path. Theorem 3 selects the table by $M>n^2$ and uses the common blank construction. | proved | [R3](R3_inverse_01.md), [R4](R4_coord_26.md), `Regions` |
| W13-B | Any finite system of positive cuts on each grid admits prescribed sequences for the comparison regions, including individual cuts. Coincident cuts have one prescription. Isolated points, distinct or coincident transitions and oscillation are specializations. | proved | [W7](W7_coord_07.md), first conjunct of `rateAndOracle` |

## Attempt history

On 2026-12-21 the coordinator published the assignment at `47604c5`. I checked the frozen formulation, [brief](../BRIEF.md), board, the source of the exported propositions and the recorded successful logs. I then wrote the manuscript and proof map. No new theorem, numerical evidence or Lean job was needed. The main distinctions are that exact tests use every order, a legitimate starting index can depend on the path, and different targets on a grid must share a table. All mathematical labels above are limited to the proved scopes, independently of the pending review of this text.

## Tightness and cost

The comparisons below use [W1](../manuscripts/mixture.md), [W3](../manuscripts/mixture-gap.md) and [W4](../manuscripts/fourier.md). Exponents mean both the extended lower and upper limits of $-n^{-1}\log$ with value $+\infty$ at zero. The inverse W13-I is a realization of limit sets. It gives no requirement to reproduce a given array's finite risks or exponents.

| Test | Full mixture | Single order $T$ and W13 |
| --- | --- | --- |
| Finite, all valid cells | $1-\sqrt{1-r}\le B\le r$ | $1-\sqrt{1-r}\le T\le r$, $1-\sqrt{1-B}\le T\le1-(1-B)^2$. W13-O gives $\sup_kT_k=r$. |
| Error exponents, exponential | Both match $r$ | Both match $r$ |
| Error exponents, linear | Both match $r$ | Both match $r$ |
| Success exponents, exponential | $1-B$ can have exponent $\gamma/2$ at true exponent $\gamma$ | Both match the true success exponents by $1-r\le1-T\le2(1-r)$. |
| Success exponents, linear | Both zero by uniform guessing | Both zero by the same bound |
| Reliable and strong-converse sets, exponential | Both agree with $r$, including all endpoints | W13-F gives all real targets and nonconvergence using the exponential intervals. |
| Reliable and strong-converse sets, linear | Both agree with $r$, including all endpoints | W13-F uses the linear intervals and discards precisely $n\le1/\gamma$. |

The following counts describe the formulas. They assume a parameterized integral of the full one-observation density vector, with preparation and individual evaluations external. They are distinct from a bit complexity theorem.

| Quantity | General cell | Exponential, fixed $\gamma>0$ | Linear, fixed $\gamma>0$ |
| --- | --- | --- | --- |
| Integrals per order | One law transform, two $M$-dimensional Euclidean integrals | Dimensions $\lceil e^{n\gamma}\rceil$ | Dimensions $\lceil n\gamma\rceil$ |
| Terms and parameters | $O(M)$ terms, $M$ weights, $M$ signs and one normalization, two real scalar optimizations, one unbounded integer for W13-O | $O(e^{n\gamma})$ terms, same order of growth for the dimensions | $O(n)$ terms and dimensions |
| Precision for a certified one-order estimate $z$ with absolute error $\delta$ | Require $8M\delta\le\max(0,z-\delta)$ for the [W4 enclosure](../manuscripts/fourier.md). For W13-O a single $k+2\ge1/\eta$ controls only the analytical gap by $\eta$. | Replace $M$ by $\lceil e^{n\gamma}\rceil$ | Replace $M$ by $\lceil n\gamma\rceil$ |
| Evaluation, optimization and storage | Frequency continuum and countable tests. No finite worst-case numerical work or memory bound established for deciding equality or convergence. | Same limitation | Same limitation |
| Inverse specification with exact table and root access | One entry and root per cell, two symbols per label. No integration or optimization. Listing all laws takes $O(M)$ entries. | $O(e^{n\gamma})$ entries | $O(n)$ entries |

## Impossibility and recovery

The order and interval criteria give exact mathematical equivalences. No general impossibility of finite computation follows from those equivalences. The manuscript cites two separate restrictions. [W3](../manuscripts/mixture-gap.md) excludes recovery of the exponential success exponent from the entire scalar mixture table even with unrestricted computation. The joint likelihood transform suffices. [W5](../manuscripts/precision.md) excludes deterministic finite dependence at the exact interior table for either closed comparison under all admissible positive-tolerance real replies in the stated unary expectation model. Its affine perturbation argument leaves richer access open. The [screening results](../manuscripts/screening.md) concern estimates with confidence under their own access assumptions.

## Independent audit

[A18-O](A18_order_01.md) checked both threshold directions and challenged finite prefixes. [A25](A25_gridcheck_01.md) reconstructed the quantifier order, tested ceiling ties, shared cells and the blank construction, and accepted the scope of `Regions`. Their diagnostic code and outcomes are recorded there. Earlier proofs and manuscripts have separate reviews in [W4](W4_coord_04.md) and [W7](W7_coord_07.md). No fresh referee verdict for W13 is claimed.

The [primary comparisons](../manuscripts/rate-sets.md#relation-to-earlier-results) use Routtenberg and Tabrikian (21), (27)–(28), Sason and Verdú (165) and Theorem 11, Eberlein, Glau and Papapantoleon Remarks 3.1, 3.3 and Theorem 3.2, Polyanskiy, Poor and Verdú Theorem 38 (188)–(191) and footnote 11 in the journal edition, and Verdú and Han §V Theorem 7. These are related fixed-prior, inversion, erasure and channel results. The manuscript makes no priority claim.

## Formal verification

In the [pinned environment](../ENVIRONMENT.md) use Lean 4.37.0-rc1, bundled Lean4Lean and Mathlib `31ce06ea`. Each row below gives the exact exported type by link, revision, command arguments to `bash scripts/verify.sh` and archived log. All listed runs used only `propext`, `Classical.choice` and `Quot.sound`, passed Lean and Lean4Lean and exited 0. The [manuscript map](../manuscripts/rate-sets.md#formal-record) identifies the declarations used within each export.

| Claims and exact type | Revision | Command arguments | Log and declarations | Scope review |
| --- | --- | --- | --- | --- |
| W13-O,F,I [classification](../../Statement/Classification.lean#L13-L34), [Components](../../Statement/Resolution.lean#L15-L19), [OrderClaims](../../Statement/Execution.lean#L22-L32) | `c81c698` | `theorem Statement.Classification MinimaxTesting.classification` | [55,477](../logs/classification-c81c698.log) | A18-O, A25 |
| W13-S,F and comparison [synthesis](../../Statement/Synthesis.lean#L17) | `01d1a31` | `theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis` | [53,521](../logs/synthesis-01d1a31.log) | [V4](V4_referee_04.md) |
| W13-B [rateAndOracle](../../Statement/RateAndOracle.lean#L12-L31) | `4a2bb88` | `theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` | [33,114](../logs/clean-rate-oracle-4a2bb88.log) | [V7](V7_referee_07.md) |
| Dual and mixture [mixtureProof](../../Statement/Formal.lean#L13) | `a0bfb55` | `f1 Statement.Formal MinimaxTesting.mixtureProof` | [34,981](../logs/f1-a0bfb55.log) | [V1](V1_referee_01.md) |
| Mixture gap and linear success [recovery](../../Statement/GapRecovery.lean#L84) | `722fa9d` | `theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [34,401](../logs/gap-722fa9d.log) | [V3](V3_referee_03.md) |
| Additive replies [results](../../Statement/Precision.lean#L544) | `2c59026` | `theorem Statement.Precision MinimaxTesting.Precision.results` | [28,011](../logs/precision-2c59026.log) | [V5](V5_referee_05.md) |

## Outcome

Draft complete. The [board](../BOARD.md#manuscripts-and-final-review) tracks the remaining independent manuscript review and coordinator repetition of `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` at `c81c698`. Exact numerical equality and convergence have no finite decision procedure supplied by this draft. No new universal obstruction or final research verdict is claimed.

## Final validation

**Validated 2026-12-21.** The [independent referee](V13_ratecheck_01.md) accepted the manuscript at `aa54b3d`. The coordinator reran `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` at detached clean revision `c81c698` in the [pinned environment](../ENVIRONMENT.md). Both frozen checks passed. The transitive audit reported `[propext, Classical.choice, Quot.sound]`. Lean accepted and Lean4Lean replayed 55,477 declarations with exit 0. See the [clean log](../logs/clean-classification-c81c698.log). The [verification index](../VERIFICATION.md) records the repeats for the other cited targets. No open referee objections remain in the stated scope.
