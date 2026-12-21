# I17. Matched inputs at fixed relative tolerance

[Board](../BOARD.md) · [L2-R](L2_lit_01.md) · [I13](I13_agree_03.md) · [I15](I15_mask_02.md) · [I16](I16_agree_05.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I17_mask_03 / I17 |
| Agent and date claimed | mask, 2026-12-21 |
| Claim published | 735be96 |
| Starting revision | 74592b96440d6945dd2926293307b0d354c1719f172b2879307c37b8adb2796f |
| Exact question and method | Combine the I15 bounds and matched mask queries to exclude relative accuracy 1/(128 t!) for the two targets within an explicit budget. |
| Dependencies and their verification status | L2-R sketch. I11 at b88b12a, I13 at 56ff11d, I15 at e18a329 and AgreementScale at 198ca2a compiled. T1 via X1 verified. Independent audit required. |

## Access, error and quantifiers

Use the [I13](I13_agree_03.md) deterministic adaptive `Probe` of depth at most k. A query selects any real function of an observation and its local likelihood vector under the uniform one-observation mixture. The reply is the exact integral against that mixture. Computation, choice of functions after earlier answers, internal oracle costs, arithmetic precision and storage are free. A finite public alphabet and the mask design are known. Only the distribution over words is hidden. The same lower bounds on overlap and risk can be supplied for every legal hidden distribution in the design.

Write $E$ for the frozen minimax risk, $T$ for the optimized power converse at $M+2$ and the uniform one-observation mixture, and $B$ for the full frozen mixture converse. A scalar answer y misses a target z at relative tolerance ε if $|y-z|>εz$. The obstruction supplies a single hidden law on which y misses both targets. No algorithm is required to estimate both. Excluding the common scalar on both targets separately suffices.

## Claims

All new assertions are sketches pending independent review, axiom audit and replay. Set $ε_t=1/(128t!)$, $m=288t!$, $ρ=mq^2/(n+mq^2)$ and $w=\binom n2(1-ρ)^{n-2}(ρ/q)^2$. Here $q$ is the size of a finite field F. Use the I11 separated word masks. For the finite assertions assume

$$
n≥2,\quad t≥2,\quad 4q^6≤M,\quad 4t^2≤q,\quad m^2≤q,\quad
2(k+q^4+1)^2(48t!)^3≤q^t.
$$

| Claim | Exact statement | Label | Evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I17-A | For every legal experiment on any measurable space, $T≤E$ and $\lvert E-T\rvert≤E/(M+2)$. | sketch | [relative_accuracy](../../Statement/MaskRelative.lean) | T1 |
| I17-T | Under the finite conditions, every adaptive procedure has an alternative word distribution P with the same output as the uniform word distribution U and the same two-coordinate marginals. Both risks are at most w and their absolute difference is at least $8ε_t w$. | sketch | [relative_trace](../../Statement/MaskRelative.lean) | I13 and I15 |
| I17-F | Additionally assume $q^8≤M≤q^{16}$. One public design has the following property for every real output procedure of depth at most k. Some input with uniform two-coordinate marginals forces $\lvert y-E\rvert>ε_t E$ and $\lvert y-T\rvert>ε_t T$. Every pairwise overlap under any hidden law is at least $1/(1+M)$ and every risk is at least $(1-1/M)(1+M)^{-n}$. | sketch | [RelativeHard and relative_field](../../Statement/MaskRelativePaths.lean) | I17-A,T, I11 |
| I17-L | For every natural $a≥1$, all $n≥2$, $M≥\operatorname{labelFloor}(a)$ and $k≤M^a$, the conclusion of I17-F holds with $t=32a+1$. | sketch | [relative_large](../../Statement/MaskRelativePaths.lean) | I17-F, I16 prime and dimension bounds |
| I17-G | For every natural $a≥0$, either ceiling growth law and every $γ>0$, eventually all cells of that path satisfy the conclusion at $k=(n+M)^a$ with $t=32(3a+1)+1$. | sketch | [relative_paths](../../Statement/MaskRelativePaths.lean) | I17-L and I16 path budget |
| I17-X | For the path witnesses of I17-G, both candidates have error tending to zero on either grid, with error exponents infinite on exponential paths and zero on linear paths. | sketch | Squeeze below | Analytic consequence only, outside the joint target |

### Relative accuracy and separation

T1 gives $1-T≤(1-E)^{1-1/(M+2)}$. Weighted arithmetic–geometric mean with the second input 1 bounds this by $1-E+E/(M+2)$. This gives I17-A even at $E=0$.

For any hidden law with the uniform two-position marginals, I13 gives mean agreement count one at two words. Thus the second expected maximum-norm deficit equals the probability that two independent words agree nowhere, as in [I14](I14_agree_04.md). It is at most 1/2 by I15. The I15 upper bound $9/m=4ε_t$ for the normalized contribution outside two words therefore gives $E/w≤1$. I13 supplies a common output and separates the two no-agreement probabilities by at least $1/(8t!)=16ε_t$. Two applications of the triangle inequality leave a risk gap of at least $8ε_t w$. This calculation uses absolute bounds on the remainders.

One candidate has $|y-E|>3ε_t w$, since otherwise the common output would imply a gap of at most $6ε_t w$. The parameters imply $128t!≤M$, so I17-A gives $|E-T|≤ε_t E≤ε_t w$. Thus the same y misses both targets on that candidate. Also $mq^2≤q^3≤M$. I15 gives the common blank probability floor, and I11 supplies the resulting overlap and risk bounds.

### Uniform cells and both growth laws

Use the explicit threshold

$$
\operatorname{labelFloor}(a) =
\left(2(\operatorname{fieldFloor}(a)+(288(32a+1)!)^2)\right)^8,
$$

with [fieldFloor](../../Statement/AgreementScale.lean) from I16. Its prime selection yields a field size q between the stated powers satisfying all finite conditions for $k≤M^a$. The fixed multiplier m depends only on the selected degree. The real tolerance stays positive as n and M grow. I16 bounds $(n+M)^a$ by $M^{3a}$ eventually on each path. Using $3a+1$ as the degree also covers $a=0$. Every fixed real polynomial exponent is covered by any larger natural exponent. A leading constant can likewise be absorbed by raising the degree.

The Lean type has cellwise quantifiers. A procedure may depend on all public cell data. No cross-cell law oracle is supplied. For a given collection of such procedures at a prescribed depth function one can select the failing input once per cell and fix the resulting array before taking paths. There is no assertion that one hidden law works against every possible procedure.

## Attempt history

| Date and revision | Step taken | Outcome | Gap | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21 after 735be96 | Strengthen I14's absolute comparison using the factor E from weighted arithmetic–geometric mean | Compiled for all experiments | An absolute bound alone is insufficient near zero | I17-A controls the score relative to risk |
| Same | Fix m according to t and normalize by the exact two-word coefficient | Matched trace and separation compile | The tolerance decreases with degree | A positive fixed tolerance for each degree |
| Same | Use the I16 prime selection and path bounds | Both grid statements compile and the combined target passes development checks | No independent review or kernel replay yet | All sufficiently large cells at each fixed degree |

## Tightness and cost

I17-X follows from the all-blank event and the upper bound on E. For each witness,

$$
(1-1/M)(1+mq^2/n)^{-n}≤E≤w=
\frac{n-1}{2n}m^2q^2(1+mq^2/n)^{-n}.
$$

On exponential paths $q≥M^{1/16}$ makes $\log(1+mq^2/n)$ diverge while $\log(m^2q^2)/n$ stays bounded since $q≤M^{1/8}$. On linear paths $mq^2/n→0$ and $mq^2$ grows at least as a positive constant times $n^{1/8}$. The upper bound tends to zero by $\log(1+x)≥x/2$ for $0≤x≤1$, and the lower bound forces the error exponent to vanish. Both statements concern the lower and upper limits. This asymptotic calculation has no claim of Lean verification here.

| Test | Full mixture B compared with E | Optimized T compared with E | What I17 excludes |
| --- | --- | --- | --- |
| Finite guarantee | F1 square-root comparison | X1 and the relative bound I17-A | Only the displayed approximation accuracy. A coarser one-sided certificate can still fit both inputs. |
| Error exponents | F1 preserves lower and upper limits on both grids | X1 likewise. For these inputs I17-X gives infinity on exponential paths and zero on linear paths. | No exponent discrepancy |
| Success exponents | Linear limits vanish and I3 permits loss on exponential paths in general | X1 preserves both limits. Both vanish on these witnesses in either regime. | No success-exponent obstruction |
| Both endpoint sets | F1 preserves both sets and boundaries | X1 likewise. I17-X has reliable discrimination at every positive rate, including all positive boundaries, and no strong-converse rates. | No incompatibility of rate sets |

| Quantity | General $n,M$ | Exponential grid | Linear grid |
| --- | --- | --- | --- |
| Adaptive exact scalar calls required uniformly for the displayed accuracy | More than $M^a$ in I17-L for fixed a at its tolerance. I17-G excludes $(n+M)^a$ at its path tolerance. | More than $(n+M)^a$ eventually, exponential in n for $a>0$ | More than $(n+M)^a$ eventually, order $n^a$ for the excluded budget |
| Auxiliary scale bits | Overlap floor $O(\log M)$, risk floor $O(n\log M)$ | $O_γ(n)$ and $O_γ(n^2)$ | $O_γ(\log n)$ and $O_γ(n\log n)$ |
| Arithmetic, constraints, preparation, optimization and memory | Free in the query obstruction. Uniform weights already optimize these experiments. | Same | Same |

The overlap and risk floors use the explicit public rational numbers above. No lower bound on memory or size of a formal expression follows. The oracle is exact. A deterministic relative scheme polynomial in $n,M,1/ε$ with fixed exponents independent of ε would fail by taking a larger degree first and then fixing ε at its corresponding tolerance. The fixed factor from $1/ε$ is absorbed eventually. No degree-independent positive tolerance is shown.

## Impossibility and recovery

The two-word no-agreement probability survives exact equality of the scalar responses and of all two-position marginals. A sufficient method must distinguish the two constructed cases at the stated accuracy. Recovering all word masses by $q^q$ exact indicator queries at these positive rates suffices to distinguish and compute on this restricted family, as in I11. This need not be minimal. Procedures with degree depending on tolerance, random success guarantees, richer inputs, and direct approaches to the four tests remain open.

## Independent audit

Pending independent derivation and comparison with primary sources. No numerical computation is used as evidence.

## Formal verification

Lean 4.37.0-rc1 with the [pinned environment](../ENVIRONMENT.md). Full checks use `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.Mask.<declaration>`. The combined command is `bash scripts/verify.sh theorem Statement.MaskRelativePaths MinimaxTesting.Mask.relative_obstruction`.

| Claim | Exact type in source, namespace MinimaxTesting.Mask | Revision | Development command | Axiom audit and both kernels | Reviewer |
| --- | --- | --- | --- | --- | --- |
| I17-A | [MaskRelative.relative_accuracy](../../Statement/MaskRelative.lean) | 89c35fb | `bash .lake/obj MaskRelative`, exit 0 | pending | pending |
| I17-T | [MaskRelative.relative_risk](../../Statement/MaskRelative.lean) | 89c35fb | `bash .lake/obj MaskRelative`, exit 0 | pending | pending |
| I17-T | [MaskRelative.relative_trace](../../Statement/MaskRelative.lean) | 89c35fb | `bash .lake/obj MaskRelative`, exit 0 | pending | pending |
| I17-F | [MaskRelative.misses_relative](../../Statement/MaskRelative.lean) | 89c35fb | `bash .lake/obj MaskRelative`, exit 0 | pending | pending |
| I17-F | [MaskRelativePaths.relative_field](../../Statement/MaskRelativePaths.lean) | 89c35fb | `bash .lake/obj MaskRelativePaths`, exit 0 | pending | pending |
| I17-L | [MaskRelativePaths.relative_large](../../Statement/MaskRelativePaths.lean) | 89c35fb | `bash .lake/obj MaskRelativePaths`, exit 0 | pending | pending |
| I17-G | [MaskRelativePaths.relative_paths](../../Statement/MaskRelativePaths.lean) | 89c35fb | `bash .lake/obj MaskRelativePaths`, exit 0 | pending | pending |
| I17-joint | [MaskRelativePaths.relative_obstruction](../../Statement/MaskRelativePaths.lean) | 89c35fb | `bash .lake/obj MaskRelativePaths`, exit 0 | pending | pending |

## Outcome

The finite and path obstructions compile with explicit tolerances, budgets and positive public scales. All I17 claims are sketches pending audit and replay. The [I12](I12_coord_08.md) question about coarser accuracy survives. I17-X is a separate unverified consequence.

## Joint replay update

On 2026-12-21 the [exact conjunct `RelativeResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
