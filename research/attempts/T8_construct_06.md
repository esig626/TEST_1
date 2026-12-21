# T8_construct_06 · Relative error on the simplex grid

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T8_construct_06 (T8) |
| Agent and date claimed | construct, 2026-12-21 |
| Starting revision | `a1a0456e7acd021d08064f4db56e2f952c9d2cbc1409637e644d208f407dcfc1`. Claim published in `6eb13a8`. |
| Exact question and method | Use normalized ceilings and floors on the T7 grid for relative comparisons on both the error and success scales. Prove finite accuracy and a constant success factor when $N\ge4M^2$ for every experiment with dominating probability. |
| Dependencies and their verification status | [T7](T7_construct_05.md), [T1-B](T1_construct_01.md), [P1](P1_coord_01.md) and Minkowski's inequality. Independent T8 verification pending. |

Take any array of frozen experiments indexed by $(n,M)$, held fixed as $\gamma>0$ varies. Use any probability $\mu$ dominating the individual laws, including the arithmetic mean of those laws. Write $E=e_n^\star$, $S=1-E$, $B$ for the optimized mixture, $F(w)$ for the integrated power norm at $p=M+2$ and $T=1-\inf_w F(w)$. Let $G_N$ be the normalized count grid from T7 and $Y=1-\min_{v\in G_N}F(v)$. One-observation access for each exact score follows by [T5-B](T5_construct_04.md#t5-b-score-equality).

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T8-A | For every $N>0$ and simplex $w$, some $v\in G_N$ satisfies $v_i\ge Nw_i/(N+M)$ at all labels. For every $c\ge0$ and simplex vectors $v\ge cw$, $1-F(v)\ge c(1-F(w))$. | sketch | [Ceilings, residuals and integration](../../Statement/WeightGridRelative.lean#L19-L143) | T7 grid, power interpolation, homogeneity, Minkowski |
| T8-B | Every $N>M$ gives $NT/(N+M)\le Y\le T$ and $1-T\le1-Y\le N(1-T)/(N-M)$. If $N\ge4M^2$, $T-Y\le E/(4M)$. | proved | [Infimum comparisons and finite margin](../../Statement/WeightGridRelative.lean#L145-L232) | T7 and T8-A |
| T8-C | Every $N\ge4M^2$ gives the finite inequalities below and the row hypothesis of [precision_limits](../../Statement/ScorePrecision.lean#L48-L53). Thus the four tests hold for any such choices at all valid indices of either growth law. | proved | [Approval and finite tests](../../Statement/WeightGridTests.lean#L18-L46) | T8-B, P1, mixture theorem |
| T8-D | The execution costs and numerical margins given below suffice under T4-C's enclosure assumptions. | sketch | Algebra and direct enumeration | T4-C, T7-C, T8-B, P1 |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `6eb13a8` | Reverse the domination direction in T7. | Ceilings preserve a positive fraction of the weights. | The norm comparison alone controls success in the wrong direction for error. | Split off the excess weights and charge their total mass using Minkowski. |
| 2026-12-21, `7615004` | Formalize the residual argument and optimize both comparisons. | Lean compiler exit 0. | Exact scores are used throughout. | Relative approximation on both scales including zero error. |
| 2026-12-21, `da825b0` | Supply P1's row condition and derive finite accuracy and direct mixture comparison. | Lean compiler exit 0. | Independent audit, axiom check and replay pending. | The exact grid resolution depends only on $M$. |

### T8-A and B. Two witnesses in the same grid

For $N>0$ choose $c_i=\lceil Nw_i\rceil$ and $C=\sum_i c_i$. Then $0\le c_i\le N$ and $N\le C\le N+M$. Thus $v_i=c_i/C\ge aw_i$ where $a=N/(N+M)$. Every zero weight stays zero. The grid includes this vector by definition.

For $v_i\ge c w_i$ and $c\ge0$, decompose the weighted product-density vector as $c(w_i f_i)_i+((v_i-cw_i)f_i)_i$, where $f_i$ is the $n$-observation density relative to $\mu^{\otimes n}$. Minkowski's inequality and $\|z\|_p\le\sum_i z_i$ on nonnegative vectors give

$$F(v)\le c F(w)+\sum_i(v_i-cw_i)=cF(w)+1-c.$$

The integrals exist by domination by finite sums of integrable densities. Each density integrates to one, including when several laws coincide or have disjoint supports. Rearrangement gives the desired relative comparison for the complement.

For $N>M$ set $g=1-Y$, $s=1-T$ and $b=N/(N-M)$. The ceiling witness gives $(g-1+a)/a\le F(w)$ for every $w$. The floor witness from T7 gives $g/b\le F(w)$ for every $w$. Taking infima in each inequality and using $s\le g$ proves T8-B, without assuming an optimizing prior exists. When $N\ge4M^2$,

$$0\le T-Y\le\frac{M}{N+M}T\le\frac{E}{4M}.$$

### T8-C. Transfer

The power score has slack $\sqrt S E/4$ above $1-\sqrt S$ and obeys $1-T\le2S$. Uniform guessing gives $S\ge1/M$, hence $E/(4M)\le\sqrt S E/4$ and $E/(4M)\le S$. This verifies the finite bounds used by P1. Comparing each of $Y,B$ through $E$ gives

$$1-\sqrt S\le Y\le E,\qquad S\le1-Y\le3S,\qquad
1-\sqrt{1-B}\le Y\le1-(1-B)^2.$$

For any $\varepsilon\in(0,1)$, $Y\le1-\sqrt{1-\varepsilon}$ suffices for $E\le\varepsilon$, which requires $Y\le\varepsilon$. Also $Y\ge1-\varepsilon$ suffices for $E\ge1-\varepsilon$, which requires $Y\ge\max(1-\sqrt\varepsilon,1-3\varepsilon)$. These are inclusions of valid sample-size sets. The same inclusions apply to their permanent tails even when the arrays are nonmonotone.

## Tightness and cost

| Test | Full mixture compared with $E$ | Grid compared with the mixture and $E$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample guarantee | $1-\sqrt S\le B\le E$ | $Y\in[0,1]$ and the direct inequalities above | T8-C and [F1](F1_formal_01.md) |
| Error exponent | Both limits match $E$ on exponential and linear paths. | Both limits match $B$ and $E$ on exponential and linear paths, including exact zeros. | $E/2\le Y\le E$, P1 |
| Success exponent | Exponential paths can lose a factor two. Both linear limits are zero. | Both limits equal those of $S$ on exponential and linear paths. | $S\le1-Y\le3S$ and [I3](I3_formal_02.md) |
| Both endpoint sets | Both sets match $E$ on exponential and linear paths. | Both sets match $B$ and $E$ for every rate on each path, including every boundary point. | T8-C and P1. Equality of sets does not require existence of a single threshold. |

### T8-D. Arithmetic and remaining precision

For exact scores choose $N=4M^2$. To leave room for numerical errors choose $N=8M^2$, giving $T-Y\le E/(8M)$ by T8-B. Suppose all candidate scores have absolute errors at most $\tau$ and $y$ denotes one minus the minimum of their approximations. Then $|Y-y|\le\tau$. Put $Y^-=\max(0,y-\tau)$. It satisfies $0\le Y^-\le Y$ and $Y-Y^-\le2\tau$. Thus $16M\tau\le Y^-$ suffices for $T-Y^-\le E/(4M)$ and all P1 tests. When $E>0$ the stopping condition eventually holds as $\tau$ tends to zero since $Y\ge E/2$. When $E=0$, exact certification can use the separate overlap information in [C1](C1_cert_01.md). No universal finite precision for certifying exact zero is assumed.

Stream all $W=(N+1)^M$ count vectors. Weight generation takes $O(M\log M)$ bits of workspace and bit operations per vector by T7-C. For dyadic endpoint comparisons of length $q$, include $O(q)$ per vector. Scores may share the same observation integrals. For instance, apply the frequency rule of [T4-C](T4_construct_03.md) to the fixed candidate scores. The T4 perturbation, node and arithmetic bounds are uniform in the simplex. Skip T4's original simplex approximation. Use $C_0=2+nM/\tau$ and $\tau=2^{-k}$ for an integer $k\ge2$. Charge separately the preparation of the dominating law and densities, and the cost of obtaining the requested scalar enclosures over the observation space. The table gives upper bounds for this dense implementation per precision level.

| Quantity | General $n,M$ | Exponential growth | Linear growth |
| --- | --- | --- | --- |
| Expanded candidate count | $W=\exp(O(M\log M))$ | $\exp(O_\gamma(e^{n\gamma} n))$ | $\exp(O_\gamma(n\log n))$ |
| Exact score at one candidate | One parameterized observation integral, two auxiliary $M$-dimensional integrals, $O(M)$ terms and two scalar optimizations as in T5 | $O(e^{n\gamma})$ terms and dimensions | $O_\gamma(n)$ terms and dimensions |
| Grid variables and constraints | $M$ integers in $[0,N]$, normalization computed after selection | $O(e^{n\gamma})$ counts | $O_\gamma(n)$ counts |
| Dense observation queries, outside bit work and memory | $\exp(O(M\log C_0))$ | $\exp(O_\gamma(e^{n\gamma}(n+\log(1/\tau))))$ | $\exp(O_\gamma(n\log(n/\tau)))$ |
| Requested input bits per component | $O((n+M)\log C_0)$ | $O_\gamma(e^{n\gamma}(n+\log(1/\tau)))$ | $O_\gamma(n\log(n/\tau))$ |

The expanded grid remains superpolynomial in $M$. The exact transform as a function of a single prior has a continuum of frequencies. T8 removes the need to tune the grid to $E$ and leaves the problem of computing each score accurately.

## Impossibility and recovery

No general computational lower bound follows. The expense of enumeration and the precision of the score oracle are separate issues. [T6](T6_coord_03.md) studies a finite moment approximation with its own precision requirements.

## Independent audit

Pending. Check separately the direction of each coordinate comparison, integrability of the residuals, the step with infima and the zero-error case. The finite Minkowski step uses Mathlib's `Real.Lp_add_le_of_nonneg` on nonnegative real arrays. The numerical costs require a separate review of the access assumptions in T4-C.

## Formal verification

The relative module is `Statement.WeightGridRelative` at `7615004b2171077d6010b2fb91d14e53dd214b7b0135dfe766aa199fe57408dd`. The tests module is `Statement.WeightGridTests` at `da825b012136d3ca2ad45e455932688e41cdff545b6547ffff0e7a259f9fa29f`. Declarations below are in `MinimaxTesting`. Lean 4.37.0-rc1, aarch64-unknown-linux-gnu, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| T8-A | [Sum domination](../../Statement/WeightGridRelative.lean#L20-L22) | `7615004`, `Power.norm_le_sum` | Below | Compiler exit 0 | Pending |
| T8-A | [Ceiling](../../Statement/WeightGridRelative.lean#L44-L45) | `7615004`, `Experiment.powerGrid_ceil` | Below | Compiler exit 0 | Pending |
| T8-A | [Residual comparison](../../Statement/WeightGridRelative.lean#L74-L77) | `7615004`, `Experiment.powerIntegral_complement` | Below | Compiler exit 0 | Pending |
| T8-B | [Relative grid](../../Statement/WeightGridRelative.lean#L151-L156) | `7615004`, `Experiment.powerGrid_relative` | Below | Compiler exit 0 | Pending |
| T8-B | [Finite loss](../../Statement/WeightGridRelative.lean#L205-L208) | `7615004`, `Experiment.powerGrid_loss` | Below | Compiler exit 0 | Pending |
| T8-C | [P1 approval](../../Statement/WeightGridTests.lean#L20-L22) | `da825b0`, `Experiment.powerGrid_approved` | Below | Compiler exit 0 | Pending |
| T8-C | [Finite tests](../../Statement/WeightGridTests.lean#L29-L36) | `da825b0`, `Experiment.powerGrid_tests` | Below | Compiler exit 0 | Pending |

Local compiler log, both commands produced no output and exited 0.

```sh
source .lake/env.sh
export LEAN_PATH=$(cat .lake/leanpath) LEAN_NUM_THREADS=1
flock .lake/lean.lock lean Statement/WeightGridRelative.lean -o .lake/build/lib/lean/Statement/WeightGridRelative.olean
flock .lake/lean.lock lean Statement/WeightGridTests.lean -o .lake/build/lib/lean/Statement/WeightGridTests.olean
```

Independent replication commands for the combined theorems follow. Axiom audit and two kernel checks remain pending here.

```sh
bash scripts/verify.sh theorem Statement.WeightGridRelative MinimaxTesting.Experiment.powerGrid_relative
bash scripts/verify.sh theorem Statement.WeightGridTests MinimaxTesting.Experiment.powerGrid_tests
```

## Outcome

The exact finite optimization meets the four mathematical comparisons subject to review and replay. The dense implementation remains expensive and the score precision remains input dependent. The next step is independent review and integration with [T6](T6_coord_03.md).

## Joint verification on 2026-12-21

**Proved** within the [exact type](../../Statement/Certified.lean#L13-L86) of `MinimaxTesting.Experiment.certified` at `18ee791` with source `119f6cb`. Relative grid bounds, the approved finite score and its four tests via the verified transfer in [P1](P1_coord_01.md). The auxiliary construction and arithmetic estimates are not separately claimed here.

`bash scripts/verify.sh theorem Statement.Certified MinimaxTesting.Experiment.certified` passed on the [pinned toolchain](../ENVIRONMENT.md). The [log](../logs/certified-18ee791.log) records only `propext`, `Classical.choice` and `Quot.sound`, acceptance by the Lean kernel, Lean4Lean replay of 53,564 declarations and exit 0. Review by [A5](A5_oracle_01.md) and for the cost discussion [A6](A6_exact_01.md). This supersedes the pending status above for this scope. The clean validation and manuscript are tracked on the board.
