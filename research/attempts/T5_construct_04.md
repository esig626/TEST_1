# T5_construct_04 · Explicit Fourier cutoff

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T5_construct_04 (T5) |
| Agent and date claimed | construct, 2026-12-21 |
| Starting revision | `cf4c003ffd98c31ad98619e6326d23941217848294942208ced2f947c6afb17e`. Claim published in `41fe37c`. |
| Exact question and method | Address A4 by replacing the abstract cutoff with a smooth transition on the squared Euclidean norm. Count elementary operations and formally identify the resulting Fourier score and converse with the earlier T4 score for every frozen experiment. |
| Dependencies and their verification status | [T4](T4_construct_03.md), [X2](X2_coord_02.md), [A4](A4_fourier_01.md) and Mathlib smooth transition. T5 verification and independent review pending. |

Use every frozen experiment, with arbitrary sampling space and individual laws, and fix the entire array in $(n,M)$ before varying $\gamma>0$ or choosing the exponential or linear growth path. Write $E=e_n^\star$, $S=1-E$ and $B$ for the full optimized mixture.

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T5-A | For every $M$, $r\in\mathbb R$ and $y\in\mathbb R^M$, the cutoff has the explicit formula below, is smooth as a function of $y$ and has compact support. The expression uses $O(M)$ terms. | sketch | [Explicit definition and lemmas](../../Statement/PowerExplicit.lean#L22-L50). The linear operation count is an informal reading of the formula. | Mathlib smooth transition and the Euclidean norm identity |
| T5-B | For every frozen experiment and probability $\mu$, the explicit score agrees with the T4 score at every weight and the explicit converse agrees with the T4 converse and integrated power converse. The risk comparison requires $\mu$ to dominate every sampling law. | proved | [Explicit score and equalities](../../Statement/PowerExplicit.lean#L105-L135) | T5-A and T4 |
| T5-C | The four tests and numerical estimates for the value carry over without changes from T4 and X2. | sketch | T5-B substitutes an equal value independently at each $(n,M)$. | T4, X2 and the access assumptions in T4-C |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `41fe37c` | Review A4's objection to counting operations in the original chosen bump. | The smoothness, support and plateau used in T4 suffice for the equality argument. | Mathlib's choice of a bump base does not supply its elementary operation count. | Use a specified cutoff for the evaluation formula. The previous value comparisons remain applicable by equality. |
| 2026-12-21, `8bcca7c` | Prove the explicit transition formula, smoothness, compactness and equality after the scalar supremum. | Local Lean compiler exited 0. | See outcome for subsequent checks. | No changes to T4, the frozen definitions or the optimized value. |

### T5-A. Exact kernel and size

For a real number $t$ let $b(t)=0$ for $t\le0$ and $b(t)=\exp(-1/t)$ for $t>0$. For $y\in\mathbb R^M$ put

$$z=r-\sum_{i=1}^M y_i^2,\qquad
\chi_r(y)=\frac{b(z)}{b(z)+b(1-z)}.$$

The denominator is positive since at least one of $z,1-z$ is positive. Mathlib supplies the smoothness, range and endpoint properties of $b(t)/(b(t)+b(1-t))$. The squared norm avoids differentiation of the Euclidean norm at zero. The cutoff vanishes whenever $\|y\|^2\ge r$, including the entire space when $r\le0$, so its support lies in the compact closed ball of radius $\sqrt{\max(0,r)}$. For fixed $y$ it equals one whenever $r\ge1+\|y\|^2$.

Compute $z$ once using $M$ squares, at most $M$ additions and a subtraction. The cutoff uses two comparisons, at most two exponentials and a constant number of other scalar operations. In the remaining kernel factor $\|(w_i e^{y_i})_i\|_{M+2}$, skip zero weights and evaluate each positive-weight power by $\exp((M+2)(\log w_i+y_i))$. Summation and the final positive root require $O(M)$ elementary operations. This counts elementary expressions, without assuming unit bit cost for evaluating transcendental functions.

### T5-B. Score equality

For $p=M+2$ set $h_{w,r}(y)=\chi_r(y)\|(w_i e^{y_i})_i\|_p$. Take the same one-observation characteristic function $\Phi_d$ and the same Fourier convention as in [T4-A and B](T4_construct_03.md#t4-a-and-b-exact-expression). The optimized value is

$$T=1-\inf_w\inf_{d\in\mathbb R}\sup_{r\in\mathbb R}
\operatorname{Re}\int_{\mathbb R^M}\Phi_d(t)^n\widehat h_{w,r}(t)\,dt.$$

The new kernel is smooth and compactly supported, so the existing Fourier inversion lemma applies. For each fixed $w,d$ its transformed value is an expectation of the nonnegative perturbed score times a cutoff in $[0,1]$. Integer values of $r$ tending to infinity give eventual pointwise equality with the uncut score. This score is integrable by T4. Dominated convergence shows that the supremum over all real $r$ equals the same uncut integral as in T4. Therefore the infimum over $d$ gives identical scores, and the optimization over $w$ gives identical converse values. No equality of the two cutoffs at a fixed $r$ is asserted.

## Tightness and cost

| Test | Full mixture compared with $E$ | Proposed bound compared with the mixture and $E$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite guarantee | $1-\sqrt S\le B\le E$ | $1-\sqrt S+\sqrt S E/4\le T\le E$ and $1-\sqrt{1-B}\le T\le1-(1-B)^2$ | T5-B and T4-B for a dominating $\mu$ |
| Error exponent | Both limits match $E$ on exponential and linear paths. | Both limits match $E,B$ on both paths. Exact zeros coincide. | T5-C, $E/2\le T\le E$ |
| Success exponent | Exponential can lose a factor two. Both linear limits vanish. | Both limits match $S$ on exponential and linear paths. | T5-C, $S\le1-T\le2S$ |
| Both endpoint-rate sets | Both sets coincide with those for $E$ under either growth law. | Same conclusion, including every boundary point. | T5-C, X2 |

The frequency discretization in T4-C approximates the uncut objective directly. It uses the same one-observation transform here and does not evaluate either bump. The same perturbation, frequency grid, oracle enclosures, simplex approximation, remaining bit costs, stopping rule and exact-zero qualification therefore apply. Set $C_0=2+nM/\tau$ for absolute accuracy $\tau=2^{-a}$, $a\ge2$ an integer.

| Quantity | General $n,M$ | Exponential path | Linear path |
| --- | --- | --- | --- |
| Formula and individual observation integrals | $O(M)$ elementary terms, one parameterized integral on $X$, two Euclidean integrals of dimension $M$ and a continuum of frequencies | $O(e^{n\gamma})$ terms and dimensions | $O_\gamma(n)$ terms and dimensions |
| Parameters and constraints | $M$ weights, two scalar optimizations, $M+1$ constraints | $O(e^{n\gamma})$ | $O_\gamma(n)$ |
| Dense query, work and memory upper bounds outside oracle cost | $\exp(O(M\log C_0))$ | $\exp(O_\gamma(e^{n\gamma}(n+\log(1/\tau))))$ | $\exp(O_\gamma(n\log(n/\tau)))$ |
| Input precision | $O((n+M)\log C_0)$ bits per component | $O_\gamma(e^{n\gamma}(n+\log(1/\tau)))$ | $O_\gamma(n\log(n/\tau))$ |

## Impossibility and recovery

The repair concerns only the elementary formula for the cutoff. No bound on the number of scalar frequency queries for exact evaluation, no polynomial deterministic evaluation theorem and no lower bound for other methods follow from this repair.

## Independent audit

[A4](A4_fourier_01.md) flagged the choice of cutoff and proposed the explicit scalar transition. T5 applies it to a polynomial in the coordinates and supplies the resulting equality proof. The [pinned Mathlib definition](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L148-L165) specifies the transition quotient using [the piecewise exponential](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L35-L43). Independent inspection of the new module and the cost statement is pending.

## Formal verification

Revision `8bcca7c6b15cb04f9b57c315652ded583f05718a53b47f9aa13b8b4cc6485cc4`. The exact declaration types are in [Statement.PowerExplicit](../../Statement/PowerExplicit.lean). The local compilation used Lean 4.37.0-rc1, aarch64-unknown-linux-gnu, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| T5-A | [Explicit formula](../../Statement/PowerExplicit.lean#L27-L31) | `8bcca7c`, `MinimaxTesting.Power.explicitCutoff_formula` | Below | Compiler exit 0 | Pending |
| T5-A | [Smoothness](../../Statement/PowerExplicit.lean#L33-L38) | `8bcca7c`, `MinimaxTesting.Power.explicitCutoff_smooth` | Below | Compiler exit 0 | Pending |
| T5-A | [Compact support](../../Statement/PowerExplicit.lean#L40-L49) | `8bcca7c`, `MinimaxTesting.Power.explicitCutoff_compact` | Below | Compiler exit 0 | Pending |
| T5-B | [Kernel inversion](../../Statement/PowerExplicit.lean#L54-L65) | `8bcca7c`, `MinimaxTesting.Power.explicitKernel_eq` | Below | Compiler exit 0 | Pending |
| T5-B | [Removal of cutoff](../../Statement/PowerExplicit.lean#L67-L98) | `8bcca7c`, `MinimaxTesting.Power.sup_explicitCutoff` | Below | Compiler exit 0 | Pending |
| T5-B | [Scalar supremum](../../Statement/PowerExplicit.lean#L114-L122) | `8bcca7c`, `MinimaxTesting.Experiment.explicitFourierScore_sup` | Below | Compiler exit 0 | Pending |
| T5-B | [Score identity](../../Statement/PowerExplicit.lean#L124-L127) | `8bcca7c`, `MinimaxTesting.Experiment.explicitFourierScore_eq` | Below | Compiler exit 0 | Pending |
| T5-B | [Converse identity](../../Statement/PowerExplicit.lean#L129-L131) | `8bcca7c`, `MinimaxTesting.Experiment.explicitFourierConverse_eq` | Below | Compiler exit 0 | Pending |
| T5-B | [Power identity](../../Statement/PowerExplicit.lean#L133-L135) | `8bcca7c`, `MinimaxTesting.Experiment.explicitFourierConverse_power` | Below | Compiler exit 0 | Pending |

The following local compiler command returned no output and exited with status 0.

```sh
source .lake/env.sh
export LEAN_PATH=$(cat .lake/leanpath) LEAN_NUM_THREADS=1
flock .lake/lean.lock lean Statement/PowerExplicit.lean -o .lake/build/lib/lean/Statement/PowerExplicit.olean
```

Independent replication for the main equality and the explicit arithmetic formula follows. Use the corresponding theorem names from the table for any other separately cited declarations. The author has not independently audited the axioms or run either replay.

```sh
bash scripts/verify.sh theorem Statement.PowerExplicit MinimaxTesting.Experiment.explicitFourierConverse_power
bash scripts/verify.sh theorem Statement.PowerExplicit MinimaxTesting.Power.explicitCutoff_formula
```

## Outcome

The [joint synthesis replay](../logs/synthesis-01d1a31.log) at `01d1a31` passed the permitted axiom audit (propext, Classical.choice, Quot.sound) and both kernels, exit 0. Lean4Lean checked 53,521 declarations. The only unrelated files at launch were an audit note and a separate untracked precision experiment. The cited modules were committed and unchanged. The numerical algorithms are outside this target. [A4](A4_fourier_01.md) reviewed the identity and separate cost estimates. Replicate using `bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis`. The [joint target](../../Statement/Synthesis.lean) verifies the elementary cutoff identity, its use in the transformed converse and the finite and limiting comparisons. Computational counts and T4-C remain sketches. The dependency tables above preserve the initial checks.
