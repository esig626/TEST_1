# Attempt record

[Shared board](../BOARD.md) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I14_agree_04 / I14 |
| Agent and date claimed | agree, 2026-12-21 |
| Starting revision | fb628bf2064cca101353058316c1a75f0d25a390c721a77e918f94c5c22ef653 |
| Exact question and method | Use masks to realize the finite adaptive query lower bound for high absolute accuracy on the actual unrestricted risk at n=2. |
| Dependencies and their verification status | I11 and I13, pending audit and verification. No coarse obstruction assumed. |

## Claims

Use the original unrestricted $R=e_2^\star$ and optimized score $T$ of order $M+2$ with the mean one-observation law as reference. A query is one real integral of any function of the observation and its full vector of normalized densities under this reference. The selection rule may be any deterministic tree of depth at most $k$ with arbitrary branching on each exact real answer. Arithmetic, selection and memory are free. There is no listing of the hidden masses, joint two-observation query, sampler or function-valued oracle. Public inputs may include the full mask design, the word law's one- and two-position marginals, and a lower bound $1/2$ on every pairwise overlap.

Let $F$ be a field with $q$ elements and let $M\ge4q^6$. The experiment is [I11](I11_mask_01.md) with the public position-symbol encoding, hidden law $p$ on $F^F$ and informative-draw probability $\rho$. The expectation and no-agreement event use two independent words from $p$. Assume $p$ has the uniform law's one- and two-position marginals. Write $Z(p)$ for the probability of no agreement. In I14-T and I14-E assume $t\ge2$, $q\ge4t^2$, $\rho=1/2$ and $2(k+q^4+1)^2(48t!)^3\le q^t$.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I14-A | For arbitrary admissible experiments, any sample size and number of labels, the absolute gap of the optimized power score at $M+2$ from the frozen risk is at most $1/M$. | sketch | Apply weighted AM–GM to the known success inequality. | [PowerFinite](../../Statement/PowerFinite.lean#L65-L68) |
| I14-R | For the word experiment and $n=2$, all $\rho\in[0,1]$, $R=(1-\rho)^2(1-1/M)+2(1-\rho)(\rho/q)(q-1)+(\rho/q)^2Z(p)$. | sketch | In the exact series only the last term can depend on the word law. | I11 and [I13-X](I13_agree_03.md) |
| I14-T | For every such query tree, there is a law $p$ with the stated marginals and the same output as on uniform words, with absolute risk gap at least $1/(32q^2t!)$. The output can have arbitrary type. | sketch | I14-R multiplies the I13 gap by $1/(4q^2)$. | I13-M and I14-R |
| I14-E | If additionally $M>80q^2t!$, every tree with one real output has an input satisfying all the stated public promises on which that number is farther than $1/(4M)$ from both $R$ and $T$. | sketch | The risk gap exceeds $2\cdot 5/(4M)$ and I14-A transfers the failure to $T$. | I14-A,T |
| I14-B | For integer $a\ge1$ put $t=16a+1$ and $Q_a=4t^2+80t!+18(48t!)^3+2$. Every finite field of size $q\ge Q_a$ yields I14-E for $M=q^8$ and $k=M^a$. | sketch | Elementary integer inequalities. | I14-E |
| I14-U | For every $a\ge1$ and every $N\in\mathbb N$ there exist a finite field of size $q$, $M=q^8\ge N$, and a public design with rate $1/2$ such that every depth-$M^a$ scalar tree fails as in I14-E on some law. | sketch | Choose a prime at least $\max(N,Q_a)$ and its residue field. | I14-B |

**Power accuracy.** For success $s=1-R$ and $b=(M+2)^{-1}$, the known comparison is $T\le R$ and $1-T\le s^{1-b}$. Weighted AM–GM gives $s^{1-b}\le (1-b)s+b$, hence $R-T\le bR\le 1/M$. I14-A is stated at the last, weaker scale.

**Transfer.** [I11](I11_mask_01.md) handles the whole optimization, including zero-weight labels. Its unshifted two-word intersection has size exactly the agreement count $K$. On the stated marginals $\mathbb E K=1$. Hence $\mathbb E[K-1_{K>0}]=Z(p)$. At $\rho=1/2$ the two laws from [I13-M](I13_agree_03.md) need the same scalar output and satisfy $|R(p)-R(U)|\ge1/(32q^2t!)$. For one law the error in estimating $R$ is at least $1/(64q^2t!)>5/(4M)$. The AM–GM bound implies error strictly greater than $1/(4M)$ for the other target too. The common blank mass gives the promised overlap. Each tree aiming at either target is covered separately.

**Budget.** Since $a\ge1$, $q^4+1\le2q^{8a}$. Thus the budget's left side is at most $18(48t!)^3q^{16a}\le q^t$. The remaining size hypotheses follow directly from $q\ge Q_a$. The field and design are fixed before the tree is chosen. Taking $a$ larger than a proposed fixed polynomial's degree absorbs its constants and any polynomial dependence on the $O(\log M)$ output precision, since $n=2$ and the overlap scale is public and fixed.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, claim `e4066b3`, source `5d16205` | Use a one-sided success comparison and AM–GM. | I14-A compiled. | An error bound of order $1/M$ alone is too large to transfer a separation just above $1/(2M)$. | Strengthen the risk gap by a constant factor. |
| 2026-12-21, `3c4d557` | Use the exact two-word expansion with half of the one-observation mass on a blank. | I14-R,T,E compiled. | Applies at $n=2$. | Both targets share the same failure input, with uniform two-position marginals. |
| 2026-12-21, `bff2097` and `aa15aa6` | Choose the degree-dependent threshold and use prime fields. | I14-B,U compiled, no unbounded-field premise. | This argument alone covers an unbounded subsequence of label sizes. | Enough to exclude uniform polynomial exact scalar query budgets at the stated accuracy. |

## Tightness and cost

The full mixture $B$ obeys [F1](F1_formal_01.md) and [I3](I3_formal_02.md). The exact power score $T$ obeys [X1](X1_coord_01.md). In the table $R=e_n^\star$ and $s=1-R$. For each growth law take any fixed array indexed before evaluating its ceiling paths for all positive rates.

| Test | Full mixture compared with $R$ | Exact score compared with $B,R$ | What I14 excludes |
| --- | --- | --- | --- |
| Finite accuracy | $1-\sqrt s\le B\le R$ | $1-\sqrt s\le T\le R$, hence $1-\sqrt{1-B}\le T\le1-(1-B)^2$. | A uniform deterministic polynomial scalar estimator for $T$ or $R$ within $1/(4M)$, hence also the more demanding P1 certificate of the actual score. |
| Error exponent | Both limits agree on both grids. | Same for $T$ by X1. | No exponent obstruction. |
| Success exponent | Both exponential limits can lose half. Both linear limits vanish. | Both exponents agree with the true ones on both grids. | No exponent obstruction. |
| Limit sets | Both limits and boundary membership transfer for both grids. | Same for $T$ by X1. | No membership obstruction. |

| Quantity | General $n,M$ | Exponential grid | Linear grid |
| --- | --- | --- | --- |
| Exact scalar calls | Already at $n=2$, for any degree $a$ an unbounded sequence of $M$ requires more than $M^a$ calls for the stated precision. | The budget $M^a$ would scale as $\Theta(e^{a n\gamma})$. | The budget $M^a$ would scale as $\Theta_\gamma(n^a)$. |
| Parameters and constraints | Arbitrary functions of previous replies, public masks, overlap scale fixed. The uniform optimum is known. | No optimization charged. | No optimization charged. |
| Work, precision and memory | At least one unit per call, arbitrary exact real arithmetic otherwise, $O(\log M)$ output fractional bits, no memory lower bound. | $O_\gamma(n)$ fractional bits. | $O_\gamma(\log n)$ fractional bits. |

The growth columns evaluate costs only. The fixed-sample lower bound by itself does not imply a lower bound along either growing path.

## Impossibility and recovery

I14 excludes the specified numerical estimators from deterministic polynomially many adaptive exact scalar calls. It does not rule out a different one-sided lower bound satisfying all four tests, a randomized algorithm, or access to function-valued responses. On these particular rows a singleton word mass is recoverable by a query selecting informative observations containing that word, scaled by two. All $q^q$ masses recover $Z$ by double summation and hence the risk by I14-R. They also allow evaluation of the exact score via I11. No recovery cost optimality is asserted.

## Independent audit

[A9-R](A9_discrepancy_01.md) independently reconstructs the finite claims through `3c4d557`. The explicit degree scaling and unbounded prime-field witnesses require separate review. Kernel verification remains pending.

## Formal verification

Lean 4.37.0-rc1 and pinned Mathlib, including `Mathlib.Algebra.Field.ZMod`. The four final local checks each returned exit 0 with empty output. The separate verification commands require the audit and both kernels.

```sh
bash .lake/obj AgreementAccuracy
bash .lake/obj AgreementRisk
bash .lake/obj AgreementBudget
bash .lake/obj AgreementObstruction
```

| Claim ID | Exact Lean type | Revision, module and declaration | Verification command | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I14-A | [score_accuracy](../../Statement/AgreementAccuracy.lean#L17-L18) | `5d16205`, `Statement.AgreementAccuracy`, `MinimaxTesting.Agreement.score_accuracy` | `bash scripts/verify.sh theorem Statement.AgreementAccuracy MinimaxTesting.Agreement.score_accuracy` | Pending | A9 |
| I14-R | [risk_two](../../Statement/AgreementRisk.lean#L22-L29) | `3c4d557`, `Statement.AgreementRisk`, `MinimaxTesting.Agreement.risk_two` | `bash scripts/verify.sh theorem Statement.AgreementRisk MinimaxTesting.Agreement.risk_two` | Pending | A9 |
| I14-T | [risk_trace](../../Statement/AgreementRisk.lean#L51-L60) | `3c4d557`, `Statement.AgreementRisk`, `MinimaxTesting.Agreement.risk_trace` | `bash scripts/verify.sh theorem Statement.AgreementRisk MinimaxTesting.Agreement.risk_trace` | Pending | A9 |
| I14-E | [precision_failure](../../Statement/AgreementRisk.lean#L83-L95) | `3c4d557`, `Statement.AgreementRisk`, `MinimaxTesting.Agreement.precision_failure` | `bash scripts/verify.sh theorem Statement.AgreementRisk MinimaxTesting.Agreement.precision_failure` | Pending | A9 |
| I14-B | [polynomial_failure](../../Statement/AgreementBudget.lean#L63-L65) with [Hard](../../Statement/AgreementBudget.lean#L15-L26) | `bff2097`, `Statement.AgreementBudget`, `MinimaxTesting.Agreement.polynomial_failure` | `bash scripts/verify.sh theorem Statement.AgreementBudget MinimaxTesting.Agreement.polynomial_failure` | Pending | Pending |
| I14-U | [unbounded_failure](../../Statement/AgreementObstruction.lean#L18-L20) | `aa15aa6`, `Statement.AgreementObstruction`, `MinimaxTesting.Agreement.unbounded_failure` | `bash scripts/verify.sh theorem Statement.AgreementObstruction MinimaxTesting.Agreement.unbounded_failure` | Pending | Pending |
| I14-A,T,E,U | [Explicit replay conjunction](../../Statement/AgreementObstruction.lean#L33-L71) | `aa15aa6`, `Statement.AgreementObstruction`, `MinimaxTesting.Agreement.obstruction` | `bash scripts/verify.sh theorem Statement.AgreementObstruction MinimaxTesting.Agreement.obstruction` | Pending | Pending |

## Outcome

Through `aa15aa6` the fixed-sample deterministic precision obstruction compiles. The joint target presents the analytic power bound, finite trace gap, finite precision failure and existence of arbitrarily large witness rows directly in the lowest type universe. [I16](I16_agree_05.md) pursues all sample sizes at least two and both ceiling paths. [I15](I15_mask_02.md) studies relative precision. The [board](../BOARD.md#research-avenues) lists the remaining open requirements.

## Joint replay update

On 2026-12-21 the [exact conjunct `BinarySampleResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
