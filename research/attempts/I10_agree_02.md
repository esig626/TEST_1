# Attempt record

[Shared board](../BOARD.md) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I10_agree_02, I10 |
| Agent and date claimed | agreement, 2026-12-21 |
| Starting revision | `902ac74` |
| Exact question and method | Formalize the second moment bound for random coordinate permutations of polynomial words in [L2-C](L2_lit_01.md). Expand the pair law in products of centered equality indicators. Use covariance projections and subset probabilities to bound each coefficient. |
| Dependencies and their verification status | I9 compiles through `902ac74`. No audited replay of I9 yet. L2-C is a sketch. Correction and legal experiment embedding are separate. |

## Claims

Take a finite alphabet $F$ with $q\ge2$ symbols, also indexing the positions of each word. Write $U$ for the uniform law on all $F\to F$ words. Let $A$ be a nonempty finite seed space, $W:A\to(F\to F)$ and $\theta$ a uniform member of the finite product of the permutation groups at each position. Define $D_\theta$ as the law of $i\mapsto\theta_i(W(a)_i)$ for a uniform seed $a$. For any law $D$, write $Df=\sum_x D(x)f(x)$ and $Z(D)$ for the probability of no matching position between two independent draws from $D$. All sums over seeds, positions, words and permutations are finite.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I10-P | For every $t\ge0$, if all projections of $W$ through size $t$ are uniform, each nonempty subset coefficient defined below is at most $(q-1)^{-t}$. | sketch | Sum nonnegative quadratic forms over a block, following [A8-V](A8_methods_01.md). | I9 definitions and Mathlib |
| I10-V | Under I10-P, for every real test $f$ on words, $\mathbb E_\theta[(D_\theta f-Uf)^2]\le(q-1)^{-t}U(f^2)$. | sketch | The two-symbol covariance, tensor expansion and the quadratic forms below. | I10-P |
| I10-C | Let $F$ be a field, $t\ge2$, $q\ge4t^2$, and use [I9](I9_agree_01.md) polynomial words. Let $H$ be any real subspace of tests containing constants, $k=\dim H$, $\eta>0$, $\delta=2/q^t$, $c=k\sqrt{\delta/\eta}$ and $r=(\eta+2c)/(1+c)$. The variance is at most $\delta U(f^2)$ for every $f$. For some $\theta$ and probability $P$, $Ph=Uh$ on $H$, $\mathrm{TV}(P,D_\theta)\le r$, $\lvert Z(U)-Z(D_\theta)\rvert\ge1/(4t!)$ and $\lvert Z(U)-Z(P)\rvert\ge1/(4t!)-2r$. | sketch | [I8](I8_correct_01.md) applies directly after converting to finite masses. | I10-V, I8-H, I9-W |
| I10-G | Under the field, $q,t,H$ assumptions of I10-C, if $2k^2(48t!)^3\le q^t$, there is such a match with $\mathrm{TV}(P,D_\theta)\le 1/(16t!)$ and $\lvert Z(U)-Z(P)\rvert\ge 1/(8t!)$. | sketch | Use $\eta=1/(48t!)$ to ensure $c\le\eta$. | I10-C |

**Proof structure for I10-P.** Define $C(x,y)=q1_{x=y}-1$ for symbols and $K_S(x,y)=\prod_{i\in S}C(x_i,y_i)$ for words. For a real weight $g$ on seeds set
$$Q_S(W,g)=\mathbb E_{a,b} K_S(W(a),W(b))g(a)g(b),\qquad
\lambda_S=Q_S(W,1)/(q-1)^{|S|}.$$
All expectations over $a,b$ use independent uniform seeds. For uniform words $z$, $\mathbb E_z K_S(z,x)K_S(z,y)=K_S(x,y)$ by direct multiplication and independence across positions. Thus $Q_S(W,g)$ is an average of squares. Summing $K_J$ over all $J\subseteq B$ gives the nonnegative product $q^{|B|}1_{x_B=y_B}$. When $|B|\le t$ this product has mean one over $(W(a),W(b))$. The empty subset accounts for one, so every nonempty subset of size at most $t$ has coefficient zero.

For $|S|\ge t$, take $B\subseteq S$ of size $t$ and put $L=S\setminus B$. The nonnegative forms satisfy
$$Q_S(W,1)\le\sum_{J\subseteq B} Q_{J\cup L}(W,1)
=\mathbb E_{a,b} q^t1_{W(a)_B=W(b)_B}K_L(W(a),W(b))
\le(q-1)^{|L|}.$$
Division gives the asserted bound. This step needs no special structure of the code after uniformity has been established.

**I10-V.** For one uniform permutation $\sigma$,
$$\mathbb E_\sigma C(\sigma x,u) C(\sigma y,v)
= C(x,y) C(u,v)/(q-1).$$
At $y=x$ this is the reproducing identity. For fixed $x$ every off-diagonal value is the same by swaps fixing $x$, and the sum over $y$ is zero. Expand the joint density of the two permuted words relative to two independent uniform words by multiplying these one-coordinate identities for $1+C$. Integration against $f(u)f(v)$ gives
$$\mathbb E_\theta (D_\theta f)^2=\sum_{S\subseteq F}\lambda_S Q_S(\mathrm{id},f).$$
Here the identity uses the entire word space as seeds. The sum of $Q_S(\mathrm{id},f)$ is $U(f^2)$ by the full-block equality indicator. Center $f$ by its uniform mean, so the empty subset contributes zero. Apply I10-P and $U((f-Uf)^2)\le U(f^2)$.

**I10-C and I10-G.** For $q\ge 2t$, $(1-1/q)^t\ge1-t/q\ge1/2$. The variance bound with $\delta=2/q^t$ follows. Use I8-H to select $\theta,P$. Changing one draw in the no-agreement event costs at most total variation by centering a $[0,1]$-valued test at $1/2$. Changing both costs at most twice TV by the triangle inequality. Combine with I9-W. For the finite dimension budget in I10-G, $c^2=2k^2/(q^t\eta)\le\eta^2$ gives $r\le3\eta$.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, claim `dfe54b2` | Initially planned to bound each coefficient by expanding signed terms for collisions and distinct seeds. | Replaced by the [A8-V](A8_methods_01.md) block argument. | The direct expansion would require a support argument and an extra size condition. | The projection proof applies to every uniform seed with the required projections. |
| 2026-12-21, `31d7d6a` | Prove nonnegativity and sum over a block. | I10-P compiled. | No variance bound from these estimates alone. | Arbitrary t-wise uniform words. |
| 2026-12-21, `f95664e` | Average the joint density over coordinate permutations by swap symmetry. | I10-V compiled. | Requires a uniform random permutation per coordinate. | The two draws always share the same permutation. |
| 2026-12-21, `f47941a` and `8b1b7ba` | Transfer to masses and combine with I8-H and I9-W. | I10-C and I10-G compiled. | Positivity of the final gap in I10-G uses an explicit dimension budget. | The unconditional TV estimate and I10-C hold without that budget. |

## Tightness and cost

The full mixture $B$ is compared with $E=e_n^\star$ and $S=1-E$ by [F1](F1_formal_01.md) and [I3](I3_formal_02.md). Use the same array indexed by cells for all positive rates in the exponential and linear grids.

| Test | Full mixture compared with $E$ | I10 scope | Remaining gap |
| --- | --- | --- | --- |
| Finite guarantee | $1-\sqrt S\le B\le E$ | I10-G gives incompatible answers for the auxiliary two-draw probability at any absolute error strictly less than $1/(16t!)$. | Needs a transfer to a legal experiment and a target risk or score. |
| Error exponent | Both limits preserved in both grids. | No comparison on either grid. | A discrepancy for $Z$ does not give a risk ratio. |
| Success exponent | Both limits can lose half on the exponential grid. Both vanish on the linear grid. | No comparison on either grid. | Need a success separation. |
| Limit sets | Both endpoints transfer including boundary membership on both grids. | No conclusion in either grid. | A discrepancy with $t$ growing may vanish. |

Here $H$ is a prescribed space of exact real linear probes, with unrestricted computation and memory. Include constants in the dimension count. For conditional scaling as in [L2](L2_lit_01.md) let $q=\Theta(M^{1/8})$, $t=\lfloor\sqrt{\log q}\rfloor$. Then $\log(t!)=O(t\log t)=o(\log q)$. The dimension bound below is sufficient for indistinguishability at the auxiliary event.

| Quantity | General $n,M$ | Exponential grid | Linear grid |
| --- | --- | --- | --- |
| Number of exact linear probes including constants | $k\le \lfloor q^{t/2}/\sqrt{2(48t!)^3}\rfloor$ | Upper budget $\exp(\Theta_\gamma(n^{3/2}))$ | Upper budget $\exp(\Theta_\gamma((\log n)^{3/2}))$ |
| Variables and constraints for a given permutation choice | $q^q$ masses with nonnegativity and $k$ linear equalities, plus TV. | $\exp(\Theta_\gamma(ne^{n\gamma/8}))$ masses | $\exp(\Theta_\gamma(n^{1/8}\log n))$ masses |
| Work, precision and memory | An existence argument with exact answers. Listing all $(q!)^q$ mass vectors requires $(q!)^q q^q$ entries. | $\exp(\Theta_\gamma(ne^{n\gamma/4}))$ entries | $\exp(\Theta_\gamma(n^{1/4}\log n))$ entries |

The listing size is a cost for that explicit representation. The argument does not require a listing or bound the internal cost of an oracle.

## Impossibility and recovery

The same linear observations can hide a change in $Z$ meeting I10-G. A deterministic answer from the shared inputs cannot be within a radius strictly below half this gap on both candidates. An exact two-draw observable distinguishes them immediately. The full list of word masses from $q^q$ singleton probes also suffices for recovery. No minimality result follows. [I13](I13_agree_03.md) handles adaptive transcripts. The [mask experiment](I11_mask_01.md) and any precision transfer require additional work.

## Independent audit

[A8-V](A8_methods_01.md) contributed the positive block sum argument, so independent review of this attempt is assigned to [A9](A9_discrepancy_01.md). The verification entries await both kernels and audit. No numerical evidence underpins the proofs.

## Formal verification

Lean 4.37.0-rc1, pinned Mathlib. All four local commands returned exit 0 with empty output on the indicated sources. Each linked type gives the precise hypotheses. The independent verification commands are separate.

```sh
bash .lake/obj AgreementProjection
bash .lake/obj AgreementPermutation
bash .lake/obj AgreementLaw
bash .lake/obj AgreementCorrection
```

| Claim ID | Exact Lean type | Revision, module and declaration | Verification command | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I10-P | [coefficient_bound](../../Statement/AgreementProjection.lean#L163-L165) | `31d7d6a`, `Statement.AgreementProjection`, `MinimaxTesting.Agreement.coefficient_bound` | `bash scripts/verify.sh theorem Statement.AgreementProjection MinimaxTesting.Agreement.coefficient_bound` | Pending | A9 |
| I10-V | [permute_variance](../../Statement/AgreementPermutation.lean#L147-L150) | `f95664e`, `Statement.AgreementPermutation`, `MinimaxTesting.Agreement.permute_variance` | `bash scripts/verify.sh theorem Statement.AgreementPermutation MinimaxTesting.Agreement.permute_variance` | Pending | A9 |
| I10-C | [code_variance](../../Statement/AgreementLaw.lean#L65-L69) | `f47941a`, `Statement.AgreementLaw`, `MinimaxTesting.Agreement.code_variance` | `bash scripts/verify.sh theorem Statement.AgreementLaw MinimaxTesting.Agreement.code_variance` | Pending | A9 |
| I10-C | [code_correction](../../Statement/AgreementCorrection.lean#L60-L73) | `8b1b7ba`, `Statement.AgreementCorrection`, `MinimaxTesting.Agreement.code_correction` | `bash scripts/verify.sh theorem Statement.AgreementCorrection MinimaxTesting.Agreement.code_correction` | Pending | A9 |
| I10-G | [matched_gap](../../Statement/AgreementCorrection.lean#L113-L121) | `8b1b7ba`, `Statement.AgreementCorrection`, `MinimaxTesting.Agreement.matched_gap` | `bash scripts/verify.sh theorem Statement.AgreementCorrection MinimaxTesting.Agreement.matched_gap` | Pending | A9 |

## Outcome

Through `8b1b7ba` the word-family variance and exact correction are compiled with explicit finite inequalities. The next step is the [adaptive variant](I13_agree_03.md). The [board](../BOARD.md#research-avenues) tracks the separate experiment and precision requirements.

## Joint replay update

On 2026-12-21 the [exact conjunct `WordResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
