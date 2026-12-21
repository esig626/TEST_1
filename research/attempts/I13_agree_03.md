# Attempt record

[Shared board](../BOARD.md) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I13_agree_03 / I13 |
| Agent and date claimed | agree, 2026-12-21 |
| Starting revision | 8b1b7ba63a449e4f912d6968634f58d726536dc5b3d807969de9b4f2c1157f15 |
| Exact question and method | Quantify indistinguishability under deterministic adaptive scalar probes on words, with optional exact two-position marginal matching. |
| Dependencies and their verification status | I10 code_correction and matched_gap compiled at 8b1b7ba, pending review. |

## Claims

Let $F$ be any field of order $q$, $t\ge2$ an integer with $4t^2\le q$, and $U$ the uniform law on words $X=F^F$. The only hidden parameter is an arbitrary probability $p$ on $X$. For arbitrary query type $Q$ and arbitrary known maps $c:Q\to\mathbb R$ and $g:Q\to(X\to\mathbb R)$, one query $z\in Q$ returns
$$c(z)+\sum_x p(x)g(z)(x).$$
A deterministic tree with at most $k$ queries may stop early. Each query's continuation is an arbitrary function of its exact real answer. The output type $Y$ is arbitrary except where a real estimate is specified. All internal computations and memory are free. No independent sampler, membership oracle for hidden masses or input listing the masses is assumed.

Write $Z(p)$ for the probability that two independent draws from $p$ agree nowhere. Define the budget condition $C(m)$ by $2m^2(48t!)^3\le q^t$. A witness below is a law $p$ with
$$|Z(U)-Z(p)|\ge1/(8t!),\qquad \mathrm{TV}(p,D_\theta)\le 1/(16t!)$$
for some coordinatewise permuted polynomial law $D_\theta$ from [I9](I9_agree_01.md). The witness can depend on the procedure.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I13-A | For every tree, every $c,g$ and every finite set $E$ of additional real tests on $X$, if $C(k+\lvert E\rvert+1)$ holds, some witness has the same output as $U$ and matches its expectation for every test in $E$. | sketch | Apply I10-G on the linear span of the transcript's integrands, constants and $E$. | [I10-G](I10_agree_02.md) |
| I13-P | Under $C(k+q^4+1)$ the same output is obtained on a witness whose one- and two-position marginals all equal those of $U$. | sketch | Include all $q^4$ ordered coordinate and symbol tests in $E$. | I13-A |
| I13-E | Under $C(k+q^4+1)$ every real-output tree has absolute error at least $1/(16t!)$ in estimating $Z$ on some probability with the same one- and two-position marginals as $U$. | sketch | Triangle inequality for the common output. | I13-P |
| I13-X | For words on any nonempty finite alphabet with the same one- and two-position marginals as uniform words, the mean agreement count against any fixed word is one. With total mass one, $\mathbb E[K-1_{K>0}]=Z(p)$ for the two-draw agreement count. | sketch | Sum the one-position identities and use linearity. | I9 reference uniformity |
| I13-M | Under I13-P, for every public [mask design](I11_mask_01.md) on these words with mask size $q$ equal to the field cardinality and $n\ge1$, the scalar queries can be taken to be normalized one-observation likelihood integrals for the actual experiment. | sketch | Each query is the known offset plus a linear functional of the hidden word law by [row_query](../../Statement/MaskExperiment.lean#L166-L169). | I13-P, I11 |

**Transcript reduction.** For each response function run the tree once. If it stops the empty set suffices. Otherwise keep its first query and the trace of the subtree selected by its reply. Induction gives a finite set of at most $k$ queries such that matching all their replies ensures the same output. This handles arbitrary branching without continuity. The trace can itself be part of the output. Apply this construction with the oracle for $U$. The span has dimension at most $k+|E|+1$ even if some tests are redundant or some query is repeated. Every law from I10-G for this span has all required replies, including the known offsets.

**Two-position tests.** The indicators $1_{x_i=a,\ x_j=b}$ use at most $q^4$ functions. Repeated positions with the same prescribed symbol recover one-position marginals. Even if the common marginals are provided for free, the two laws still satisfy the same promise. As their $Z$ values differ by at least $1/(8t!)$, one error is at least half the gap.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, claim `3dcc32e` | Generalize the [I7](I7_coord_04.md) trace idea to arbitrary query and output types. | A finite set avoids padding the trace with dummy queries. | A probe of a two-word law is excluded by the stated model. | Empty query types and stopping before the budget are allowed. |
| 2026-12-21, `5d16205` | Include every ordered two-position test and use one-position uniformity to derive the excess count identity. | I13-A, P, E and X compiled. | This does not yet explain how the hidden count affects minimax risk. | The proof works on all finite fields of the stated size. |
| 2026-12-21, `56ff11d` | Transfer the result to mask-row queries and bundle word-level claims. | I13-M and the replay declaration compiled. | A general design need not produce a numerical risk gap. | [I14](I14_agree_04.md) uses a specific encoding. |

## Tightness and cost

The same cell-indexed array is used for both ceiling paths for every positive rate. [F1](F1_formal_01.md) and [I3](I3_formal_02.md) give the full-mixture column with $E=e_n^\star$ and $S=1-E$.

| Test | Full mixture compared with $E$ | Result of I13 | Remaining gap |
| --- | --- | --- | --- |
| Finite guarantee | $1-\sqrt S\le B\le E$ | Two matched transcripts have distinguishable $Z$ values. | An interval for $Z$ need not yield an admissible interval for $E$. |
| Error exponent | Both limits preserved on both paths. | No exponent conclusion on either path. | Need the relative effect of the event on risk. |
| Success exponent | On exponential paths both limits can lose half. On linear paths both vanish. | No exponent conclusion on either path. | Need a success comparison at sufficient precision. |
| Both limit sets | Both transfer on both grids with all boundary memberships. | No rate conclusion. | The target gap can shrink with $t$. |

**Cost model and scaling.** Fixing all ordered two-position marginals costs up to $q^4$ extra linear conditions in the existence proof, even if they are freely supplied. No charge is assumed for choosing integrands from previous replies. An arbitrarily precise exact real response is one call. The decision tree can have infinitely many branches. A depth bound controls the number of calls on a realized path.

For the scaling columns only, use the [L2](L2_lit_01.md) choice $q=\Theta(M^{1/8})$, $t=\lfloor\sqrt{\log q}\rfloor$. At $t$ growing this way, $\log(t!)=O(t\log t)$ and the logarithm of the dimension budget is $(t/2)\log q-O(t\log t)$. Subtracting $q^4+1$ leaves the same leading growth. The estimates in the table are conditional substitutions in the exact finite inequality.

| Quantity | General $n,M$ | Exponential grid | Linear grid |
| --- | --- | --- | --- |
| Maximum depth excluded at absolute error strictly below $1/(16t!)$ for $Z$ | $\lfloor q^{t/2}/\sqrt{2(48t!)^3}\rfloor-q^4-1$ for nonnegative budget. | $\exp(\Theta_\gamma(n^{3/2}))$ | $\exp(\Theta_\gamma((\log n)^{3/2}))$ |
| Parameters and constraints | Arbitrary selection maps, up to $k+q^4+1$ matched linear constraints and $q^q$ nonnegative masses. | $\exp(\Theta_\gamma(ne^{n\gamma/8}))$ masses. | $\exp(\Theta_\gamma(n^{1/8}\log n))$ masses. |
| Work, precision and memory | At least one unit per call. No separate memory bound. The gap scale takes $O(t\log t)$ fractional bits. | $O_\gamma(\sqrt n\log n)$ bits. | $O_\gamma(\sqrt{\log n}\log\log n)$ bits. |

## Impossibility and recovery

The depth exclusion is for $Z$ with the indicated absolute precision, even with exact symbol-pair information and fully adaptive affine probes. A sampler or a genuine two-draw query can reveal different information. With full unary access, one exact singleton probe per word recovers every mass, so direct summation of $Z$ takes $q^q$ calls and $O(q\cdot q^{2q})$ arithmetic and symbol comparisons using $O(q^q)$ stored masses. No lower bound matching this recovery cost is claimed. The obstruction alone leaves open coarser guarantees, randomized methods, and the four minimax tests.

## Independent audit

[A9](A9_discrepancy_01.md) is assigned the independent review. The claims are analytic and do not rely on computed examples. Kernel verification and the final audit verdict remain separate.

## Formal verification

Lean 4.37.0-rc1, pinned dependencies. The serialized local checks for the final versions each returned exit 0 with empty output. See the table for exact types, sources and the separate verification commands.

```sh
bash .lake/obj AgreementTrace
bash .lake/obj AgreementMask
bash .lake/obj AgreementBundle
```

| Claim ID | Exact Lean type | Revision, module and declaration | Verification command | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I13-A | [adaptive_gap](../../Statement/AgreementTrace.lean#L53-L62) | `5d16205`, `Statement.AgreementTrace`, `MinimaxTesting.Agreement.adaptive_gap` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.adaptive_gap` | Pending | A9 |
| I13-P | [adaptive_pairs](../../Statement/AgreementTrace.lean#L86-L94) | `5d16205`, `Statement.AgreementTrace`, `MinimaxTesting.Agreement.adaptive_pairs` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.adaptive_pairs` | Pending | A9 |
| I13-E | [adaptive_error](../../Statement/AgreementTrace.lean#L111-L116) | `5d16205`, `Statement.AgreementTrace`, `MinimaxTesting.Agreement.adaptive_error` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.adaptive_error` | Pending | A9 |
| I13-X | [SamePairs.mean](../../Statement/AgreementTrace.lean#L135-L137) | `5d16205`, `Statement.AgreementTrace`, `MinimaxTesting.Agreement.SamePairs.mean` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.SamePairs.mean` | Pending | A9 |
| I13-X | [SamePairs.excess](../../Statement/AgreementTrace.lean#L159-L162) | `5d16205`, `Statement.AgreementTrace`, `MinimaxTesting.Agreement.SamePairs.excess` | `bash scripts/verify.sh theorem Statement.AgreementTrace MinimaxTesting.Agreement.SamePairs.excess` | Pending | A9 |
| I13-M | [mask_transcript](../../Statement/AgreementMask.lean#L33-L41) | `56ff11d`, `Statement.AgreementMask`, `MinimaxTesting.Agreement.mask_transcript` | `bash scripts/verify.sh theorem Statement.AgreementMask MinimaxTesting.Agreement.mask_transcript` | Pending | A9 |
| I9-W, I10 and I13-A/P/E/X | [Joint word-level type](../../Statement/AgreementBundle.lean#L15-L72) | `56ff11d`, `Statement.AgreementBundle`, `MinimaxTesting.Agreement.agreement_bundle` | `bash scripts/verify.sh theorem Statement.AgreementBundle MinimaxTesting.Agreement.agreement_bundle` | Pending | A9 |

## Outcome

At `56ff11d` the adaptive obstruction applies to a two-word statistic with matched low-order marginals. The mask corollary provides the same outputs on actual rows. The next step is the [two-observation risk transfer](I14_agree_04.md). See the [board](../BOARD.md#research-avenues) for remaining requirements and audit progress.

## Joint replay update

On 2026-12-21 the [exact conjunct `WordResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
