# I6. Binary reliability levels in a finite alphabet

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I6_binary_01, I6 (finite-alphabet part of I1.3) |
| Agent and date claimed | binary, 2026-12-21 |
| Starting revision | `6bffc26`. Claim published at `6b6314b`. |
| Exact question and method | For $n=M=2$, arbitrary weights on $d$ reliability levels and errors in $[0,1/2]$, prove the exact frozen minimax risk identity and linearity in the weights of each scalar query against the hidden uniform mixture. Use finite sums and the decision taking the more reliable bit. |
| Dependencies and their verification status | Frozen [Statement.lean](../../Statement.lean), [FormalRules](../../Statement/FormalRules.lean) and the [cost definition](../../Statement/ReliabilityCost.lean). Both new modules passed direct Lean checks. Axiom audit, replay and independent review are pending. No dependence on the sparse separation argument or the mixture theorem. |

## Claims

For any $d\in\mathbb N$, let $w$ be a probability vector on $\mathrm{Fin}\,d$, and let $r_i\in[0,1/2]$ be arbitrary. The existence of $w$ excludes $d=0$. For $b,c\in\{0,1\}$ put $p_i(c,b)=1-r_i$ when $b=c$ and $p_i(c,b)=r_i$ otherwise. Both labels use the same observed alphabet of pairs $(i,b)$. The law for label $c$ assigns mass $w_i p_i(c,b)$ to that pair. The following claims include all ties and all zero weights.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I6-M | For every $(i,b)$ the equal mixture $\mu$ assigns it mass $w_i/2$. | proved | Sum both labels' masses and divide by two. | Finite sums |
| I6-L | For each $(i,b)$ with $w_i\ne0$, the vector of Radon–Nikodym derivatives relative to $\mu$ has coordinate $2p_i(c,b)$ for each $c$. | proved | Integrate the derivative on that singleton and cancel its positive mixture mass. | I6-M |
| I6-Q | For every real function $q$ of the observation and normalized likelihood vector, the scalar answer is exactly $\sum_i w_i a_i(r,q)$ with coefficients given below. | proved | Expand the finite integral, separating zero masses. | I6-M, I6-L |
| I6-R | The minimax risk over all frozen randomized rules on two independent observations equals $\sum_{i,j}w_i w_j\min(r_i,r_j)$. | proved | A pointwise maximizing decision has equal conditional success under both labels. | Finite sums, frozen rule lemmas |

### Scalar queries

The one-observation oracle returns

$$\int q\left(x,\left(\frac{dR_c}{d\mu}(x)\right)_{c=0,1}\right)\,d\mu(x)
= \sum_i w_i a_i(r,q),\qquad
a_i(r,q)=\frac12\sum_{b=0,1}q\big((i,b),(2p_i(c,b))_{c=0,1}\big).$$

The finite alphabet makes every resulting integrand integrable, without a uniform bound on the class of queries. At an atom of zero mixture mass both summands vanish after multiplication by $w_i$, regardless of the representative chosen for the derivatives. The actual Lean definition uses the Radon–Nikodym derivative and its real projection. The coefficient depends only on the query and the public reliability levels.

### Risk

Compare the likelihoods on the sample $((i,b),(j,a))$. The factor $w_iw_j$ is common. Suppose $r_i\le r_j$. When both bits agree, choosing that bit gains $1-r_i-r_j\ge0$ in conditional likelihood over the other label. When they differ, choosing $b$ gains $r_j-r_i\ge0$. The same computation with the indices interchanged covers $r_j<r_i$. Thus the decoder choosing the bit of the smaller error probability, with ties going to the first draw, maximizes the sample mass under the selected label.

For any randomized rule, the weighted average of the two sample masses is bounded by that maximum at every sample. Sum over samples to compare the sums of the two correct probabilities. Conditional on $i,j$, the decoder has success $1-\min(r_i,r_j)$ under either label, so its worst error is the displayed quadratic cost. Every other rule's largest error is at least the average of its two errors, which is at least this same cost. The infimum in `Experiment.minimaxRisk` therefore gives the equality. The argument introduces no prior or restriction on the competing rules.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `6b6314b` | Specialize the oracle to an observed finite level with hidden law. | Query coefficients can depend on the level. | The mixture varies with the hidden weights. Its full disclosure would reveal them. | Applies when access is by scalar answers only. |
| 2026-12-21, `d7b40f5` | Evaluate the actual normalized derivatives on positive atoms. | Direct check passed after expanding the singleton indicator and the application of a sum of measures. | Division by a zero weight would be invalid. | Zero contributions handled before division, so sparse alternatives are allowed. |
| 2026-12-21, `ea1414a` | Compare correct probabilities pointwise and sum over the frozen sample space. | Direct check passed. A redundant simplification was removed and the check repeated cleanly. | No gap identified in the finite identity. Independent audit remains open. | The proof covers equal reliabilities and both endpoints. |

## Tightness and cost

| Test | Full mixture compared with $e_n^\star$ | Contribution of I6 | Remaining scope |
| --- | --- | --- | --- |
| Finite sample | [F1](F1_formal_01.md) gives the full guarantee. | I6-R computes the target exactly at $n=M=2$ in this family. I6-Q supplies the oracle reduction. | The matching and adaptive incompatibility claims belong to [I5](I5_construct_07.md) and [I7](I7_coord_04.md). |
| Error exponents | Both lower and upper limits agree under exponential and linear growth by F1. | No asymptotic assertion. | Neither growth law is constrained here. |
| Success exponents | [I3](I3_formal_02.md) shows the possible factor of two under exponential growth. Both linear limits are zero. | No asymptotic assertion. | No lower or upper limit for growing $n$ follows from this family. |
| Both endpoint sets | F1 preserves both sets including boundaries under each growth law. | No assertion about rates. | Exponential and linear rate membership and boundary questions remain outside I6. |

| Quantity | Fixed $n=M=2$ | Exponential growth | Linear growth |
| --- | --- | --- | --- |
| Formula size and observation integrals | Each exact scalar answer is one observation integral with $2d$ summands. Direct cost evaluation with known weights uses $d^2$ terms. | No estimate at growing $n$. | No estimate at growing $n$. |
| Parameters, constraints and optimization | The family has $d$ public rates and a hidden $d$-entry probability vector. The formula has no optimization. | Outside scope. | Outside scope. |
| Work, precision and memory | With explicit inputs, direct evaluation uses $O(d^2)$ real operations and $O(d)$ input storage. Each oracle answer is exact, with arbitrary processing of past answers. No bit-cost guarantee. | Outside scope. | Outside scope. |

## Impossibility and recovery

The reduction alone excludes no method. It converts each answer into one linear functional of the weights, as needed by [I5](I5_construct_07.md) and [I7](I7_coord_04.md). An oracle revealing the whole measure $\mu$ would supply all weights by I6-M. The finite alphabet therefore does not establish the distinct fixed-public-reference claim in [I1.3](I1_obstruction_01.md#i13-a-scalar-integral-lower-bound). Precision-dependent procedures, full parameterized functions, and sampling access require separate arguments.

## Independent audit

Pending independent reconstruction, challenge and source comparison. No numerical computation or novelty claim.

## Formal verification

In namespace `MinimaxTesting.Reliability`, prepend the following universal binder to each type in the table.

```lean
∀ {d : ℕ} (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d),
```

Lean 4.37.0-rc1 with the pinned dependencies in [ENVIRONMENT](../ENVIRONMENT.md). Development commands `bash .lake/obj ReliabilityBinaryValue` and `bash .lake/obj ReliabilityBinary` each exited 0 with no output on the final pass. Official commands below are for the coordinator. Development checks leave the claims at `sketch`.

| Claim ID | Exact Lean type after common binder | Revision, module and declaration | Command | Axioms, kernels and log | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I6-M | `∀ x : Fin d × Fin 2, (mean (binary r hr w)).real {x} = w.val x.1 / 2` | `d7b40f5` [Statement.ReliabilityBinaryValue](../../Statement/ReliabilityBinaryValue.lean#L70), `binary_mean` | `bash scripts/verify.sh theorem Statement.ReliabilityBinaryValue MinimaxTesting.Reliability.binary_mean` | Pending | Pending |
| I6-L | `∀ x : Fin d × Fin 2, w.val x.1 ≠ 0 → likelihood (binary r hr w) x = fun c => 2 * bitProb (r x.1) c x.2` | `d7b40f5` [Statement.ReliabilityBinaryValue](../../Statement/ReliabilityBinaryValue.lean#L85), `binary_likelihood` | `bash scripts/verify.sh theorem Statement.ReliabilityBinaryValue MinimaxTesting.Reliability.binary_likelihood` | Pending | Pending |
| I6-Q | `∀ q : Query d, value (binary r hr w) q = ∑ i, w.val i * coeff r q i` | `d7b40f5` [Statement.ReliabilityBinaryValue](../../Statement/ReliabilityBinaryValue.lean#L103), `binary_value` | `bash scripts/verify.sh theorem Statement.ReliabilityBinaryValue MinimaxTesting.Reliability.binary_value` | Pending | Pending |
| I6-R | `(binary r hr w).minimaxRisk = cost r w` | `ea1414a` [Statement.ReliabilityBinary](../../Statement/ReliabilityBinary.lean#L94), `binary_risk` | `bash scripts/verify.sh theorem Statement.ReliabilityBinary MinimaxTesting.Reliability.binary_risk` | Pending | Pending |

## Outcome

Direct Lean checks passed. Next steps are [I7](I7_coord_04.md) for adaptive queries and recovery, independent audit and the coordinator's replay of the recorded declarations. No conclusion about unrestricted algorithms or the asymptotic questions follows from I6 alone.

## Joint verification on 2026-12-21

**Proved** for I6-M, I6-L, I6-Q, I6-R. [Joint type](../../Statement/RateAndOracle.lean) `MinimaxTesting.rateAndOracle` at `f2b5fa1`, target source `4a2bb88`. The intermediate lemmas cited above were checked transitively. The [log](../logs/rate-oracle-f2b5fa1.log) records the invocation `bash scripts/verify.sh theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` using [pinned versions](../ENVIRONMENT.md), the three permitted axioms, acceptance by the default kernel, independent replay of 33,114 declarations and exit 0. The separate mathematical reviews are [A6](A6_exact_01.md) and [A7](A7_scope_01.md). This supersedes pending checks within that exact scope. Other cost estimates remain informal. Clean validation is separate.
