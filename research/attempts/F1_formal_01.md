# Attempt record

The frozen finite-sample theorem for arbitrary universes. See the [shared board](../BOARD.md).

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | F1_formal_01 / F1 |
| Agent and date claimed | formal, 2026-12-21 |
| Starting revision | 0110369fe1b93810fab1290862ad7383290cf5b4327971776c61b0d8869afd8a |
| Exact question and method | Prove the full frozen proposition in all universes using rule analysis, finite dimensional minimax, measurable selection, directional Hölder and order two accuracy. |
| Dependencies and their verification status | Frozen Statement, pinned Mathlib, supplied sketch. Verification pending. |

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| F1-R | For every frozen experiment and rule the per-label error is one minus the diagonal success, the global and minimax risks lie in [0,1], and the last accuracy inequality holds. | proved | `Statement.FormalRules` | Statement |
| F1-S | For every experiment there are common weights bounding the weighted success of every rule above by 1 minus the minimax risk. | proved | `Statement.FormalMinimax`, separating the open lower orthant from the attainable error vectors | F1-R and Mathlib geometric Hahn–Banach |
| F1-D | For every experiment and every dominating probability measure the entire first conjunct of `MixtureTheorem` holds. | proved | `Statement.FormalDual`, identify the product density on measurable rectangles and split maximizer ties uniformly | F1-S and finite product Fubini |
| F1-H | For each order greater than one, arbitrary two probability measures and a decision with true error bounded by ε in (0,1], its full contribution is at most its selection probability under the auxiliary law. | proved | `Statement.FormalHolder`, apply extended Hölder to the selection and its complement with each absolute continuity checked separately | F1-R and Mathlib Hölder |
| F1-C | The full frozen mixture converse is at most the minimax risk for all frozen experiments. | proved | `Statement.FormalConverse`, sum the per-decision bounds after taking each order supremum, then take the weight supremum | F1-H |
| F1-A | For every frozen experiment the full mixture converse is at least one minus the square root of the minimax success. | proved | Order two at least favourable weights, using a posterior decision rule to control the weighted second moments | F1-S and F1-C |
| F1 | `MinimaxTesting.MixtureTheorem.{u}` for every universe u | proved | Assemble the preceding claims | F1-D, F1-C, F1-A and F1-R |

The complete theorem passed the exact-type check, axiom audit and both kernel replays. Component rows refer to its transitive proof, without separate standalone replays.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, 30dd52e | Published F1 claim. | Began direct verification without assumptions on sample space or law. | Toolchain and cache being prepared. | Supplied sketch. |
| 2026-12-21, 7dd9e57 | Wrote rules, convex separation and measurable maximization. | Direct Lean elaboration passed, with one deprecated name corrected in the source. | Replay and independent review pending. | F1-R, F1-S, F1-D remain sketches under the brief. |
| 2026-12-21, 31d42c3 | Used extended Hölder to avoid any finite-moment premise. | Corrected real and extended power cast directions, direct elaboration passed for F1-H and F1-C. | F1-A under development. | No change to frozen operands or order domain. |
| 2026-12-21, 39492f2 | Constructed the posterior rule, took order two, and assembled `mixtureProof`. | Direct Lean compilation succeeded for all modules. | Formal audit, independent replay and external review pending. | All F1 components elaborated without extra hypotheses. |

## Proof outline for independent review

All steps below have label `sketch` pending the required verification.

1. **F1-R and F1-S.** Every coordinate of a decision rule is measurable in $[0,1]$. Integration preserves the finite sum, giving per-label error $1-\alpha_c$. The set of attainable error vectors is nonempty and convex. It misses the open orthant of vectors with every coordinate strictly smaller than the infimum of global error. Apply Mathlib's `geometric_hahn_banach_open` and normalize the separating functional. No coefficient can be negative, since the orthant is unbounded downwards on that coordinate. Strict separation on the open side makes the coefficient sum positive. Testing constant vectors below the infimum gives the desired weighted error inequality at the infimum.
2. **F1-D.** On measurable rectangles, the integral of the product density equals the product of the individual probabilities by the finite-product integration theorem applied to the restricted measures. Uniqueness identifies the sample law. For each weight vector the randomized rule splitting ties uniformly among likelihood maximizers is measurable and normalized at every sample, even when all weighted densities vanish. This rule attains the weighted integral. The separating weights give the minimum by comparing each weighted average error to the worst error of the same rule.
3. **F1-H and F1-C.** Under each absolute continuity direction separately, apply Hölder to the density and a test in $[0,1]$ in extended nonnegative reals. Its conjugate power is no larger than the test. Forward rearrangement uses $z z^{-1}\leq 1$ including zero and infinity. Apply the reverse inequality to the complement. When absolute continuity fails the corresponding term is zero in the forward direction or negative infinity in the reverse direction since $\varepsilon>0$. Each label gets the full supremum before summation. The sum is at most one for every common mixture. Admissibility of one and an intermediate tolerance between a putative violating global error and the converse handle a possible zero infimum.
4. **F1-A.** Write $Q=\sum_c w_cP_c$ for the mixture of the separating weights. The posterior rule takes $K_c=w_c\,dP_c/dQ$ on the measurable set where the converted real weights sum to one, and chooses a fixed label elsewhere. This set has full $Q$-measure by uniqueness of densities. A zero weight needs no absolute continuity. For $w_c>0$, $H_c=\int(dP_c/dQ)^2\,dQ$ is positive by testing the constant one and finite by $\alpha_c=w_c H_c$. Thus $u_c=\exp(-D_2(P_c\Vert Q))$ satisfies $u_c\alpha_c=w_c$. The code uses the nonnegative real conversion of $u_c$ for every label, which is always bounded by its extended value. For $s=(1-\varepsilon)^2$, the order-two forward contribution gives $\sum_c s u_c\leq 1$. On positive weights the square $u_c(s-\alpha_c)^2\geq0$ yields $2s w_c\leq s^2u_c+w_c\alpha_c$. At zero weights the same inequality follows from nonnegativity. Summation gives $2s\leq s+\sum_c w_c\alpha_c\leq s+1-e_n^\star$. Take the square root and then the infimum. The final inequality follows from $(1-\sqrt{1-e_n^\star})^2\geq0$.

## Tightness and cost

F1 concerns the original product mixture under both growth laws and every admissible $n,M$. It is a finite-sample benchmark. It retains the sample-space integrals and the full optimization, and makes no computational or tensorization claim.

| Test | Scope and status |
| --- | --- |
| Finite sample guarantee for all $n,M$ | F1-C, F1-A and F1-R give the required comparison subject to verification. |
| Error exponent | No limiting assertion here. Both growth laws remain with the asymptotic teams. |
| Success exponent | The square-root comparison alone leaves the possible factor-of-two gap. |
| Rates giving either endpoint | No sets of rates or boundary claims are asserted in F1. |

## Impossibility and recovery

F1 proposes no negative result and excludes no algorithms.

## Independent audit

[A2](A2_refcheck_01.md) independently reconstructed the proof, challenged the separation, absolute continuity and endpoint cases, checked the Lean scope and compared primary sources. No unresolved mathematical objection. There is no numerical evidence to replicate.

## Formal verification

The complete source revision is `39492f2b9d9bf5e54b9a7a4d2d2ef849412696fb224f437dc33a2892ed0f5a4c`. The pinned toolchain is Lean 4.37.0-rc1 on aarch64, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`, with Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Direct elaboration during development used `LEAN_NUM_THREADS=1`, first via `lake env lean` and later via `lean` with the same Lake search path. This does not replace the official checks.

All types below use the implicit parameters of the linked declarations. All qualified names begin with `MinimaxTesting.`. The combined command audits the complete theorem and its transitive dependencies.

| Claim ID | Exact Lean type after section parameters | Revision, module and declaration | Command | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| F1-R | `(∑ d ∈ (Finset.univ : Finset (Fin M)).erase c, E.alpha K d c) = 1 - E.alpha K c c` | 7dd9e57 [FormalRules](../../Statement/FormalRules.lean#L97) `Experiment.error_eq_sub` | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1-R | `E.globalError K ∈ Set.Icc (0 : ℝ) 1` | 7dd9e57 [FormalRules](../../Statement/FormalRules.lean#L110) `Experiment.globalError_mem` | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1-R | `E.minimaxRisk ∈ Set.Icc (0 : ℝ) 1` | 7dd9e57 [FormalRules](../../Statement/FormalRules.lean#L122) `Experiment.minimaxRisk_mem` | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1-R | `1 - Real.sqrt (1 - E.minimaxRisk) ≥ E.minimaxRisk / 2` | 7dd9e57 [FormalRules](../../Statement/FormalRules.lean#L131) `Experiment.sqrt_accuracy` | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1-S | `∃ w : Weights M, ∀ K, E.weightedSuccess w K ≤ 1 - E.minimaxRisk` | 7dd9e57 [FormalMinimax](../../Statement/FormalMinimax.lean#L101) `Experiment.least_favourable` | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1-D | `∀ μ : ProbabilityMeasure X, (∀ c, (E.R c : Measure X) ≪ (μ : Measure X)) → ∃ w : Weights M, (∀ v : Weights M, E.weightedIntegral μ w ≤ E.weightedIntegral μ v) ∧ E.minimaxRisk = 1 - E.weightedIntegral μ w` | 7dd9e57 [FormalDual](../../Statement/FormalDual.lean#L136) `Experiment.dual` | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1-H | `ε ∈ Set.Ioc (0 : ℝ) 1 → 1 - (∫ x, K.weight c x ∂P) ≤ ε → ∀ a : Set.Ioi (1 : ℝ), contribution ε P Q a ≤ ↑(∫ x, K.weight c x ∂Q)` | 31d42c3 [FormalHolder](../../Statement/FormalHolder.lean#L98) `DecisionRule.contribution_le`, for probability measures P and Q | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1-C | `E.minimaxRisk ≥ E.mixtureConverse` | 31d42c3 [FormalConverse](../../Statement/FormalConverse.lean#L41) `Experiment.converse` | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1-A | `E.mixtureConverse ≥ 1 - Real.sqrt (1 - E.minimaxRisk)` | 39492f2 [FormalAccuracy](../../Statement/FormalAccuracy.lean#L95) `Experiment.accuracy` with [FormalPosterior](../../Statement/FormalPosterior.lean#L29) | F1 dependency | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |
| F1 | `MinimaxTesting.MixtureTheorem.{u}` | 39492f2 [Statement.Formal](../../Statement/Formal.lean#L13) `MinimaxTesting.mixtureProof` | `bash scripts/verify.sh f1 Statement.Formal MinimaxTesting.mixtureProof` | [F1 log](../logs/f1-a0bfb55.log), exit 0 | [A2](A2_refcheck_01.md) |

## Outcome

**F1 proved.** At `a0bfb55` the complete proof sources matched `39492f2`. The audit reported only propext, Classical.choice and Quot.sound. Lean accepted and Lean4Lean checked 34,981 declarations. [Full output](../logs/f1-a0bfb55.log). A separate clean worktree repeat for manuscript validation is queued at `9b2858b`. F1 alone leaves tensorization, cost, asymptotic and sample-size questions open.
