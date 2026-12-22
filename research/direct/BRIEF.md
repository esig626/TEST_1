# Can the full Rényi mixture converse be tensorised tightly?

[Shared board](BOARD.md) · [Frozen definition](../../Statement.lean#L87-L118) · [Attempt record](attempts/TEMPLATE.md) · [Verification commands](../../README.md#verification)

**One question.** Can the original mixture bound be computed from quantities associated with individual observations without a material loss of accuracy? Establish a theorem or disprove the existence of such a construction under the same requirements. Both investigations concern this one question.

## The mathematical object

Use every `MinimaxTesting.Experiment` on any measurable space, for every $n\geq1$ and $M\geq2$. Under $H_c$ the observations have law $R_c^{\otimes n}$. The laws may vary with $n$ and $M$, coincide, have zeros or be mutually singular. No prior is prescribed.

For $w_c\geq0$ with $\sum_{c\in C_M}w_c=1$, use exactly

$$Q_n=\sum_{c\in C_M}w_cR_c^{\otimes n}.$$

The weights are common to all hypotheses and the entire sample. Mixing the laws separately at each observation changes the question.

By **original bound** we mean the infimum of $\varepsilon\in(0,1]$ satisfying

$$\sup_w\sum_{c\in C_M}\sup_{\lambda>1}\max\left\{\begin{aligned}&(1-\varepsilon)^{\frac{\lambda}{\lambda-1}}\exp\left(-D_\lambda(R_c^{\otimes n}\Vert Q_n)\right),\\&1-\varepsilon^{\frac{\lambda-1}{\lambda}}\exp\left(\frac{\lambda-1}{\lambda}D_\lambda(Q_n\Vert R_c^{\otimes n})\right)\end{aligned}\right\}\leq1.$$

The reference is [`Experiment.mixtureConverse`](../../Statement.lean#L112-L118). Keep the entire simplex, including zero weights. Each hypothesis has its own choice of order and direction. An infinite forward divergence contributes zero and an infinite reverse divergence contributes $-\infty$ inside the maximum. The infimum can equal zero. Do not assume attainment, exchange extrema or restrict orders without proof.

## What a direct solution must show

Start with the mixture, its two Rényi integrals or the full feasibility constraint above. Prove the link from those expressions to the proposed calculation from individual observations. Identify where the product over observations separates and how the common mixture survives. Any mathematics, including Fourier analysis, is admissible for this purpose.

An exact identity for the full constraint suffices for the mathematical part. An equivalent direct reformulation may work after optimisation if its equivalence with the frozen definition is proved. For an approximation, justify the direction of every inequality, propagate the loss through the two branches and all optimisations, and control the resulting infimum. For example, lowering the left side enlarges the feasible set and can lower the infimum. That observation alone gives no control of the size of the loss.

Do not pursue a replacement bound. An estimate derived from the dual minimax formula, a Bayesian power norm, a radius or another converse and then compared with the mixture through $e_n^\star$ is outside this programme. Matching limiting regimes alone, tensorising one branch alone or fixing an order does not resolve it. An intermediate identity for a restricted case counts as progress only towards the full formula.

## Tightness

Seek equality with the original bound for every experiment. If an approximation is needed, the quantitative target for this branch is the following. For every requested $0<\delta<1$, prove uniformly in the experiment, $n$ and $M$ that

$$0\leq\text{original bound}-\text{tensorised bound}\leq\delta\min\{\text{original bound},\,1-\text{original bound}\}.$$

This measures loss against the original mixture itself even when either probability is very small. At an endpoint the two values must agree. The computation cannot take the unknown original value, a hidden estimate of it or the minimax risk as an input. Account for how the requested accuracy is achieved.

Record any weaker bound with its exact loss as partial progress. A fixed absolute tolerance, an uncontrolled limit or preservation of exponents alone cannot close the question. Check explicitly that the loss preserves the mixture’s limits at zero and one and both error and success exponents for $M_n=\lceil e^{n\gamma}\rceil$ and $M_n=\lceil n\gamma\rceil$ for every $\gamma>0$ with $M_n\geq2$. Include lower and upper limits, using $-\log 0=+\infty$. The benchmark remains the original mixture, including any loss it already incurs relative to $e_n^\star$.

## Admissible computations

Use integrals or other explicitly specified quantities of one observation under the individual laws. Joint information about the laws at the same observation is admissible. Show how $n$ enters. Exclude integration or summation over the sample space $\mathcal X^n$, enumeration of sample strings, or an equivalent computation hidden in an auxiliary function, input, limit or optimisation.

For fixed precision require analytical size independent of $n$ at fixed $M$ and at most polynomial in $M$. Count integrals, terms, optimisation variables, dimensions and constraints, including any concealed in notation. Give the cost of evaluation, accounting separately for access to the individual laws, arithmetic precision, memory and optimisation. Assess polynomial work in $n$ and $M$ at stated precision and disclose dependence on $\delta$. A compact expression alone does not prove efficient evaluation. Distinguish an analytical identity from an implementation claim.

At the outset record exactly what an admissible input can return, allowable operations, cost, precision and quantifiers. Both teams must use the same model. An independent reviewer checks that it permits the full class described here. Record the formal target at a fixed revision before judging either side. A theorem about a smaller class leaves the main question open. Do not obtain an impossibility result by restricting that class to convenient statistics or one algorithm. Keep any restrictions visible in the Lean type and report their effect on scope.

## Research procedure

1. **Attempt.** Agents claim work on the [shared board](BOARD.md) before beginning. The coordinator publishes each claim together with a unique [attempt record](attempts/TEMPLATE.md). Record the exact target, dependencies, argument, first loss, all revisions and every dead end. Label every mathematical claim `proved`, `sketch`, `heuristic` or `conjectural`. Keep disconfirmed claims in the historical record with their outcome.
2. **Audit.** Other agents independently derive each argument and try to falsify it. Check the order of optimisation, direction of inequalities, endpoint cases, dependence on $n,M,\delta$ and any hidden work. Reproduce computational certificates using independently written code. Check primary literature with exact theorem or equation references. Record objections and resolutions by claim ID. Where a step has no computational evidence, say so.
3. **Verify.** State the exact construction or its negation in Lean 4 against `Experiment.mixtureConverse`. Compare the type, quantifiers, admissibility conditions and dependencies with the intended claim. Follow the [repository commands](../../README.md#verification). Require Lean's kernel, a transitive axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and independent Lean4Lean replay on the same exported proof and dependencies. Reject placeholders, extra premises, assumed decomposition or cost properties, and vacuous definitions. A declaration check of the frozen starting theorem does not verify the new claim. Reserve `proved` for audited proofs or disproofs passing all checks. Save commands, exact revision, tool versions, outputs and exit codes.
4. **Write.** Draft manuscripts only from verified results or explicitly certified numerical computations. Map every theorem, lemma, proposition and corollary to its exact Lean declaration, revision and verification logs. For numerical statements supply code, inputs, rigorous error bounds and independent reproduction. Computations alone cannot settle this universal question.
5. **Validate.** Assign a fresh context referee with no role in deriving the result to review each preprint against the problem, sources and proofs. The coordinator reruns all cited Lean checks, axiom audits and independent kernel replays from a clean checkout of the recorded revision. Record objections and final decisions. Repeat affected checks and reviews after corrections.

## Persistence and closure

**Do not stop at the first easy answer.** Pursue every viable avenue for the direct problem until it is resolved or ruled out. After each failure, record the first obstruction, identify which approaches it actually excludes and continue the surviving work without waiting for a new prompt. An easy formula that merely bounds the mixture, a counterexample to one proposal or the failure of a proof search leaves the problem open.

Keep a live list of avenues on the board. When it appears exhausted, a fresh independent agent must examine the failed attempts, challenge shared assumptions, search the literature for overlooked methods and propose any missing routes. Add and pursue those routes. There is no fixed attempt quota. Before closure, account for every avenue with evidence of failure, a precise reason it is inapplicable, or a verified result that settles it. A verified general result can settle multiple avenues at once.

Only two outcomes permit closure after all five stages and the independent scope review.

* **Construction.** A verified theorem gives direct tensorisation meeting the mathematical and computational requirements above, exactly or at the stated accuracy.
* **Impossibility.** A verified theorem excludes every admissible construction meeting those same requirements, including the permitted approximation. Specify the incompatible requirements and the information or resources required to overcome the obstruction. Failure of exact equality alone leaves the approximation question open.

Without one of these results, the status remains **open**, even if all currently known methods fail. If interrupted, publish the last revision, unresolved claims, surviving avenues and next concrete step in the [handover](BOARD.md#handover). Resume there. Time limits and exhaustion are never mathematical evidence.
