# Tensorise the converse condition of Theorem 4 only

[Shared board](BOARD.md) · [Frozen Lean statement](../../Statement/Theorem4/Target.lean) · [Verification](../../README.md#verification) · [Attempt template](attempts/TEMPLATE.md)

**Posed for inspection. Research has not started.** The only question is whether the probability in Theorem 4(i) admits a tractable calculation from individual observations that retains every lower bound on the limiting error given by that condition.

## 1. Pose

### In plain language

One fixed but unknown hypothesis generates the observations. Under each possible hypothesis, how often does the evidence against a common comparison law fall at or below the specified threshold? Calculate a lower bound for that probability using integrals over one observation at a time. The bound must be accurate enough that whenever the original condition guarantees a limiting error of at least a given level, the new condition guarantees at least that same level.

### The exact condition

Use the [original experiment, decision kernel and minimax error](../../Statement.lean#L28-L75). On an arbitrary measurable space, prescribe the sampling laws $R_c$ once. The sets $C_M$ contain $M$ distinct indices. They need not be nested, and the sampling laws need not be distinct. Under $H_c$ the sample law is $R_c^{\otimes n}$. There is no prior. Set $M_n=\lceil e^{n\gamma}\rceil$ with $\gamma>0$.

The following is the converse from the supplied intermediate regime manuscript, Theorem 4(i). For every $\varepsilon\in(0,1)$,

$$
\liminf_{n\to\infty}\sup_Q\min_{c\in C_{M_n}}
\mathbb E_{R_c^{\otimes n}}\!\left[
\mathbf 1\!\left\{\frac1n\sum_{i=1}^n\log\frac{r_c(X_i)}{q(X_i)}
\leq\gamma-\frac{\log n}{n}\right\}\right]
\geq\varepsilon
\quad\Longrightarrow\quad
\liminf_{n\to\infty} e_n^\star\geq\varepsilon.
$$

**Tensorise only the expectation in this display.** Use the same prescription for every pair $R_c,Q$. The supremum ranges over all probability measures on the observation space. It is taken afresh at each $n$, with one common $Q$ for all $c$. Keep the supremum outside the minimum and inside the lower limit. No attainment is assumed. The target leaves this optimisation explicit. Computing a global optimiser over arbitrary measures is outside this assignment.

The inequality includes equality. Under $R_c$, a positive numerator and zero denominator give $+\infty$ and exclude the sample. Zero numerators occur only on a null set under the true law. No domination by $Q$, finite divergence, regularity, moments, variance, alphabet restriction or continuity of the distribution is assumed.

### What is known

* **Supplied manuscript.** Lemma 2 uses the normalisation of a single decision kernel. With threshold $n\gamma-\log n$, the finite converse subtracts $e^{n\gamma}/(nM_n)\leq1/n$ from the optimised probability. This is the reference argument. It still involves a sample of size $n$.
* **Earlier [minimax work](../manuscripts/fourier.md).** A transform of the joint likelihoods gives a separate comparison to the minimax error. Its accuracy does not establish a bound for this particular probability.
* **Earlier [mixture work](../direct/manuscripts/analytical-tensorisation.md).** Fourier inversion separates the observations analytically for a different functional. Its size estimate leaves numerical evaluation open. The scalar log likelihood ratio here has a discontinuous threshold. An inversion formula by itself gives no finite error or work guarantee.

These are starting references. None counts as a verified solution of the present question. The earlier boards are archives.

### What would settle it

The immutable [target](../../Statement/Theorem4/Target.lean) is `MinimaxTesting.Theorem4.Target`. All four requirements apply to the **same** procedure.

| Lean clause | Required meaning |
| --- | --- |
| `Pointwise` | For every $n\geq1$, $\gamma>0$ and pair $R_c,Q$, return a number between zero and the exact displayed expectation, inclusive. Equality is welcome. |
| `FiniteConverse` | After the original common optimisation, the returned bound minus $1/n$ is at most $e_n^\star$. |
| `Preserves` | If the original lower limit is at least $\varepsilon$, so is the tensorised lower limit. The latter must imply $\liminf e_n^\star\geq\varepsilon$. Prove both implications for every fixed family and every $\varepsilon\in(0,1)$. |
| `QueryBudget` | For each fixed $\gamma$, the worst case number of individual observation integrals per pair grows at most polynomially in $n$, uniformly over the laws. |

The positive result must exhibit the actual procedure. Prove an explicit error estimate and carry it through the optimisation and lower limit. Pointwise convergence for a fixed pair alone does not cover varying $c$ and $Q$. No predetermined convergence speed or normal approximation is required.

### Permitted input and cost

The reference alone may use the product law. The procedure receives $n,\gamma$ and replies to a finite sequence of possibly adaptive integrals. Each reply integrates a measurable nonnegative function of the two densities at the **same single observation** against $R_c+Q$. This finite measure dominates the pair and leaves the likelihood ratio unchanged. Integrals of signed or complex functions can be split into nonnegative parts when justified. The procedure never receives a sample, a joint law, the answer, the risk or a prior. Its queries may use any mathematical method compatible with this input.

**A query count alone cannot close the task.** Lean's `Plan` models exact replies and arbitrary response functions. A positive submission must additionally give a Lean checked implementation and tractability argument for that same procedure. Account for constructing the queries, evaluating the integrands, arithmetic, storage, accuracy, the cost of individual observation integrals and any dependence on $\gamma$ or conditioning. State the required access to the laws explicitly. Prove how errors in the replies affect the returned lower bound. Separate the cost per pair from the $M_n$ evaluations at a fixed $Q$. Give polynomial work and storage bounds in $n$ per pair at stated precision, accounting separately for the cost of supplying the individual integrals. No free infinite precision, unevaluated limits, hidden sample enumeration, or encoding of the answer in a real constant or query is acceptable.

A negative verdict requires the literal negation of the same frozen target. Identify the scope of the input and cost model. Failure of one technique, one class of queries, or exact equality alone cannot settle it. No claim of impossibility beyond the verified model is permitted.

### Scope boundary

No achievability, alternative converses, mixture tensorisation, new minimax characterisations, other growth laws or separate applications. No change to the event or to its treatment of atoms. The positive and negative investigations are two directions of **one question**. A proposal is in scope only if it proves or tests a step required for that question.

## 2. Attempt

Only after explicit authorisation, use the [board](BOARD.md) to claim work before starting. Commit the claim and its [record](attempts/TEMPLATE.md) together. Keep every calculation, revision, failed method and dead end with its first obstruction. Each mathematical claim carries exactly one of `proved`, `sketch`, `heuristic` or `conjectural`. Preserve superseded claims with their disposition. The initial independent reviewer checks the frozen statement against the supplied condition before evaluating a proposed solution.

## 3. Audit

A different agent independently derives each argument, searches for counterexamples, checks the literature against primary sources with precise locations and repeats every computational check using independent code. Check equality at the threshold, zeros, singular and coincident laws, changing optimisers, hidden costs and all quantifiers. Link objections and their resolution to claim IDs. No self audit.

## 4. Verify

Follow the [verification commands](../../README.md#verification). A proof or disproof counts only after the exact type check, transitive axiom audit, Lean kernel check and independent Lean4Lean replay on the same export. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. No placeholders, new axioms, extra hypotheses or circular inputs. Record the revision, tools, commands, exported digest, output and exit codes. Verify supporting theorems individually, including any claimed error and cost bounds. Only then may an independently audited claim be labelled `proved`.

## 5. Write

Draft only from verified results or explicitly certified numerical computation. Map every theorem, lemma, proposition and corollary to its exact Lean declaration, revision and verification records. Numerical claims require identified code, inputs, rigorous error bounds and an independent reproduction. Numerical evidence cannot prove the universal assertion.

## 6. Validate

A fresh context referee who took no part in the work reviews each preprint against the frozen question, proofs and sources. The coordinator independently repeats every cited Lean check, axiom audit and kernel replay in a clean checkout of the recorded revision. Record the review and rerun affected checks after corrections.

## Persistence and closure

Once authorised, exhaust every viable route on this question. An easy weak bound or an unsuccessful search is no reason to stop. Record the first failed step, the precise extent of the failure and what remains possible. Before closure a fresh reviewer must challenge the claimed coverage and check for overlooked methods. Follow up any viable objections. An interruption leaves the problem open with a precise handover. Only a verified construction meeting the accuracy and evaluation requirements or a verified disproof of the frozen target, followed by validation, permits closure. Stop there.
