# Reliable discrimination, strong converse behaviour and finite sample complexity

[Shared board](BOARD.md) · [Frozen Lean statement](../Statement.lean#L120-L129) · [Original formulation](../README.md)

## Research question

As the sample size and the number of hypotheses grow, when does the optimal probability of incorrect identification tend to zero, and when does it tend to one? Can we determine from the individual sampling laws how many observations suffice for reliable identification and when error is nearly certain?

Answer both questions in full generality for each of the following regimes, for every $\gamma>0$.

| Growth | Number of hypotheses |
| --- | --- |
| Exponential | $M_n=\lceil\exp(n\gamma)\rceil$ |
| Linear | $M_n=\lceil n\gamma\rceil$ |

In the linear regime consider the integers $n$ for which $M_n\geq 2$. The normalised quantity $\log M_n/n$ tends to zero for every linear growth rate. A criterion that loses the dependence on $\gamma$ for this reason cannot settle the linear regime.

## Fixed formulation

Use `MinimaxTesting.Experiment` and `Experiment.minimaxRisk` from [Statement.lean](../Statement.lean). For each $n\geq1$ and $M\geq2$, the unknown label $c\in C_M$ is deterministic. Under $H_c$ the observations have law $R_c^{\otimes n}$. A single measurable randomised decision kernel selects exactly one label. The target is

$$e_n^\star=\inf_{K_{\widehat c\mid X^n}}\max_{c\in C_M}\sum_{c'\in C_M\setminus\{c\}}\mathbb E_{R_c^{\otimes n}}\!\left[K_{\widehat c\mid X^n}(c'\mid X^n)\right].$$

Allow arbitrary measurable spaces and arbitrary sampling laws, including coincident and mutually singular laws. Do not assume a prior, symmetry, separation, nesting, regularity or monotonicity. State how the family is indexed as $n$ and $M$ vary and what is held fixed when comparing different $\gamma$. Do not silently restrict the sequences of experiments. Keep the investigation general. No model studies or plots.

## 1. Tensorise the full mixture converse tightly

Use the [entire optimised expression](../Statement.lean#L85-L118) as the benchmark. The same $Q_n=\sum_{c\in C_M}w_cR_c^{\otimes n}$ serves all labels. The order $\lambda>1$ and the divergence direction are optimised separately for each label. Include all probability vectors, including zero weights, and handle infinite divergences.

Seek an exact tensorisation or a provably tight comparison using any mathematical method. Start constructive work and the [independent impossibility investigation](#independent-investigation-of-impossibility) in parallel once research is authorised.

### Four tests of tightness

First prove that the proposed expression is a valid lower bound in $[0,1]$. Compare it directly with the full optimised mixture converse. Quantify any loss from changing the mixtures, orders or directions. For each test distinguish what the original mixture achieves relative to $e_n^\star$ from what is lost in tensorising it. Call a tensorisation fully tight only if all four tests hold in the stated generality. Record partial results separately.

1. **Finite sample accuracy.** For every admissible experiment, $n\geq1$ and $M\geq2$, establish the full guarantee $1-\sqrt{1-e_n^\star}\leq\text{tensorised converse}\leq e_n^\star$. If it fails, determine the strongest uniform comparison available.
2. **Error exponent.** Compare $-\frac{1}{n}\log(\text{tensorised converse})$ with $-\frac{1}{n}\log e_n^\star$. Establish whether the exponential decay rate of the probability of incorrect identification is preserved.
3. **Success exponent.** Compare $-\frac{1}{n}\log(1-\text{tensorised converse})$ with $-\frac{1}{n}\log(1-e_n^\star)$. Establish whether the exponential decay rate of the probability of correct identification is preserved.
4. **Both critical growth rates.** Under each growth law, prove that the tensorised converse tends to zero exactly for the rates $\gamma$ where $e_n^\star\to0$, and tends to one exactly for the rates where $e_n^\star\to1$. Compare the two sets of rates separately, including membership of their boundaries. Identify the critical rates when they exist. This test still applies when a set is empty or has no single threshold.

Apply tests 2 and 3 to both growth laws for every $\gamma>0$. Require equality of the respective lower limits and upper limits, using $-\log 0=+\infty$. This covers zero exponents, exact zero probabilities and sequences without a limiting exponent. Test 4 also covers convergence slower than exponential decay.

Track the implications between the tests. Under test 1, use $1-\sqrt{1-e_n^\star}\geq e_n^\star/2$ to check the error exponent and the two sides of the full comparison to check both sets of rates. For test 3, the same guarantee gives only

$$1-e_n^\star\leq 1-\text{tensorised converse}\leq\sqrt{1-e_n^\star}.$$

This leaves room for a factor of two in the success exponent. Investigate that gap for the full mixture itself before attributing it to tensorisation. The supplied manuscript gives a mathematical argument for the mixture guarantee. `MinimaxTesting.MixtureTheorem` remains an unproved Lean proposition. Record and discharge any dependence on it before counting a result as proved.

### Computational usefulness

Express the bound through quantities evaluated on individual observations. Show exactly how $n$ enters and how the information from the $M$ laws is combined. Exclude hidden computations of $e_n^\star$, integrals over $\mathcal X^n$ and equivalent evaluations of the original product mixture.

* **Analytical size.** The target is a formula whose number of terms, individual observation integrals, free parameters and constraints is bounded independently of $n$ for fixed $M$ and grows at most polynomially in $M$. Include auxiliary functions, the dimension of every optimisation and all terms represented by compact sums or recursions. State the actual growth in $n$ and $M$ for every alternative, even when it misses this target.
* **Evaluation cost.** Specify what access to the laws is assumed. For arbitrary measures, separate the number of calls to individual observation integrals from the cost of computing them. Include preparation, optimisation, arithmetic precision and memory. The practical target is polynomial work in $n$ and $M$ at stated precision. Show how much precision the four tests need. A fixed absolute tolerance may hide a vanishing probability.
* **Scaling.** Substitute both growth laws into the cost estimates. A term $M^k$ for fixed $k>0$ grows exponentially in $n$ in one regime and polynomially in the other. Identify any use of extra structure to reduce that cost. Report mathematical tightness and computational feasibility separately.

### Independent investigation of impossibility

Assign separate agents to constructive work and to challenging the possibility of a fully tight tensorisation. The latter must investigate the general question independently of the particular constructions tried. A further agent audits each proposed proof or disproof.

1. **Specify the scope.** State which information about each law is available, which operations or queries are allowed and which of the four tests is at issue. Distinguish a failure of one inequality, insufficient information and prohibitive computational cost.
2. **Prove the obstruction.** Quantify over every method in the stated class. One possible route is to find admissible experiments indistinguishable from the retained information that require incompatible answers. For finite accuracy show that no common bound can meet the required inequalities. For an asymptotic claim establish the incompatibility along sequences under the relevant growth law. A computational lower bound requires its own cost model and proof.
3. **Identify the lost information.** Prove which distinction any successful method must recover. Investigate what additional information suffices to restore each failed property. State necessity and sufficiency separately and justify any claim of minimality. If recovery remains open, identify the precise gap.
4. **Respect the quantifiers.** A restriction to particular summaries or a cost budget limits the conclusion accordingly. Failed searches and unsuccessful optimisations establish no impossibility theorem. Apply the same independent audit, Lean checks and kernel replay to negative results.

## 2. Characterise reliable discrimination and the strong converse

For each growth regime, establish necessary and sufficient conditions on the individual sampling laws and $\gamma$ for each limit separately.

* **Reliable discrimination.** When does $\lim_{n\to\infty}e_n^\star=0$?
* **Strong converse.** When does $\lim_{n\to\infty}e_n^\star=1$?

For each limit, determine the set of rates $\gamma$ for which it holds and whether that set is an interval. If critical rates exist, identify them, determine whether they coincide and analyse the boundary cases. Characterise intermediate behaviour and possible failure of convergence. Failure of a sufficient condition for one limit does not establish the other. Do not presume a KL or Rényi radius gives the transition.

If a universal conclusion fails, state the strongest general conclusion that survives the [impossibility investigation](#independent-investigation-of-impossibility).

## 3. Derive finite sample complexity

For every $\varepsilon\in(0,1)$ give explicit necessary and sufficient sample size conditions for each of

$$e_n^\star\leq\varepsilon,\qquad e_n^\star\geq1-\varepsilon.$$

Keep $n$ and $M$ explicit before substituting each growth law. Distinguish necessary conditions from sufficient ones and quantify their separation. A converse alone generally gives only a necessary condition for reliability. Justify sufficiency by a proved accuracy comparison or achievability result. The tolerance enters only when asking for a sample size. When a tensorised lower bound retains the benchmark above, invert both sides of the comparison to obtain necessary and sufficient tests separately.

Derive finite guarantees from finite inequalities. If the experiments change with $n$, describe the sets of admissible sample sizes. Distinguish the first qualifying $n$ from a guarantee for every larger $n$. Report empty sets and boundary cases explicitly.

## Persistence and completion

Pursue every identified viable research avenue until the corresponding question is settled. Judge even a simple answer against the full brief. A correct but weak bound, an implicit reformulation, one direction of an equivalence, a restricted impossibility result or verification of the starting theorem alone leaves the main question open. Keep the original requirements throughout.

* **After each partial result**, identify precisely which tests, regimes or sample size implications remain unresolved. Continue work on those gaps. For example, if a bound preserves the error exponent but loses the success exponent, locate the loss and investigate whether it can be removed.
* **After a failed approach**, record the first obstruction and its scope. Retain useful lemmas, identify which other methods share that obstruction and pursue an independent route. Revisit a discarded approach when new evidence changes the reason for abandoning it. Changing notation alone does not count as a new approach.
* **When no promising approach remains**, have an independent agent review the failures, search the literature for missed methods and challenge any assumption shared by the attempts. Add new avenues to the [board](BOARD.md#research-avenues) and pursue them. There is no fixed quota of attempts. Exhausting the current list alone never establishes impossibility.

### Conditions for a final result

The coordinator may close the research question only after independent audit, the [required verification](#research-procedure) and a documented decision for each outstanding avenue. A final answer must establish one of the following.

1. **A constructive resolution.** A theorem or collection of theorems meets the full requirements in this brief. Map the proofs to the four tightness tests, computational requirements, both limits under both growth laws and finite sample complexity.
2. **An impossibility theorem.** Prove that the requested guarantees cannot hold jointly under the stated generality and permitted resources. Identify the incompatible requirements, the information lost or resources required, and what would be necessary for recovery. An obstruction limited to one method, summary or smaller class closes only that avenue. Continue investigating all unaffected objectives.

A verified result may settle several avenues at once. Cite the precise argument that covers each one. Before closure, an independent reviewer must check the scope against the original brief and identify any overlooked route or unresolved requirement. If neither outcome has been verified, report the question as open. If a run must end, preserve the evidence, unresolved steps and next concrete attempt in the [handover](BOARD.md#handover).

## Research procedure

1. **Attempt.** Claim work on the [board](BOARD.md) before starting. Record every attempt, including failed approaches. Label each mathematical claim `proved`, `sketch`, `heuristic` or `conjectural`. Record the exact step at which an approach fails.
2. **Audit.** A different agent independently derives the argument, checks the quantifiers, challenges each inequality and tries to disprove the claim. Reproduce computational evidence with independent code. Compare with primary literature using precise theorem or equation references. Distinguish an exact prior result, a consequence and a potentially new statement.
3. **Verify.** A proof or disproof earns `proved` only after Lean checks the exact statement, the transitive axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`, and an independently implemented kernel replays the exported proof and dependencies. Record the declaration, revision, versions, commands and logs. Reject proof placeholders, additional axioms and unproved premises disguised as inputs. Check the declaration itself against the intended mathematics.
4. **Write.** Draft only from verified results or explicitly certified numerical computations. Map every theorem to its Lean declaration and revision. For numerical claims supply the computation, rigorous error bounds and independent verification. Numerical evidence cannot establish a universal theorem.
5. **Validate.** A fresh context referee agent reviews each preprint against the frozen problem, proofs and sources. A coordinating agent independently reruns the Lean checks, axiom audit and kernel replay from the recorded revision. Log objections, corrections and the final verdict. Recheck every affected result after a correction.
