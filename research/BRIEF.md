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

Seek an exact tensorisation or a provably tight comparison. Use any mathematical method. Give an expression in terms of the individual observation laws with explicit dependence on $n$ and $M$. Identify every input, integral and optimisation, and how their number and dimension grow. Leaving a product space integral, the unknown risk or an equivalent computation of the original mixture inside an input does not resolve this task.

Compare every candidate directly with the full mixture converse. Quantify any loss uniformly as $n$ and $M$ vary. Aim to retain the finite sample accuracy of the frozen theorem

$$1-\sqrt{1-e_n^\star}\ \leq\ \text{tensorised converse}\ \leq\ e_n^\star.$$

If a different accuracy guarantee emerges, quantify precisely what it preserves and what is lost. Verify separately what happens as $e_n^\star$ tends to zero and as it tends to one. A constant fraction of the error alone can stay bounded away from one even when the error tends to one. Prove any claimed rate of decay of $e_n^\star$ or $1-e_n^\star$ separately. If a derivation uses a fixed order, a subset of mixtures or a single divergence direction, prove what survives relative to the full optimisation. Record any weaker bound that misses the transition as partial progress.

The supplied manuscript gives a mathematical argument for the mixture guarantee. `MinimaxTesting.MixtureTheorem` is currently a Lean proposition with no proof. During exploration record any dependence on it. Discharge that dependence before counting a result as proved.

## 2. Characterise reliable discrimination and the strong converse

For each growth regime, establish necessary and sufficient conditions on the individual sampling laws and $\gamma$ for each limit separately.

* **Reliable discrimination.** When does $\lim_{n\to\infty}e_n^\star=0$?
* **Strong converse.** When does $\lim_{n\to\infty}e_n^\star=1$?

For each limit, determine the set of rates $\gamma$ for which it holds and whether that set is an interval. If critical rates exist, identify them, determine whether they coincide and analyse the boundary cases. Characterise intermediate behaviour and possible failure of convergence. Failure of a sufficient condition for one limit does not establish the other. Do not presume a KL or Rényi radius gives the transition.

If a requested universal conclusion is impossible, prove the precise obstruction and state the strongest general conclusion that survives. Distinguish failure of a particular inequality from impossibility for a specified class of information measures or for the unrestricted problem.

## 3. Derive finite sample complexity

For every $\varepsilon\in(0,1)$ give explicit necessary and sufficient sample size conditions for each of

$$e_n^\star\leq\varepsilon,\qquad e_n^\star\geq1-\varepsilon.$$

Keep $n$ and $M$ explicit before substituting each growth law. Distinguish necessary conditions from sufficient ones and quantify their separation. A converse alone generally gives only a necessary condition for reliability. Justify sufficiency by a proved accuracy comparison or achievability result. The tolerance enters only when asking for a sample size. When a tensorised lower bound retains the benchmark above, invert both sides of the comparison to obtain necessary and sufficient tests separately.

Derive finite guarantees from finite inequalities. If the experiments change with $n$, describe the sets of admissible sample sizes. Distinguish the first qualifying $n$ from a guarantee for every larger $n$. Report empty sets and boundary cases explicitly.

## Research procedure

1. **Attempt.** Claim work on the [board](BOARD.md) before starting. Record every attempt, including failed approaches. Label each mathematical claim `proved`, `sketch`, `heuristic` or `conjectural`. Record the exact step at which an approach fails.
2. **Audit.** A different agent independently derives the argument, checks the quantifiers, challenges each inequality and tries to disprove the claim. Reproduce computational evidence with independent code. Compare with primary literature using precise theorem or equation references. Distinguish an exact prior result, a consequence and a potentially new statement.
3. **Verify.** A proof or disproof earns `proved` only after Lean checks the exact statement, the transitive axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`, and an independently implemented kernel replays the exported proof and dependencies. Record the declaration, revision, versions, commands and logs. Reject proof placeholders, additional axioms and unproved premises disguised as inputs. Check the declaration itself against the intended mathematics.
4. **Write.** Draft only from verified results or explicitly certified numerical computations. Map every theorem to its Lean declaration and revision. For numerical claims supply the computation, rigorous error bounds and independent verification. Numerical evidence cannot establish a universal theorem.
5. **Validate.** A fresh context referee agent reviews each preprint against the frozen problem, proofs and sources. A coordinating agent independently reruns the Lean checks, axiom audit and kernel replay from the recorded revision. Log objections, corrections and the final verdict. Recheck every affected result after a correction.
