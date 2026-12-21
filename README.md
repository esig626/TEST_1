# Direct tensorisation of the Rényi mixture converse

[Active research brief](research/direct/BRIEF.md) · [Shared board](research/direct/BOARD.md) · [Attempt record](research/direct/attempts/TEMPLATE.md) · [Agent instructions](AGENTS.md) · [Frozen definition](Statement.lean#L87-L118)

**Open.** Can we evaluate the original optimised Rényi mixture converse using quantities from one observation, exactly or with provably tight control of the loss? Prove this can be done or prove it impossible under the same requirements.

A single set of weights mixes the product laws for the whole sample. The challenge is to separate the observations without losing the effect of those common weights. Comparing a different bound with the optimal error leaves this question open.

The [completion criteria](research/direct/BRIEF.md#persistence-and-closure) require independent scrutiny of every remaining avenue, Lean verification and a separate kernel replay. The [board](research/direct/BOARD.md) records the current state of this programme.

## Plan B and the original formulation

The [previous results](research/RESULTS.md), [verification archive](research/VERIFICATION.md) and [previous board](research/BOARD.md) belong to `research/strong-converse` at `aa8db68`. Its comparison result does not settle the direct problem. The frozen starting theorem already has a [proof](Statement/Formal.lean). The following sections describe that theorem for reference. New work concerns its second part.

## The problem in plain language

One of $M$ known laws generates $n$ independent observations. We must select one label. We may randomise, but we must use the same decision rule whichever label is true. How small can we make the largest error probability across all labels?

The theorem asks us to compare every possible law of the sample with one common mixture. Each label may use whichever Rényi order and direction give the stronger constraint. The starting theorem shows that the resulting lower bound captures at least half of the optimal worst case error, for every sample size and every number of labels.

## What the statement requires

Let $n\geq 1$ and $M\geq 2$. The $R_c$ are arbitrary probability measures on a common measurable space. The true $c\in C_M$ is fixed and unknown. There is no prior. The laws may coincide or be mutually singular. The infimum ranges over all measurable randomised decision rules with nonnegative coordinates summing to one at every sample.

$$e_n^\star=\inf_{K_{\widehat c\mid X^n}}\max_{c\in C_M}\sum_{c'\ne c}\mathbb E_{R_c^{\otimes n}}\!\left[K_{\widehat c\mid X^n}(c'\mid X^n)\right].$$

**1. Dual minimax representation.** For every probability measure $\mu$ dominating all $R_c$, write $r_c^{(n)}(x^n)=\prod_{i=1}^n\frac{dR_c}{d\mu}(x_i)$. In every optimisation below, $w_c\geq 0$ and $\sum_{c\in C_M}w_c=1$. The minimum is attained and

$$e_n^\star=1-\min_w\int_{\mathcal X^n}\max_{c\in C_M}\left\{w_c r_c^{(n)}(x^n)\right\}\,d\mu^{\otimes n}(x^n).$$

**2. Mixture converse.** Use $Q_n=\sum_{c\in C_M}w_c R_c^{\otimes n}$. The mixture bound is the infimum of all $\varepsilon\in(0,1]$ satisfying

$$\sup_w\sum_{c\in C_M}\sup_{\lambda>1}\max\left\{\begin{aligned}&(1-\varepsilon)^{\frac{\lambda}{\lambda-1}}\exp\left(-D_\lambda(R_c^{\otimes n}\Vert Q_n)\right),\\&1-\varepsilon^{\frac{\lambda-1}{\lambda}}\exp\left(\frac{\lambda-1}{\lambda}D_\lambda(Q_n\Vert R_c^{\otimes n})\right)\end{aligned}\right\}\leq 1.$$

$e_n^\star$ is at least this infimum. One $w$ serves the entire sum. It need not minimise the integral in part 1. If the forward divergence is infinite, its term is zero. If the reverse divergence is infinite, its term is $-\infty$. The infimum can be zero.

**3. Accuracy.** The original bound satisfies

$$\text{mixture bound}\ \geq\ 1-\sqrt{1-e_n^\star}\ \geq\ \frac{e_n^\star}{2}.$$

## What is known

* The dual formula follows from Sion's minimax theorem applied to the simplex and the attainable vectors of correct identification probabilities. For fixed weights, a measurable rule can select the first maximiser in a fixed ordering.
* [Polyanskiy and Verdú, equations (34) and (35)](https://arxiv.org/pdf/1309.0141) compare each decision with a binary test against a common auxiliary law and sum the resulting inequalities. [Bruno, Vandenbroucque and Esposito, Theorem 1](https://arxiv.org/pdf/2601.09550) give the two binary Rényi bounds under mutual absolute continuity. Here each finite direction can be handled separately by Hölder's inequality.
* The supplied proof argues for the accuracy claim using a minimising vector from part 1. With its mixture, Hölder's inequality and a bound on the largest normalised weighted likelihood give $(1-\varepsilon)^\lambda\leq(1-e_n^\star)^{\min\{\lambda-1,1\}}$ for every admissible $\varepsilon$ and every $\lambda>1$. Optimising yields part 3. The [F1 record](research/VERIFICATION.md) links the original Lean checks.

## Frozen statement

[Statement.lean](Statement.lean) contains the [experiment and decision rule](Statement.lean#L28-L75), [weighted integral and mixture](Statement.lean#L77-L91), [Rényi divergence and both contributions](Statement.lean#L93-L110), [infimum](Statement.lean#L112-L118) and [complete proposition](Statement.lean#L120-L129). `Fin M` labels the hypotheses. `Measure.pi` forms the sample law. The divergence and the two contributions use extended real values.

The original commit containing [FROZEN.sha256](FROZEN.sha256) fixes the statement, Lean version, Lake configuration and exact dependencies. The existing proof of `MinimaxTesting.MixtureTheorem` covers arbitrary universe levels. Import `Statement` in separate modules for the new problem. Any change to a frozen file defines a different problem. The original commit remains the reference.

## Verification

Use Bash, Git and the Lean toolchain pinned in [lean-toolchain](lean-toolchain). From the repository root run

```sh
bash scripts/verify.sh statement
```

On first use, Lake needs access to the pinned dependencies and the Mathlib cache, or a prepared local copy. This check verifies the frozen files, builds `Statement`, audits the axioms of the proposition and replays its definition and dependencies in Lean and Lean4Lean. **It cannot prove F1.** The [GitHub workflow](.github/workflows/frozen.yml) checks file integrity only.

### Checking a proof

Put a proof in a separate module importing `Statement`. The frozen Lake configuration already supports files under `Statement/`. The default build target covers only the root module. Use `theorem` for each new result, replacing the example names with the actual module and declaration. Mode `f1` only checks the earlier theorem.

```sh
# Example for a future theorem in Statement/Direct/Results.lean
bash scripts/verify.sh theorem Statement.Direct.Results MinimaxTesting.Direct.result

# Original mixture theorem in Statement/Formal.lean
bash scripts/verify.sh f1 Statement.Formal MinimaxTesting.mixtureProof
```

The [script](scripts/verify.sh) builds the named module explicitly. The [audit](scripts/Audit.lean) checks that the declaration originates there and is a theorem. It rejects proof placeholders and any axiom outside `propext`, `Classical.choice` and `Quot.sound` anywhere in the dependencies. Mode `f1` also checks that the type is exactly `MinimaxTesting.MixtureTheorem.{u}` for an arbitrary universe, without extra premises. For other claims the independent auditor compares the theorem type with the mathematical claim.

Both kernels check the same exported declaration and its dependencies. Each run covers only that declaration and what it uses. Check every theorem cited in a manuscript. For a final verdict, rerun on a clean checkout of the recorded revision. Save the command, output and exit status in the [attempt record](research/direct/attempts/TEMPLATE.md). A missing tool, incomplete replay or failed check leaves the claim unverified.
