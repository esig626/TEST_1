# The Rényi mixture converse for minimax hypothesis testing

**Open task in Lean 4** · Prove [`MinimaxTesting.MixtureTheorem`](Statement.lean#L122-L129) as stated. The supplied manuscript contains a mathematical proof. This repository freezes the proposition for formal verification.

## The problem in plain language

One of $M$ known laws generates $n$ independent observations. We must select one label. We may randomise, but we must use the same decision rule whichever label is true. How small can we make the largest error probability across all labels?

The theorem asks us to compare every possible law of the sample with one common mixture. Each label may use whichever Rényi order and direction give the stronger constraint. Prove that the resulting lower bound captures at least half of the optimal worst case error, for every sample size and every number of labels.

## What the statement requires

Let $n\geq 1$ and $M\geq 2$. The $R_c$ are arbitrary probability measures on a common measurable space. The true $c\in C_M$ is fixed and unknown. There is no prior. The laws may coincide or be mutually singular. The infimum ranges over all measurable randomised decision rules with nonnegative coordinates summing to one at every sample.

$$e_n^\star=\inf_{K_{\widehat c\mid X^n}}\max_{c\in C_M}\sum_{c'\ne c}\mathbb E_{R_c^{\otimes n}}\!\left[K_{\widehat c\mid X^n}(c'\mid X^n)\right].$$

**1. Dual minimax representation.** For every probability measure $\mu$ dominating all $R_c$, write $r_c^{(n)}(x^n)=\prod_{i=1}^n\frac{dR_c}{d\mu}(x_i)$. In every optimisation below, $w_c\geq 0$ and $\sum_{c\in C_M}w_c=1$. Prove that the minimum is attained and

$$e_n^\star=1-\min_w\int_{\mathcal X^n}\max_{c\in C_M}\left\{w_c r_c^{(n)}(x^n)\right\}\,d\mu^{\otimes n}(x^n).$$

**2. Mixture converse.** Use $Q_n=\sum_{c\in C_M}w_c R_c^{\otimes n}$. The mixture bound is the infimum of all $\varepsilon\in(0,1]$ satisfying

$$\sup_w\sum_{c\in C_M}\sup_{\lambda>1}\max\left\{\begin{aligned}&(1-\varepsilon)^{\frac{\lambda}{\lambda-1}}\exp\left(-D_\lambda(R_c^{\otimes n}\Vert Q_n)\right),\\&1-\varepsilon^{\frac{\lambda-1}{\lambda}}\exp\left(\frac{\lambda-1}{\lambda}D_\lambda(Q_n\Vert R_c^{\otimes n})\right)\end{aligned}\right\}\leq 1.$$

Prove that $e_n^\star$ is at least this infimum. One $w$ serves the entire sum. It need not minimise the integral in part 1. If the forward divergence is infinite, its term is zero. If the reverse divergence is infinite, its term is $-\infty$. The infimum can be zero.

**3. Accuracy.** Prove both inequalities

$$\text{mixture bound}\ \geq\ 1-\sqrt{1-e_n^\star}\ \geq\ \frac{e_n^\star}{2}.$$

## What is known

* The dual formula follows from Sion's minimax theorem applied to the simplex and the attainable vectors of correct identification probabilities. For fixed weights, a measurable rule can select the first maximiser in a fixed ordering.
* [Polyanskiy and Verdú, equations (34) and (35)](https://arxiv.org/pdf/1309.0141) compare each decision with a binary test against a common auxiliary law and sum the resulting inequalities. [Bruno, Vandenbroucque and Esposito, Theorem 1](https://arxiv.org/pdf/2601.09550) give the two binary Rényi bounds under mutual absolute continuity. Here each finite direction can be handled separately by Hölder's inequality.
* The manuscript proves the accuracy claim using a minimising vector from part 1. With its mixture, Hölder's inequality and a bound on the largest normalised weighted likelihood give $(1-\varepsilon)^\lambda\leq(1-e_n^\star)^{\min\{\lambda-1,1\}}$ for every admissible $\varepsilon$ and every $\lambda>1$. Optimising yields part 3. The Lean proof remains open.

## Frozen statement

[Statement.lean](Statement.lean) contains the [experiment and decision rule](Statement.lean#L28-L75), [weighted integral and mixture](Statement.lean#L77-L91), [Rényi divergence and both contributions](Statement.lean#L93-L110), [infimum](Statement.lean#L112-L118) and [complete proposition](Statement.lean#L120-L129). `Fin M` labels the hypotheses. `Measure.pi` forms the sample law. The divergence and the two contributions use extended real values.

The original commit containing [FROZEN.sha256](FROZEN.sha256) fixes the statement, Lean version, Lake configuration and exact dependencies. Later proofs must import `Statement` and prove `MinimaxTesting.MixtureTheorem` at arbitrary universe level in a separate file. Any change to a frozen file defines a different problem. The original commit remains the reference.

To check the frozen files and build the statement with Lean 4 and Mathlib, run

```sh
shasum -a 256 -c FROZEN.sha256
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp Mathlib.MeasureTheory.Constructions.Pi Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym Mathlib.MeasureTheory.Measure.ProbabilityMeasure
lake build
lake env leanchecker Statement
```

These checks verify the definitions and the type of the proposition. A successful build alone does not prove it.
