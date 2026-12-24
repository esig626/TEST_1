# Exact Rényi tensorisation at every real order above one

**Stage 1 · Frozen question.** Can one express the Rényi divergence from a product law to a mixture of product laws exactly, using only powers of integrals for one observation, for every real order greater than one? Find and verify an explicit formula or prove that no formula in the class below can work.

## What is fixed

Let $M\ge2$, $n\ge1$, $c\in\{1,\ldots,M\}$ and $\lambda\in(1,\infty)$ be arbitrary. The $R_j$ are arbitrary probability measures on the same measurable space. For any vector of nonnegative weights summing to one, set

$$
Q_n=\sum_{j=1}^{M}w_jR_j^{\otimes n}.
$$

The target is **exactly** $D_\lambda(R_c^{\otimes n}\Vert Q_n)$. The mixture is in the denominator. The label is fixed over the sample. There is no prior or decision rule. The weights may vanish, including $w_c$. The laws may coincide or be singular. All choices must work, including infinite divergence, on arbitrary measurable spaces. No finite alphabet, bounded likelihood ratio, mutual absolute continuity or integer order assumption is available.

The definition of divergence is fixed independently in [Statement.lean](../../Statement.lean). With $P=R_c^{\otimes n}$, its value is $+\infty$ when $P\not\ll Q_n$. Otherwise it is

$$
\frac{1}{\lambda-1}\log\int \left(\frac{dP}{dQ_n}\right)^\lambda dQ_n,
$$

including the possibility of an infinite integral. This expression specifies the left hand side only.

## What is known

The supplied order two manuscript gives a grouped series. For any common sigma finite dominating measure $\mu$, let $r_j=dR_j/d\mu$ be finite nonnegative measurable versions and $h(x)=\max_j r_j(x)$. The complete group at index $k$ in that manuscript is

$$
\sum_{\ell=0}^k(-1)^\ell {k\choose\ell}
\sum_{j_1=1}^M\cdots\sum_{j_\ell=1}^M w_{j_1}\cdots w_{j_\ell}
\left(\int_{\mathcal X}\frac{r_c(x)^2 r_{j_1}(x)\cdots r_{j_\ell}(x)}
{h(x)^{\ell+1}}\,d\mu(x)\right)^n .
$$

Set the quotient to zero where $h=0$. At $\ell=0$ there is one empty tuple and its product is one. Sum the finite terms for each $k$ first. The manuscript takes the logarithm of the sum of these groups over $k\ge0$. The displayed group is encoded by `orderTwoGroup`. This is a benchmark definition. No proof of the supplied formula is an axiom or a premise.

The other supplied manuscript uses Fourier inversion. That avenue is closed by instruction. Exclude the Fourier formula, characteristic functions, inversion, imported Fourier results and reformulations that rely on them, including as intermediate steps. This is a research restriction, not a mathematical assertion that the Fourier identity is false. Do not use a Rényi chain rule as a substitute. No existing bound, paper, numerical plot or earlier project theorem may be assumed.

## The frozen Lean contract

[Statement/Exact.lean](../../Statement/Exact.lean) defines `MinimaxTesting.Exact.Target`. The meaning of “generalise” is a single uniform series of finite groups, as in the supplied order two result. The recipe is chosen before the experiment. It may depend on $M,\lambda,c,w$ and the group index $k$, but cannot take $n$, the observation space or the full laws as input. Its unknown group at $k$ has the form

$$
\sum_{i=1}^{d_k} a_{ki}
\left(\int_{\mathcal X} f_{ki}(r_1(x),\ldots,r_M(x))\,d\mu(x)\right)^n .
$$

The finite widths, real coefficients and real functions must be given explicitly. Every integrand must be integrable. The coefficients, choice of groups and convergence argument for general orders are left to the researchers. A formula need not use the same number of entries as the benchmark. At order two each complete group must have the benchmark value. A different presentation may be used if this equality is proved.

For every admissible input, the partial sums of whole groups must converge in the extended reals to $z\in[1,+\infty]$ and

$$
D_\lambda(R_c^{\otimes n}\Vert Q_n)=\frac{\log z}{\lambda-1}.
$$

The limit is determined by the partial sums. It cannot be supplied by an oracle. The Lean evaluator receives $n$ only at the power operation. Arbitrary signs are allowed, with convergence in the stated order. Infinite divergence requires convergence to positive infinity. Prove the identity for every density version represented by `Densities`, with no dependence on a special reference law.

A single explicit recipe working for all real $\lambda>1$ resolves the positive question once all checks pass. Existence by an opaque choice alone is insufficient for delivery. A negative result must establish the full negation `MinimaxTesting.Exact.Impossible`. This rules out the defined class only. Do not extrapolate it to every imaginable meaning of tensorisation. A failure of a single construction, a convergence issue for a particular series or concern about the cost of evaluation cannot resolve this question.

The original minimax project, bounds, sample size inversion, growth thresholds, simulations and the optimisation of a converse are outside the task. The sole research objective is this divergence identity.

## Source identification

The local source files are identified for comparison by SHA256. Their full text is not needed to start and is not republished here.

| Input | Role | SHA256 |
| --- | --- | --- |
| Renyi_Mixture_Order_Two(1).tex | Supplied Lemma 1, equation (1) | `36e6c301c9c3ae24384d3dbd4eceee3dd51d61ff08bdcef2b68b8c832ac4fb7b` |
| Fourier_tensorisation_and_corollary(1).tex | Excluded direction | `b73737c4c71e1ab88c8e71863b0d46a62ee0ac204a4f9a6f42064b8616d2799f` |
