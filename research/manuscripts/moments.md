# Mixed moments of individual observations and minimax identification

## Abstract

We express a lower bound on the minimax error through joint moments of the one-observation likelihood vector. The bound has the same lower and upper error exponents and the same lower and upper success exponents as the optimum. It detects convergence to either zero or one, even without exponential decay. A separate realization theorem explains why the family of experiments must be fixed when comparing growth rates. The moment expansion is infinite. We make no claim of efficient numerical evaluation.

## One-observation formula

Fix $n\ge1$, $M\ge2$ and arbitrary laws $R_i$ on a common measurable space. Write $r$ for the infimum, over measurable randomized decision rules, of the maximum label error for $n$ independent observations. Let $B$ denote the full [Rényi mixture bound](mixture.md#setting) with one common simplex vector and separate optimization over orders and directions. We use the attained dual formula and finite comparison of the [mixture theorem](mixture.md#theorem).

Choose a dominating probability $\mu$, for example the average of the individual laws. Write $f_i=dR_i/d\mu$ with infinite values replaced by zero on the corresponding null sets. Put $p=M+2$. For a positive integer $l$ set $v_i=\min(f_i,l)/l$. For $w$ in the closed simplex and $j\ge0$ define
$$H_j(l,w)=\sum_{i_1,\ldots,i_j=1}^M
\left(\prod_{a=1}^j w_{i_a}^p\right)
\left(\int\prod_{a=1}^j v_{i_a}(x)^p\,d\mu(x)\right)^n.$$
In particular $H_0=1$. Form the polynomials
$$P_0(z)=0,\qquad P_{k+1}(z)=P_k(z)+\frac{z-P_k(z)^p}{p}.$$
For the coefficient of $z^j$ write $[z^j]P_k$. The score studied here is
$$T=1-\inf_w\lim_{l\to\infty}l^n\lim_{k\to\infty}
\sum_{j=0}^{\deg P_k}([z^j]P_k)H_j(l,w).$$
The polynomial sum is zero for $P_0$. The limits are taken in the indicated order. All integrals in this definition involve individual observations.

## Theorem 1. Finite and asymptotic comparisons

For every such experiment the score satisfies
$$1-\sqrt{1-r}\le T\le r,\qquad
1-r\le1-T\le2(1-r),\qquad
1-\sqrt{1-B}\le T\le1-(1-B)^2.$$

For each $\varepsilon\in[0,1]$ and either choice $C=B$ or $C=T$, the following finite tests hold.

| Target | Sufficient | Necessary |
| --- | --- | --- |
| $r\le\varepsilon$ | $C\le 1-\sqrt{1-\varepsilon}$ | $C\le\varepsilon$ |
| $r\ge1-\varepsilon$ | $C\ge1-\varepsilon$ | $C\ge1-\sqrt\varepsilon$ |

For a sequence of legal experiments, define $d_n(a)=-\log(a_n)/n$ at positive probabilities, with value $+\infty$ at zero. The liminf and limsup of $d_n$ agree within each of the following lists.

* Error probabilities $r,B,T$.
* Success probabilities $1-r,1-T$.

Convergence of $r$ to zero is equivalent to convergence of $B$ to zero and to convergence of $T$ to zero. The same equivalences hold with one in place of zero. These conclusions apply to every positive $\gamma$ under $M=\lceil\exp(n\gamma)\rceil$ and under $M=\lceil n\gamma\rceil$ on valid indices. No assumption on nesting or monotonicity is needed.

### Proof

For the derivation let $a_i(x^n)=\prod_{s=1}^n f_i(x_s)$. We first identify the expression subtracted from one with the infimum of the integrals of $\|(w_i a_i)_i\|_p$ under $\mu^{\otimes n}$. Take $X_s$ independent with common law $\mu$. At fixed $l,w$ the random variable
$$Z=\sum_i\left(w_i\prod_s v_i(X_s)\right)^p$$
lies in $[0,1]$. Expansion and independence give $\mathbb E Z^j=H_j(l,w)$. On $0\le z\le1$ the polynomial iterates increase to $z^{1/p}$. Indeed if $0\le x\le y=z^{1/p}$, the power difference $y^p-x^p$ lies between zero and $p(y-x)$. This keeps the iterates in the interval, and their limit solves the fixed point equation. Dominated convergence now gives the inner limit. Scaling by $l^n$ restores the norm of the weighted products of the capped densities. As the cap increases these products converge to $w_i a_i$. The sum of the weighted uncapped products is an integrable majorant. This proves the identification for each fixed $w$, before taking the infimum.

For a nonnegative vector with maximum $m$ and sum $q$, its $p$-norm lies between $m$ and each of $m^{1-1/p}q^{1/p}$ and $M^{1/p}m$. This follows by bounding each $p$th power by the corresponding coordinate times $m^{p-1}$ or by $m^p$. The same norm and maximum enter the fixed-weight Bayesian comparisons of [Sason and Verdú, equations (15), (21) and (165)](https://arxiv.org/pdf/1701.01974). The pointwise bounds here allow zero coordinates.

Set $S=1-r$. For every $w$, the integral of the maximum is at least $S$. At the dual minimizer it equals $S$, and the sum integrates to one. Integrate the two upper bounds there, using Hölder for the first, to obtain
$$S\le1-T\le\min\{S^{1-1/p},M^{1/p}S\}.$$
Since $p=M+2$, we have $1-1/p\ge1/2$ and $M^{1/p}\le2$. Combining the resulting bounds with $1-\sqrt{1-r}\le B\le r$ proves the finite comparisons. Inverting the square-root bound gives the two sufficient and two necessary implications.

Both error scores are between $r/2$ and $r$. For the pair $1-r,1-T$ the success comparison has the same factor of two. At positive probabilities the normalized logarithms differ by at most $\log(2)/n$. At zero, both corresponding probabilities vanish. Adding a vanishing nonnegative sequence leaves the lower and upper limits of an extended nonnegative sequence unchanged. The endpoint equivalences follow by squeezing, using the square-root inequality for convergence to one.

## Theorem 2. Joint realization along the two growth grids

Let $u(n,M)$ be any table in $[0,1]$. There exists a single family of experiments on the natural numbers such that, for every $\gamma>0$ and real $a$, the risk converges to $a$ along the exponential path exactly when $u$ does. The same family gives this equivalence along every linear path.

### Proof

At a valid cell, let every label give a common blank with probability $u(n,M)^{1/n}$ on each observation and its own positive integer otherwise. The all-blank event has probability $u(n,M)$ under every label. At that sample at least one label receives decision weight at most $1/M$. A rule that guesses uniformly there and identifies the disclosed label elsewhere on the support attains the resulting lower bound. On other samples choose any normalized decision. The risk is $u(n,M)(1-1/M)$. The difference from the table tends to zero on both grids because $M$ tends to infinity. The construction chooses the entire table of experiments before $\gamma$.

## Proof map and scope

Both results use validation source `9b2858b`. All names below have prefix `MinimaxTesting.`.

| Result | Lean module and theorem | Source and verification |
| --- | --- | --- |
| Theorem 1 | Statement.Exponents, Transfer.comparison | [Declaration](../../Statement/Exponents.lean) and [both replays](../logs/comparison-9b2858b.log) |
| Theorem 2 | Statement.Realization, Realization.realize_rates | [Declaration](../../Statement/Realization.lean) and [both replays](../logs/rates-c815492.log) at `c815492`, unchanged at the validation source |

Theorem 1 uses the definitions [letterMoment](../../Statement/PowerMoments.lean), [rootPoly](../../Statement/PowerRoot.lean), [transformedConverse](../../Statement/PowerTransform.lean) and [Row](../../Statement/Exponents.lean). The approximation identity, dual comparison and transfer through extended logarithms are checked inside the theorem's dependency closure. No computation is used as mathematical evidence. The score involves arbitrarily high joint moments, so this formula leaves the bounded-size and computational questions open.
