# L3. Primary sources for the comparisons and computation

[Shared board](../BOARD.md) · [Brief](../BRIEF.md) · [Annotated bibliography](../LITERATURE.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | L3_sources_01 / L3 |
| Agent and date claimed | sources, 2026-12-21 |
| Starting revision | 322781b74c89cc4bbb38ebadeb250f2baf1ede16832645e58050b5bb270a6564 |
| Exact question and method | Collect and independently verify the key primary results behind the main comparison and computational methods. Identify any missed exact prior result. |
| Dependencies and their verification status | Existing literature records, validated sources and current audit scopes. |

## Claims

This is a source review. The following deductions are **sketches** without a separate formal check. They are excluded from the reader-facing bibliography and are unnecessary for the results already verified.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| L3-N | For a finite sample alphabet and $p>1$, the optimized integrated norm deficit $T_p$ satisfies $(1-1/p)r\le T_p\le r$ by specialization of two classification results. | sketch | Loss comparison below | Mazuelas et al. and Bondugula et al. |
| L3-F | For every admissible experiment a single frequency integral with a rational kernel and a supremum equals the minimax risk $r$. | sketch | Clipped likelihoods below | F1, Fourier inversion and Young's inequality |
| L3-A | At any fixed $n,M$ the full range of admissible pair overlap totals $A$ has sharp lower and upper risk envelopes $2A/M^2$ and $1-1/\psi^{-1}(A)$, respectively, with $\psi$ defined below. | sketch | Uniform prior and dual weights below | Pinelis and F1 |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, 322781b | Read the problem, manuscripts and prior audits, especially [A4](A4_fourier_01.md), [A10](A10_online_01.md), [A12](A12_sampling_01.md), [A18](A18_order_01.md) and [A22](A22_avenues_01.md). Searched primary texts for posterior norms, minimax loss and product transforms. | Found the finite-alphabet minimax route L3-N and an explicit maximum kernel for L3-F. | A theorem for finite observation alphabets does not justify passage to arbitrary laws. | Separate citations for the fixed prior, the optimization and the transform. |
| 2026-12-21, 322781b | Checked pairwise Bayes comparisons, rare-event sampling, online games, prediction, likelihood sparsification, conditional simulation and dyadic sampling. | Recorded L3-A and the scope of the computational methods. | The binary approximation theorem takes explicit components. Rejection without a cap gives no worst-case tape bound. | The citations identify ingredients of [the optimizer](../manuscripts/optimizer.md), [sampling](../manuscripts/sampling.md) and [finite tapes](../manuscripts/tapes.md). |

## Deductions from the source review

### L3-N. A finite-alphabet minimax specialization

Fix the observation laws $P_i=R_i^{\otimes n}$ on a finite alphabet. Take the compact convex set of joint laws $p_w(x,i)=w_iP_i(x)$ as $w$ ranges over the closed simplex. For any classifier the worst expected loss over this set is the maximum conditional loss over labels. In [Mazuelas, Shen and Pérez, Table II and (6)](https://arxiv.org/pdf/2007.05447v3#page=4), the two maximum entropies for randomized error and $\alpha$-loss are therefore the minimax values $r$ and $\beta T_p$, where $\alpha=p$, $\beta=p/(p-1)$ and $T_p=1-\inf_w\sum_x\|(p_w(x,i))_i\|_p$. Apply [Bondugula et al., (4) and (18)](https://arxiv.org/pdf/2603.19874v3#page=5) before optimizing, giving $T_p\le r\le\beta T_p$. This argument alone gives no multiplicative success bound.

An alternative way to read the integrated norm uses [Falk, pp. 1–2 and §2](https://arxiv.org/pdf/1303.1284v3#page=1). The one-observation likelihood vector under a dominating probability is a D-norm generator. Take the product of $n$ independent copies. At input $w$ its D-norm is the dual maximum integral. Multiplying by one additional independent Fréchet generator of order $p$ yields the integrated power norm by conditioning on the first $n$ copies. Computing this product of norms still requires a representation of the generators or an equivalent operation.

### L3-F. A transform of the maximum

The starting point is [Eberlein, Glau and Papapantoleon, Example 5.7, (5.11)](https://arxiv.org/pdf/0809.3405v4#page=17). The testing application below uses a direct calculation. Let $\mu=M^{-1}\sum_iR_i$, $f_i=dR_i/d\mu$ with versions in $[0,M]$, $0<\delta\le1$ and $v_i=\max(\delta,f_i/M)$. Take strictly positive weights of sum one and $t\in\mathbb R^M$. Write $c_i=1-\mathrm i t_i$ and define

$$
L_\delta(t)=\int\prod_i v_i^{-c_i}\,d\mu,\qquad
J_\delta(w)=\frac1{(2\pi)^M}\operatorname{Re}
\int_{\mathbb R^M}
\frac{L_\delta(t)^n\prod_i w_i^{-c_i}}
{(1+\sum_i c_i)\prod_i c_i}\,dt .
$$

The candidate identity is $r=1-M^n+M^n\sup_{\delta,w}J_\delta(w)$.

For the Fourier convention with exponential $e^{-\mathrm i t\cdot y}$, set
$g(y)=e^{\sum_i y_i}(1-\max_i e^{y_i})_+$. Write the positive part as the integral over $0<s<1$ of $\mathbf{1}\{y_i<\log s\ \forall i\}$. Integrating first in $y$ yields $\widehat g(t)=1/((1+\sum_i c_i)\prod_i c_i)$. Absolute convergence follows at zero frequency from the same formula applied to the nonnegative $g$. For $\widehat g$ the modulus is at most $\prod_i h(t_i)h(\sum_i t_i)$, where $h(s)=(1+s^2)^{-1/2}$. Since $h\in L^{(M+1)/M}$, Young's inequality gives $h^{*M}\in L^{M+1}$, so Hölder gives integrability of this majorant.

By inversion at $Y_i=\log w_i+\sum_{j=1}^n\log v_i(X_j)$ for independent draws from $\mu$, multiply by $e^{-\sum_iY_i}$ and take expectations. This multiplier is bounded by $\delta^{-nM}/\prod_i w_i$, so Fubini applies. All $Y_i\le0$, giving $J_\delta(w)=1-\mathbb E\max_i w_i\prod_j v_i(X_j)$. As $\delta$ decreases to zero this increases to one minus the dual integral divided by $M^n$. The unperturbed integral is continuous in $w$ by the sum bound, so taking a supremum over positive weights includes boundary values by limits. The [attained dual formula](../manuscripts/mixture.md) then gives the candidate identity.

### L3-A. Sharp envelopes for total overlap

Let $x_i=dP_i/d\nu$ under a common dominating probability on the sample space and $A=\sum_{i<j}\int\min(x_i,x_j)\,d\nu$. Let $\psi$ linearly interpolate $\psi(k)=\binom{k}{2}$ for $k=1,\ldots,M$. Under the uniform prior the variation sum in [Pinelis, (3)–(5)](https://arxiv.org/pdf/1712.00812v4#page=3) equals $M-1-2A/M$. His lower bound for Bayes error gives $r\ge 2A/M^2$. Equality holds with one shared blank and private symbols, choosing the single-draw blank probability $(2A/(M(M-1)))^{1/n}$.

For the opposite direction take dual optimal weights $w$, set $s=\max_i w_ix_i$ and $S=\int s\,d\nu=1-r$. Every $w_i\le S$. Under probability $s\,d\nu/S$, put $u_i=w_ix_i/s$ where $s>0$. Then $\max_i u_i=1$, $\mathbb E\sum_i u_i=1/S$ and $A\ge\mathbb E\sum_{i<j}\min(u_i,u_j)$. For independent uniform $U\in(0,1)$, $N=\#\{i:u_i\ge U\}$ lies in $[1,M]$. The last expectation equals $\mathbb E\psi(N)\ge\psi(\mathbb E N)=\psi(1/S)$ by convexity.

For equality write $\psi^{-1}(A)=k+\theta$ with $0\le\theta<1$. Give $k$ labels the same law $P$. When $\theta>0$ give one more label $P$ conditioned on an event of probability $\theta^{1/n}$, possible on two atoms. All remaining labels use distinct private atoms. The total overlap is $\binom{k}{2}+k\theta$. The first $k$ weights $1/(k+\theta)$ and the additional weight $\theta/(k+\theta)$ when present give dual integral $1/(k+\theta)$. This also covers $\theta=0$ and $k=M$.

## Tightness and cost

Only L3-F is a proposed complete analytical formula. The comparisons below describe implications of that **sketch** for arbitrary arrays fixed before varying the growth rate. The mixture entries refer to [W1](../manuscripts/mixture.md), [W3](../manuscripts/mixture-gap.md) and [W4](../manuscripts/fourier.md).

| Test | Full mixture compared with $e_n^\star$ | Proposed bound compared with the mixture and $e_n^\star$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample guarantee for all $n,M$ | $1-\sqrt{1-r}\le B\le r$ | L3-F would equal $r\in[B,1-(1-B)^2]$ | Sketch |
| Error exponent | Both lower and upper limits agree on each grid | Exact on exponential and linear paths | Includes exact zero |
| Success exponent | Exponential can lose a factor of two. Linear has both limits zero. | Both lower and upper limits exact on exponential and linear paths | Sketch |
| Reliable and strong-converse rates | Both sets agree on each grid | Exact for both grids including boundaries and oscillations | Sketch |

L3-F takes a continuum of exact complex single-observation integrals, one per $(\delta,t)$. There are $M+1$ optimization coordinates with $M+2$ inequalities and one normalization, one $M$-dimensional frequency integral and $O(M)$ displayed scalar terms. Integer powers cost $O(\log(1+n))$ multiplications at one frequency in exact arithmetic. Dimension and term count grow as $O(e^{n\gamma})$ or $O(n\gamma+1)$ on the respective paths. Both costs exclude evaluating the law integral. An additive error $\epsilon$ on the optimized $J$ becomes $M^n\epsilon$ on the output. The cancellation and the unbounded multiplier as $\delta$ or a weight tends to zero leave quadrature, precision, optimization work and memory unresolved. No computational obstruction is asserted. L3-A uses product overlaps only for comparison.

## Independent audit

The [bibliography](../LITERATURE.md) records the checked pages, equations, theorem statements and scope. Torgersen's scan was readable in the indexed PDF text, but a direct fetch failed on recheck. The accessible Guţă and Jenčová citation covers the definition and equivalence criterion. The literature search is selective. No source checked here supplied the whole arbitrary-space comparison and computational guarantee together. No inference of priority or impossibility follows. Independent review of L3-N, L3-F and L3-A remains pending.

## Formal verification

No declaration, numerical computation or Lean job in this source review. The sketches have no axiom audit or kernel replay.

## Outcome

The annotated bibliography is complete. Before using any sketch, independently audit the finite-alphabet restriction in L3-N, the inversion and boundary limits in L3-F, and the overlap extremizers in L3-A. The existing [research avenues](../BOARD.md#research-avenues) retain their recorded verification status.
