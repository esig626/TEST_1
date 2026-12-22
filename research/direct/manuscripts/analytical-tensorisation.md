# A one-observation Fourier formula for the full Rényi mixture converse

**Scope.** The formula below gives the exact value of the original optimisation for arbitrary measurable experiments. It moves all access to the laws into integrals of bounded complex functions of a single observation. It retains two scalar limiting operations, Euclidean Fourier integrals and the original optimisation. The formula leaves open the work required to obtain a certified numerical answer for arbitrary laws.

## The problem

Let $R_1,\ldots,R_M$ be probability laws on a measurable space $X$, with $M\ge2$ and $n\ge1$. Write $\Delta_M$ for the closed probability simplex, $e_c$ for its vertices, and

$$
 P_u=\sum_{j=1}^M u_j R_j^{\otimes n},\qquad u\in\Delta_M .
$$

For $\lambda>1$, write $D_\lambda(P\Vert Q)$ for the log of $\int (dP/dQ)^\lambda\,dQ$ divided by $\lambda-1$. Failure of absolute continuity or an infinite integral gives $+\infty$. If $d_\lambda(u,v)$ is an array of divergences, define

$$
 L_\varepsilon(d)=\sup_{w\in\Delta_M}\sum_{c=1}^M
 \sup_{\lambda>1}\max\left\{
 (1-\varepsilon)^{\lambda/(\lambda-1)}
     \exp[-d_\lambda(e_c,w)],
 \ 1-\varepsilon^{(\lambda-1)/\lambda}
     \exp[(\lambda-1)d_\lambda(w,e_c)/\lambda]
 \right\}.
$$

Set $\mathcal B(d)=\inf\{\varepsilon\in(0,1]\mid L_\varepsilon(d)\le1\}$. The [frozen converse](../../../Statement.lean#L87-L118) uses $d_\lambda(u,v)=D_\lambda(P_u\Vert P_v)$. A single $w$ must serve every label, while the order and the choice of direction can vary by label. The forward contribution at infinite divergence is zero and the reverse one is $-\infty$.

Taking the power of a characteristic function will separate the observations. The order of operations matters. We keep one log density coordinate for each component, add the coordinates over observations, and only then apply the weights. This retains the dependence of each component's likelihood on the realised observations.

## The formula

Take $\mu=M^{-1}\sum_j R_j$ and $r_j=dR_j/d\mu$, choosing finite nonnegative versions. For integers $\ell\ge0$ set $a_\ell=1/(\ell+1)$ and

$$
 Z_\ell(x)=\big(\log(r_j(x)+a_\ell)\big)_{j=1}^M,\qquad
 \Phi_{i,\ell}(\xi)=\int_X
       \exp\!\big(2\pi\mathrm i\langle \xi,Z_\ell(x)\rangle\big)\,dR_i(x).
$$

This is the only law-dependent input to the formula. The densities in the vector are evaluated at the same observation. For $s>0$, $t>0$ and $y\in\mathbb R^M$, put

$$
 A_u(y)=\sum_j u_j e^{y_j},\qquad
 H_{u,v,s,t}(y)=
  \left(\frac{A_u(y)}{A_v(y)+t(1+A_u(y))}\right)^s.
$$

Use the [fixed smooth cutoff](../../../Statement/PowerFourier.lean#L66-L67) $\chi_b$ at the origin with values in $[0,1]$, equal to one on the ball of radius $|b|+1$ and zero outside the ball of radius $|b|+2$. Write $f_b=\chi_b H_{u,v,s,t}$. Our Fourier transform uses $\widehat f(\xi)=\int_{\mathbb R^M}e^{-2\pi\mathrm i\langle \xi,y\rangle}f(y)\,dy$.

Define

$$
 J_{s,t,\ell}(u,v)
  =\sum_{i=1}^M u_i\sup_{b\in\mathbb R}
      \operatorname{Re}\int_{\mathbb R^M}
             \Phi_{i,\ell}(\xi)^n\widehat f_b(\xi)\,d\xi ,
$$

$$
 I_s(u,v)=\sup_{k\ge0}
       \left[\lim_{\ell\to\infty} J_{s,a_k,\ell}(u,v)\right]_+,\qquad
 d^{\rm F}_\lambda(u,v)=\frac{\log I_{\lambda-1}(u,v)}{\lambda-1}.
$$

Here $k$ ranges over integers. The brackets embed the nonnegative real limit into $[0,+\infty]$ by taking the positive part. The outer supremum may be infinite. In the displayed prescription $n$ occurs only in the power of $\Phi_{i,\ell}$.

**Theorem 1 (exact value).** For every experiment above,
$$
 \mathcal B(d^{\rm F})=\mathcal B\big((D_\lambda(P_u\Vert P_v))_{\lambda,u,v}\big).
$$

**Proof.** Fix $u,v$ and $s=\lambda-1>0$. Use $\mu^{\otimes n}$ as a common reference in the proof. For $a\ge0$ let

$$
 A_{u,a}(x^n)=\sum_j u_j\prod_{h=1}^n (r_j(x_h)+a).
$$

In particular $A_{u,0}$ is the density of $P_u$. Write $A=A_{u,0}$ and $B=A_{v,0}$. The divergence integral, including the convention for singularity, is $\int (A/B)^s\,dP_u$. Indeed, under absolute continuity use $A/B$ as the derivative on $\{B>0\}$ and absorb one power into the integrating law. Otherwise $\{A>0,B=0\}$ has positive $P_u$ mass and the last integral is infinite. The set $\{A=0\}$ is $P_u$-null, including any common zero set.

For $t>0$ regularise the powered ratio as $(A/(B+t(1+A)))^s$. It lies between zero and $t^{-s}$. With both densities perturbed by $a_\ell$ as above it becomes $H_{u,v,s,t}(\sum_h Z_\ell(x_h))$. This step leaves the common weight outside each product.

Each blend $A_u(y)$ is strictly positive, even at a vertex of the simplex. Thus $f_b$ is smooth and compactly supported, with integrable Fourier transform. In Fourier inversion the positive phase at $\sum_h Z_\ell(x_h)$ is a product over $h$. Independence under $R_i^{\otimes n}$ makes its expectation exactly $\Phi_{i,\ell}(\xi)^n$. The absolute integrability needed for the exchange follows from the modulus-one phase and integrability of $\widehat f_b$. The real integral inside the supremum is therefore the expectation of $f_b$ at this sum.

The cutoff can only decrease the nonnegative expectation. Along integers $b\to\infty$ it tends pointwise to one, and $t^{-s}$ dominates the integrand. Consequently the supremum over $b$ recovers the uncut expectation. The sum with coefficients $u_i$ integrates against $P_u$. For fixed $t$ the same bound permits dominated convergence as $\ell\to\infty$, giving the expectation of the regularised powered ratio. Finally, as $k$ increases, $t=a_k$ decreases to zero. The nonnegative tests increase to $(A/B)^s$ almost everywhere under $P_u$, with infinity allowed. Monotone convergence gives the required extended integral. In particular no zero weight multiplies an infinite regularised expectation.

The identities apply to both $(e_c,w)$ and $(w,e_c)$ at each order. The two arrays therefore give the same contribution for each trial error, label, weight and order. Substituting into the unchanged extrema gives identical feasible sets and infima, including a possible zero infimum. $\square$

For every requested $0<\delta<1$ the difference of the two values is exactly zero. Along any sequence of laws, both the error values and their complements agree term by term. This includes $M_n=\lceil e^{n\gamma}\rceil$ and $M_n=\lceil n\gamma\rceil$ for every $\gamma>0$ where $M_n\ge2$. Thus endpoint limits and both lower and upper limits of $-n^{-1}\log$ of each sequence agree, with $-\log 0=+\infty$.

## Size of the expression

The [typed expression language](../../../Statement/Direct/Plan.lean) fixes every operation, including its integrand or objective. It allows no arbitrary function body in an optimisation or integration node. Its evaluator takes the sample count and a signal. The signal has an index $i$, a real argument $d$ with perturbation $1/(1+|d|)$, and a frequency in $\mathbb R^M$. The formula uses this signal at $d=\ell$.

The size convention adds integral occurrences, term allowances, integration slots, parameters and constraints. An integral against a law on $X$ occupies one law-access slot. No Euclidean dimension for $X$ is assumed. A Euclidean integral over $\mathbb R^M$ occupies $M$ coordinate slots. A real power or a complex integer power is one analytical operation. The smooth cutoff is a fixed law-independent primitive. The allowances for density access include the arithmetic mean and the $M$ coordinates of the phase. Computing a Radon–Nikodym derivative from a representation of a law is outside this syntax.

The table gives the local charges of the size definition. Add the indicated copies of the children's charges in each row.

| Operation | Copies of each input | Integrals | Terms | Slots | Parameters | Constraints |
| --- | --- | --- | --- | --- | --- | --- |
| Observation signal | none | 1 | $64(M+1)^2$ | 1 | 0 | 0 |
| Cutoff times powered ratio | none | 0 | $128(M+1)$ | 0 | 0 | 0 |
| Fourier transform and inverse integral | 1 of each | 2 | $32(M+1)$ | $2M$ | 0 | 0 |
| Weighted sum of radius suprema | $M$ | 0 | $4M$ | 0 | $M$ | 0 |
| Remove density perturbation | 1 | 0 | 4 | 0 | 1 | 1 |
| Remove ratio regularisation | 1 | 0 | 8 | 0 | 1 | 1 |
| Convert to divergence | 1 | 0 | 8 | 0 | 0 | 0 |
| Maximum of the two directions | 2 | 0 | $64(M+1)$ | 0 | 0 | 0 |
| Sum of order suprema and common weight supremum | $M$ | 0 | $8(M+1)$ | 0 | $2M$ | $2M+1$ |
| Feasibility infimum | 1 | 0 | 8 | 0 | 1 | 3 |

**Theorem 2 (uniform analytical size).** There exists a family of expressions $p_M$ in this language, chosen before the experiment, of total size at most $1024(M+1)^4$ for every $M$. For every experiment, evaluation of $p_M$ on its one-observation signal and count $n$ gives the frozen converse.

**Proof.** Compose the operations in the table from the two initial inputs through the feasibility infimum. Evaluation unfolds to the expression of Theorem 1. For the size bound, the Fourier step including its inputs has three integral occurrences, $2M+1$ slots and $64(M+1)^2+160(M+1)$ terms. The weighted sum, two directions and outer sum give $2M^2$ copies of that step. Thus the count includes $6M^2$ integral occurrences and $2M^2(2M+1)$ integration slots. The local parameters include one radius per weighted summand, two limiting indices per ordered pair of mixtures used in the two directions, the common weights, each label's order and the trial error. Adding the local charges with the displayed multiplicities and comparing coefficients with $1024(M+1)^4$ gives the bound. $\square$

## What remains for numerical evaluation

The signal in these statements is an exact function, so counting its occurrences does not bound how many frequency evaluations numerical integration would need. The same issue arises for approximating the two Euclidean integrals, computing powers to sufficient precision, removing the two perturbations and testing the feasibility inequality over all weights and orders. In particular the domination used in the first limit depends on $t$. The second limit permits infinite values. Neither step here supplies a finite stopping rule at a requested tolerance. Polynomial analytical size therefore leaves open the law-access, precision, memory and optimisation costs of evaluating the original converse.

## Formal verification map

Both statements use the same [experiment and mixture definition](../../../Statement.lean). The proofs use a common density calculation and Fourier inversion. No comparison with a testing risk enters the calculation.

| Result | Lean declaration and source revision | Audit and primary verification | Clean repeat |
| --- | --- | --- | --- |
| Theorem 1 | Statement.Direct.Explicit, `MinimaxTesting.Direct.explicit_eq` at [93d07b3](https://github.com/esig626/TEST_1/blob/93d07b3a283eba86cb4036afdfa880457d5c59bfc8485effade885b8b32e5658/Statement/Direct/Explicit.lean) | [Type and scope](../attempts/D3-11.md), [command](../attempts/D4-02.md), [both kernels](../logs/T2-93d07b3.log) | [D6-01](../attempts/D6-01.md) |
| Theorem 2 | Statement.Direct.Plan, `MinimaxTesting.Direct.Plan.analytical` at [4db1424](https://github.com/esig626/TEST_1/blob/4db14241dcc6ff96697bb54ccf254f3aed0fbf4af36a3e4235bceaeba536c4ec/Statement/Direct/Plan.lean) | [Type and size](../attempts/D3-16.md), [command](../attempts/D4-05.md), [both kernels](../logs/T3-4db1424.log) | [D6-02](../attempts/D6-02.md) |

The first check includes the density, regularisation, Fourier and pointwise contribution arguments as dependencies. The second includes the expression evaluation and size recurrence. No empirical or numerical estimate is used in either result. The [validation register](../BOARD.md#independent-checks-and-manuscript-register) tracks the separate review and repeats.
