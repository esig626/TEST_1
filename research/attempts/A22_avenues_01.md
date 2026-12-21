# A22. Independent review of early avenues

[Brief](../BRIEF.md) · [Shared board](../BOARD.md#research-avenues) · [Previous scope review](A17_scope_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID | A22_avenues_01 |
| Reviewer and date | avenues, 2026-12-21 |
| Starting revision | `bf2d1d023ed683425828a6877c055e655cb1ad251f14232e28b7fd2a414448a5` |
| Question | Which early attempts still matter to the original requirements, which have been superseded, and where could a counterexample or an oversight remain? |
| Evidence | Frozen [statement](../../Statement.lean), W1–10, early attempts and their audits, the Computation replay and the provisional Execution target. I did not run Lean or change the Git history. |

**Interim verdict.** The mathematical comparisons and both growth laws are covered by W1, W3, W4 and W7. W2 and W6 supply independent moment representations and finite certificates. The practical claim still needs the completed execution checks and validation. Keep the question open until those and the independent final review are recorded. A polynomial randomized approximation at a stated input scale is consistent with the deterministic lower bounds. An unconditional certificate on every tape, a decision at arbitrary exact thresholds using only finite numerical precision and a polynomial deterministic method meeting only the four tests are different questions.

## Claims and history

| ID | Review on 2026-12-21 | Label |
| --- | --- | --- |
| A22-V | Checked the later declarations and existing replay exits in the last table. The mathematical scope below uses the recorded statements only. | `proved` for those statements |
| A22-B | On the two W3 arrays the sum of optimal separate binary testing costs with mixture auxiliaries still gives common success $1/\lceil\sqrt M\rceil$ at every cell. | `sketch` |
| A22-I | On I1.2, for $M>k$, a single normalized density marginal exposes the first moment missing from the restricted experiments. | `sketch` |
| A22-G | For I18's direct experiment, independent uniform relabelings mixed within each draw typically admit a common finite answer. The statement below controls worst-case error without assuming transitivity of the mixture. | `sketch` |
| A22-C | Challenged the direct score, scale, access and operations. A small perturbation can convert the hard prefix predicates to continuous one-draw integrands under the stated positive-scale assumptions. | `sketch` |

The new deductions have no replay or separate formal declarations. They are proposed explanations and stress tests. Nothing in the verified comparison depends on them.

## Disposition of the early attempts

Fix an arbitrary array of experiments at all legal integer cells before varying the regime or positive rate. Spaces and laws can change across cells. Use $r=e_n^\star$, $S=1-r$, $B$ the entire frozen mixture scalar and $T$ the [W4 Fourier score](../manuscripts/fourier.md) at $p=M+2$. All mixture vectors, both directions and each label's order remain in $B$.

| Attempt | Disposition and evidence |
| --- | --- |
| [T1-A and B](T1_construct_01.md), [A1](A1_audit_01.md), [A2](A2_refcheck_01.md) | The [W1 dual](../manuscripts/mixture.md) and W4 Theorem 1 cover all four comparisons without a new unrestricted auxiliary-law theorem. The separate variational identity for one forward order with arbitrary auxiliary laws and the two intermediate losses in T1-A remain sketches. Only revisit them for a claim about those intermediate optimizations. |
| T1-C and C2, [I1.1](I1_obstruction_01.md), [A3](A3_cost_01.md) | [W3 Theorems 1–3](../manuscripts/mixture-gap.md) settle the success loss and scalar impossibility by grouped reveals. The exact single-private-mass optimizer, finite saturation and asymptotic equivalent in the earlier records have no role in this proof. A22-B explains why strengthening each binary inequality cannot fix W3 while retaining the mixture and summation. |
| T1-D, [T3](T3_construct_02.md), [T4](T4_construct_03.md), [T5](T5_construct_04.md), [A4](A4_fourier_01.md) | W4 uses a positive density perturbation and a compact smooth cutoff. Direct negative powers can diverge on zero sets. This obstruction survives for an unregularized Mellin contour. The regularized Fourier formula meets the expression size goal. [W2](../manuscripts/moments.md) needs unbounded degree. The earlier deterministic histogram in T1-E has exponentially many joint bins in $M$. |
| T1-E and F, [P1](P1_coord_01.md), [C1](C1_cert_01.md), [T6](T6_coord_03.md)–[T8](T8_construct_06.md), [A5](A5_oracle_01.md), [A6](A6_exact_01.md) | W4 Theorem 5 and [W6 Theorems 1–3](../manuscripts/certificates.md) give a stopping test, zero criterion, positive scale, normalized grid and finite moment enclosure. The grid can have $(N+1)^M$ points and the raw moment table $\sum_{j=0}^D M^j$ slots. These are valid finite alternatives with no polynomial guarantee. W9 supplies the overlap normalization needed by the later evaluator. |
| [E1](E1_coord_01.md), [L1](L1_coord_01.md), [N1](N1_coord_01.md), [X1](X1_coord_01.md), [X2](X2_coord_02.md), [R1](R1_coord_02.md), [R2](R2_boundary_01.md) | W2 Theorem 1 inverts the square-root comparison. W4 Theorems 2–4 cover both grids, sharper finite inclusions and their permanent versions. W2 Theorem 2, W4 Theorem 3 and [W7](../manuscripts/boundaries.md) cover arbitrary cell values in the attainable range, countably many paths and finite cut patterns. [T30](T30_coord_18.md) supplies the stronger closed predicates, pending verification. |
| I1.2, [I2.1–3](I2_obstruction_02.md) | The restricted-experiment obstruction and the clipped Chernoff proof are optional narrower questions. With $h$ the maximum two-label product overlap, $h/2\le r\le(M-1)h$ gives a vanishing logarithmic loss on linear paths. Its exponential loss can persist. The clipped tilt addresses singular pairs and endpoint optima for error exponents. It never approaches one. Full-vector W4 covers the missing requirements. A22-I checks why the access models differ. |
| I1.3 and I1.4 | [W5](../manuscripts/precision.md) establishes the additive obstruction even to positivity with uniform randomized success above one half and finite dependence at an interior zero table. It separately treats deterministic exact interior thresholds. [W8](../manuscripts/exact-queries.md) establishes a deterministic uniform exact-scalar budget obstruction for hidden mean masses at $n=M=2$ and a $2d$-query recovery on the level family. This leaves I1's public fixed reference and atomless purification argument as a separate extension. A1's signed-tail problem is real because a negative lower endpoint can grow on squaring. The corrected sketch clips before squaring and uses a short scale encoding. |
| [T2](T2_coord_01.md), [A3](A3_cost_01.md), [A7](A7_scope_01.md), [A10](A10_online_01.md) | Continue the later estimator. [W9](../manuscripts/optimizer.md) replaces raw likelihood ratios, a sampled simplex net and projected gradients by a common capped density grid and multiplicative updates. The original T2 constants cannot be substituted in T9. The direct T27 calculation below checks its own constants. The original logarithmic dependence on inverse failure probability is absent from the later one-run bound. |
| [L2](L2_lit_01.md), I8–11 and I13–17, [A7](A7_scope_01.md)–[A9](A9_discrepancy_01.md), [A11](A11_cost_02.md) | [W10](../manuscripts/query-cost.md) handles exact adaptive scalar *estimation* at specified absolute and degree-dependent relative accuracies even with common overlap floors. Use the actual field sizes, degree and rates in W10. The older choices in L2-D and L2-R have their own unverified asymptotics. W10 Proposition 4 explicitly gives a coarse answer on the absolute design. |
| [I12](I12_coord_08.md), [I18](I18_correlated_01.md), [A14](A14_geometric_01.md) | Inconclusive for arbitrary scalar probes with positive scale. Binomial agreement moments through $t$ bracket a zero-agreement probability to within $\lambda^t/t!$ for mean $\lambda$, via consecutive inclusion-exclusion truncations. I18 changes those moments but restricts how many labels one probe reads. A14 recovers a single permuted geometry by pair incidences. A22-G tests independent mixtures of geometries. Deliberately correlated families remain open. This issue would matter to a compulsory deterministic polynomial evaluator. |

## Four tests and exact thresholds

For any nonnegative vector $v$, write $m=\max_i v_i$, $q=\sum_i v_i$ and $a=1-1/p$. Then $m\le\|v\|_p\le\min(M^{1/p}m,m^a q^{1/p})$. For weighted likelihoods the integrated sum is one. Apply the lower bound at every weight and the upper bounds at a W1 dual minimizer, including weights on simplex faces. Consequently $S\le1-T\le\min(2S,S^a)$ and $ar\le T\le r$. In particular
$$
 1-\sqrt{1-B}\le T\le 1-(1-B)^2 .
$$
This compares the two complete optimizations. The Fourier integrand uses the characteristic function of the entire one-observation vector raised to power $n$. It never requires the product mixture as data. Fourier inversion for each compact kernel precedes both limiting steps. The perturbation-one weighted product sum has integral $2^n$, so it dominates even with singular laws and arbitrary dominating probability.

| Test | Full mixture | Fourier score |
| --- | --- | --- |
| Every valid cell | $1-\sqrt S\le B\le r$ | Same comparison, with extra margin $\sqrt S\,r/4$ above its lower endpoint |
| Exponential and linear error | Both liminf and limsup match $r$ on each path | Same, as $r/2\le T,B\le r$ preserves all exact zeros and costs at most $\log(2)/n$ elsewhere |
| Exponential success | Both limits may be $\gamma/2$ instead of $\gamma$ on W3 | Both match the true limits by the factor two |
| Linear success | Both limits are zero by $S\ge1/M$ | Both limits are also zero |
| Rates for zero and one | Each set agrees with the corresponding risk set for every positive rate on both grids | Each set and its boundary membership agree on both grids. In fact $0\le r-T\le1/(M+2)$ transfers every real limit and failure of convergence. |

For initial reliable and final strong intervals use their respective supremum and infimum. Check membership at a finite positive cut by the same limit test. W7 permits equal cuts, different cuts, arbitrary endpoint behavior and isolated exceptions. W4 also permits noninterval sets. An empty or full rate set has no interior transition. The countable assignment in W4 makes no assertion about prescribing an arbitrary function of uncountably many rates.

For $0<\varepsilon<1$, W4 bounds the two threshold separations in score by $\varepsilon/(M+2)$ and $\min\{\varepsilon,(1-\varepsilon)/(M+2)\}$. The bounds hold first at fixed $n,M$, then on either legal grid. [OrderTests](../../Statement/OrderTests.lean) uses $p=k+2$, $k\ge0$. Since $(1-1/p)r\le T_k\le r$, the tests $T_k\le\varepsilon$ for every k and $T_k\ge(1-1/p)(1-\varepsilon)$ for every k characterize the respective closed targets, including equality. This is an analytic predicate with an unbounded order parameter. [A18](A18_order_01.md) exhibits failures of finite truncations. Use the minimum of the qualifying set for first attainment and the minimum of its valid permanent subset for a tail guarantee, taking $+\infty$ for an empty set. Arbitrary arrays allow those two answers to differ without bound. No inversion in $n$ based on monotonicity is valid.

## A22-B. A stronger binary converse still fails on W3

Let $\beta_i(s,Q)$ be the infimum of $Qf$ over measurable $0\le f\le1$ with $P_i f\ge s$. A common decision rule attaining success at least $s$ for every label gives $\sum_i\beta_i(s,Q)\le1$. Fix the W3 groups with maximum size $k=\lceil\sqrt M\rceil$, write $\rho=1/k$ and let $u_g$ be the mass assigned to group $g$ by a mixture. On A the exact cost for each label in $g$ is
$$
 u_g\min(s,\rho)+(s-\rho)_+ .
$$
Indeed, acceptance on samples revealing $g$ costs $u_g$ per unit of true acceptance, restricted to at most $\rho$. The remainder costs one per unit on the all-blank sample. Randomization attains every fraction. In D the cost is $u_g s$. At $s=\rho$ the sum on either array is $\rho\sum_g |g|u_g\le1$. Concentrating the mixture on a largest group forces $ks\le1$. Thus even the optimal separate binary costs retain exactly the loss in W3. They allow several labels in a group to accept the same sample. This also rules out any universally valid improvement of the individual lower costs that keeps this aggregation and these auxiliaries as a way of repairing that witness.

Allowing every auxiliary law changes the calculation. For the dual minimizing weights $w_i$ and product densities $a_i$, take the auxiliary density $\max_i w_i a_i/S$. It has integral one and forces $\sum_i\beta_i(s,Q)\ge s/S$. For $s<S$ an approximating decision rule gives feasibility, so the supremum of feasible successes is exactly $S$. Using this density as a numerical input already asks for the unknown normalization. It cannot furnish the requested procedure.

[Bruno, Vandenbroucque and Esposito, Theorem 1, (14), and Remark 1](https://arxiv.org/pdf/2609.27617#page=6) optimize an extra positive parameter in a binary Rényi bound. Its limit gives the simpler comparison. Their mutual absolute continuity assumption can fail on W3, so the argument above uses actual tests directly. [Vazquez-Vilar et al., Theorem 1, (13)–(15) and the discussion on p. 5](https://arxiv.org/pdf/1411.3292#page=4) give the Bayesian meta-converse identity and maximum-density auxiliary, pointing out its unknown normalization. The minimax calculation here additionally uses W1. [Venkataramanan and Johnson, Theorem 1, (8)](https://arxiv.org/pdf/1706.04410#page=4) treat average error for a uniform code and a common dominating auxiliary. None of these references directly establishes A22-B's matched arrays.

## A22-I. Why restricted subexperiments lose more information

In I1.2 each observation is a subset $A$ containing the true label $i$. Given the latent $q$, each other label enters independently with probability $q$. Projection to $J$ containing $i$ is sufficient for that restricted problem. On its positive-mass outcomes all possible true labels in $A\cap J$ have the same conditional distribution of the omitted entries. The projected probabilities involve polynomials of degree at most $|J|-1$. This checks A1's distinction between equivalence of each small problem and joint information from the mean of **all** labels.

On the uniform mean $\mu$ the normalized likelihood $f_i$ is $M/|A|$ on sets containing $i$ and zero otherwise. Hence, for every $M>k$,
$$
 \int f_i\frac{\binom{M/f_i-1}{k}}{\binom{M-1}{k}}\,d\mu
 =\mathbb E_{R_i}\frac{\binom{|A|-1}{k}}{\binom{M-1}{k}}
 =\mathbb E q^k ,
$$
with the integrand zero at $f_i=0$. The second equality counts surviving $k$-subsets. Thus even a single coordinate of the normalized experiment exposes the missing moment in one exact scalar call. In fact the distribution of the survivor count is enough to give all moments through $M-1$ by the same formula. This is a recovery argument on this witness only.

For the I2 binary comparison consider common reveals, where either every rival survives a letter or none does, versus independent rival survival with the same probability $q$. The restricted binary overlap is $q^n$ on both. The first risk is $(1-1/M)q^n$. The second is between half and all of $1-(1-q^n)^{M-1}$ by uniform choice among the survivors. Thus $q=e^{-c}$ for $c>0$ gives respective exponential error exponents $c$ and $(c-\gamma)_+$. On the linear grid $q^n=(n+1)^{-1/2}$ gives opposite endpoint behavior while both error exponents vanish. Improving numerical evaluation of the pair coefficient cannot distinguish these restricted experiments.

[Zhou and Li, Theorem 2.1, Corollary 1 and (11)](https://arxiv.org/pdf/1812.11269#page=5) analyze binary tilted errors with moment control and a fixed-pair iid corollary. [Avital et al., Theorem 1.2 and Corollary 3.3](https://arxiv.org/pdf/2609.21049#page=2) provide a scalar proxy for product total variation up to constant factors, including weak detection. A constant-factor estimate of a distance close to one does not control the exponent of its small complement. Neither result supplies the missing joint observations across labels.

## A22-G. Challenge to the proposed mixture of geometries

Use [I18-F](I18_correlated_01.md)'s direct experiment with $q\ge128$ a prime power, odd $d\ge5$, $L=(q^d-1)/(q-1)$ points per generator, $C=q^{d-1}+1$ and $N=LC$ active labels. Keep private padding and $\rho=q/(n+q)$, $n\ge2$. Assume I18's base incidence counts as in [A14](A14_geometric_01.md). The following test of the relabeling proposal is conditional on those inputs.

Choose $H\ge48$ independent uniform permutations of the $N$ points once. For each design, mix the resulting $H$ laws equally **at each informative observation**. The component index is independently resampled at every such draw. A common hidden index fixed across observations would usually violate the iid assumption. Every point still has marginal $1/C$. Under a fixed truth $i$ each informative draw chooses a uniform component then a mask from that component conditioned to contain $i$.

Consider the uniform-survivor rule at two informative observations. For two independent uniform $L$-subsets containing $i$, let $Z$ be the number of further common points and $e_*=\mathbb E[Z/(1+Z)]$. Then
$$
 \lambda=\mathbb E Z=\frac{(L-1)^2}{N-1},\qquad
 1\le\lambda\le L/C\le3/2,\qquad
 \mathbb E Z(Z-1)\le\lambda^2 .
$$
For the first inequality use $L-C\ge2$. For the factorial moment, condition on the first mask and count ordered pairs in its $L-1$ other points. The inclusion probability under the second mask is $(L-1)(L-2)/((N-1)(N-2))\le((L-1)/(N-1))^2$. Cauchy–Schwarz with $\sqrt{Z/(1+Z)}$ and $\sqrt{Z(1+Z)}$, and concavity for the other side, give
$$
 1/3\le\lambda/(2+\lambda)\le e_*\le\lambda/(1+\lambda)\le3/5 .
$$

For fixed $i$ and one design, let $h_{ab}$ be its conditional two-mask error given component indices $a,b$ and the permutations. For $a\ne b$, averaging over permutation $b$ gives $e_*$ even conditional on $a$'s permutation. The second mask is then uniform among all $L$-subsets containing $i$, and the first can be any such subset. The same holds on exchanging $a,b$. Thus distinct unordered pairs' centered terms are uncorrelated, even when they share one index. Since $0\le h_{ab}\le1$, the variance of $H^{-2}\sum_{a\ne b}(h_{ab}-e_*)$ is at most $2/H^2$. The diagonal costs at most $1/H$. Chebyshev at $1/48$ and a union bound give, with probability at least $1-9216N/H^2$ over the initial permutations, deviations from $e_*$ at most $1/24$ for **every point and both designs**. This estimate is useful for $H$ large compared with $\sqrt N$.

Write $B_j=\binom nj\rho^j(1-\rho)^{n-j}$ and $a_0=B_0(1-1/N)+B_1(1-1/L)$. Each rival survives a further informative draw conditional on truth with probability at most $p_0=(q^{d-2}+1)^{-1}$, even after mixing. Given the first mask this bounds the error after $j\ge3$ informative draws by $(L-1)p_0^{j-1}$. Using $B_{\ell+2}/B_2\le 2q^\ell/(\ell+2)!$, $qp_0\le1/2$ and $L\le2q^{d-1}$ bounds the total tail by $4B_2/(3q)$.

Every survivor has equal likelihood because every point has the same inclusion probability and the conditional likelihood of an informative mask is proportional to its membership indicator. Uniform choice among survivors therefore achieves the uniform-prior optimum over the active labels. Its average error lower bounds minimax error, and its maximum error upper bounds it. These bounds are enough without transitivity of the mixed law. Both minimax risks $r$ obey
$$
 y=a_0+B_2(e_*-1/24)\le r\le a_0+B_2(e_*+1/24+4/(3q)).
$$
Now $a_0/B_2\le4/q^2+4/q$, giving $r<3/4$. Since $y\ge7B_2/24$ and $1/12+4/(3q)<7/48$, we have $r\le3y/2$. Thus $1-\sqrt{1-r}\le2r/3\le y\le r$ on both inputs. The common estimate takes no hidden-law probes. The public $e_*$ is computable by summing the hypergeometric probabilities for $Z$ over at most $L$ terms. This calculation weakens the case for mixing many independent permutations. It neither excludes exceptional permutations nor controls deliberately correlated embeddings, the translated experiment or arbitrary matched laws.

## A22-C. Where the practical claim is vulnerable

Return to W4 notation. For positive one-letter scale $d_{ij}\ge2^{-b}$ the total sample overlap $A$ satisfies $2^{-bn}\le A\le M^2r$. For $Q\ge440M^3$ let $\eta=1/Q$. With approximate proposal mass $A'$ in $[A/2,2A]$, normalized objective $F$, and $z\in[\sup F-6\eta,\sup F+2\eta]$, a uniform error of $10\eta A$ on $A'F$ gives
$$
 |A'z-T|\le22\eta A,\qquad
 y=(A'z-44\eta A')_+,\qquad
 0\le T-y\le110\eta M^2 r\le r/(4M).
$$
This checks [T27](T27_coord_17.md)'s use of the actual score. The older `Approved` predicate permits an existential experiment with the same $r,B$. Taking $Q\ge220 M^2/\zeta$ additionally ensures $T-y\le\zeta T$.

* The [prefix rule](../../Statement/PrefixLaw.lean) needs fixed answers independent of the tape. For $C=(d+2)^M$ code slots and accuracy $\delta=2^{-s}$, exact endpoints and correction $(a_j+2j\delta)/(1+2C\delta)$ force nonnegative increments. Their absolute errors sum to at most $6C\delta$. Product telescoping costs $6nCM^{n+2}\delta$ in the unnormalized total. Rounding rare conditional probabilities directly would invalidate this argument.
* [Work.deliver](../../Statement/WorkDeliver.lean) uses a capped unconditional law. Failure including rejection costs at most $2/K$. Conditioning on survival can bias the path. For $K=2Ln(n+1)M(M+1)$, $L\ge1$, the sum over legal cells is $1/(2L)$ and over $n\ge u$ is $1/(2Lu)$. This covers every positive rate of a fixed array on a common event. It does not make a tape-specific success event recognizable or compute infinitely many cells at once.
* [T31](T31_coord_19.md) can return zero on a positive quiet cell. For example take a positive single-draw blank mass smaller than its overlap accuracy in the W5 family. Test 1 then fails, even though the true error exponent on such cells is at least $n\log 2$ and the three asymptotic tests survive. The [T38 promise](../../Statement/PilotJoint.lean) separates zero from overlap at least $2^{-b}$ by testing replies against $2\delta$ at $\delta=2^{-b-2}$. Every positive reply exceeding this threshold supplies scale $b+2$. The pilot and the program were added during this review. Their dedicated audit is [A23](A23_screenaudit_01.md).
* W10 rules out a deterministic polynomial procedure that would always guarantee the direct $r/(4M)$ **score** accuracy in its model, even with scale. It permits a randomized success event. A deterministic procedure required only to supply the coarser interval $[1-\sqrt S,r]$ with that scale remains open. On finite rational alphabets with known length an exact scalar can encode a very large amount of information. For example, when all unknown masses have a public common denominator $D$, weights $(D+1)^j$ on distinct atoms encode all their numerators in one exact reply. This illustrates why the arbitrary real hidden masses, permitted operations and bit costs must be reported separately.

### Resource check

The following are conditional schedule estimates outside oracle internals. Put $J=nQ$, $a_0'=\ell(Q)+(n+2)\ell(M)+bn$, $d=Ja_0'$, $s=\ell(6n)+M\ell(d+2)+a_0'$, $N=Q^2(M^2 Q+2K)$, with $\ell$ binary length. Each prefix is a single probability under the one-letter mean, or up to $M$ component integrals with aggregation and rounding. Dyadic replies include an integer bit at one. The hard digit map compares to the actual thresholds including ties. Preparation of the normalized densities, resolving these comparisons and integration need their own charges. Access to scalar Fourier values alone does not furnish this oracle at any asserted cost.

For the grid columns take $x=\lceil e^{n\gamma}\rceil$, $l=\lceil n\gamma\rceil\ge2$, fixed positive $\gamma,L$, the simultaneous $K$ above and $Q=440M^3$. The subscript means literal substitution. There is no uniform positive-scale bit bound on $b$ as a function of $n,M$.

| Resource | General | Exponential | Linear |
| --- | --- | --- | --- |
| W4 analytic size | $O(M)$ terms, one parameterized law integral, two $M$-dimensional integrations, $M+2$ optimization coordinates with $M+1$ simplex constraints | $O(x)$ terms and dimensions | $O_\gamma(n)$ terms and dimensions |
| Iterations | $N$ | $O(x^{11}+Ln^2 x^8)$ | $O_\gamma(n^{11}+Ln^{10})$ |
| Prefix calls including setup | $2M(M-1)(d+1)^2+Nn\ell(d+2)(M-2)$ | $O(x^2(d_x+1)^2+N_x n x\ell(d_x+2))$ | $O_\gamma(n^2(d_l+1)^2+N_l n^2\ell(d_l+2))$ |
| Extra pilot | At most $M(M-1)$ overlap calls | $O(x^2)$ | $O_\gamma(n^2)$ |
| Working bits and work outside the oracle | Polynomial schedules in numerical $n,M,b,Q,K$ | $e^{O_\gamma(n)}$ times a polynomial in $n,b$ | Polynomial in $n,b$ at fixed rate |

The $C$ slots and every possible tape must remain implicit. The [resource schedule](../../Statement/ResourceSchedule.lean) uses shared tables with $(nd+1)^2$ sum states, $(d+1)^2$ transitions per state and ordered pairs. See [A19](A19_runtime_01.md), [A20](A20_runtime_02.md) and [A21](A21_costview_01.md) for endpoint accounting, integer widths, repeated short-prefix scans, list of excluded operations and indexed implementation costs. Distinguish polynomial bounds for counters from the semantics linking counters to a run. A cost for the compiled Lean implementation or unrepresented arbitrary measures would require further evidence. The provisional joint [Execution](../../Statement/Execution.lean) statement includes the program, pilot, registers and schedules. Its validation remains separate.

### Optional continuous-integrand reduction

The hard-threshold integrals are permitted if explicitly assumed. They can be difficult to compute at atoms from approximate density evaluations. Here is a different access model to revisit if that assumption proves unsuitable. Given the same positive-scale pair and $Q\ge444M^3$, put $\kappa=2^{-bn}/(16nQ)$. On the product of the one-draw mean $\mu$ and a uniform auxiliary coordinate $u\in[0,1]$ use likelihoods
$$
 f'_i(x,u)=(1-\kappa)f_i(x)+\kappa(1+t_i(2u-1)),
 \qquad t_i=1/(M-1)\text{ for all but the last label},\quad t_M=-1 .
$$
They are nonnegative, integrate to one, and sum to $M$ almost everywhere. Thus the reference is their actual mean. Each pair overlap is at least $(1-\kappa)d_{ij}$, so use input scale $b+1$. The one-letter $L^1$ change from the original law with independent auxiliary coordinate is at most $2\kappa$. The corresponding sample change is at most $\Delta=2n\kappa$ by telescoping. The original maximum and power scores are unchanged by an independent auxiliary coordinate. For either norm, each fixed weighted integral moves by at most $\Delta$ by the triangle inequality and the unit weight sum. Taking infima gives $|T'-T|,|r'-r|\le\Delta$.

For a fixed density vector, each digit-threshold crossing has an affine location in $u$, clipped to $[0,1]$, since every $t_i\ne0$. Average the code-prefix indicator over $u$ by summing lengths of qualifying intervals between at most $M(d+1)$ crossings. All ties have zero length. The resulting function of the original vector is continuous and piecewise affine. Indeed for a sup-norm change $\xi$, each crossing moves by at most $(M-1)\xi/(2\kappa)$, and the indicator can change only on the union of the swept intervals. This gives a known Lipschitz constant $M(d+1)(M-1)/(2\kappa)$. Sorting these crossings and computing one code per interval is polynomial in $M,d$ for rational inputs and the specified radix order. Its extra precision scale is logarithmic in that constant. The remaining access requirement is integration of bounded continuous functions of the **joint** likelihood vector to specified precision. Evaluating such an integral on arbitrary measures still needs an oracle.

Run the direct estimator for the perturbed experiment. On its successful event return $y=(y'-\Delta)_+$. By W6, $\Delta\le r/(4Q)$, and consequently
$$
 0\le T-y\le 2\Delta+110M^2(r+\Delta)/Q\le111M^2r/Q\le r/(4M).
$$
Thus this perturbation would transfer all four comparisons at the same confidence. It preserves the need to detect zero or supply a scale. The continuous reduction is independent of the current proof obligations and needs its own formalization before use.

## Other primary methods checked

* [Sason and Verdú, (15), (21), (165) and Theorem 11, (166)–(167)](https://arxiv.org/pdf/1701.01974#page=21) express the posterior norm through Arimoto conditional Rényi entropy and give a sharper polygonal relation at fixed prior. This makes the norm comparison familiar. The arbitrary least-favorable weights, Fourier formula, rates and computation each require their own argument here.
* [Bhattacharyya et al., Theorem 5, Definition 7 and Algorithm 1](https://arxiv.org/pdf/2502.10527#page=4) use rounding and prefix access for the overlap of two finite product distributions. [Fu, Theorem 1.2](https://arxiv.org/pdf/2609.24235#page=3) gives deterministic relative total variation approximation for two mixtures with fixed component count $K$, with runtime $\widetilde O_K(nq(n/\varepsilon)^{2K})$ for alphabet size $q$. [On Computing Total Variation Distance Between Mixtures of Product Distributions, Theorems 1.2 and 1.4–1.5](https://arxiv.org/pdf/2605.03839#page=3) treats randomized approximation for fixed counts, an exact Boolean subcube case and hardness for exact computation with growing counts. The dependence on component count, finite input representation and choice of quantity prevent inferring either a polynomial procedure for the growing-label score or hardness of its coarse deterministic unary-query version.
* [Feldman and Ghazi, Definition 1.2 and Theorem 1.3](https://arxiv.org/pdf/1703.00066#page=4) simulate bounded higher-order statistical queries using unary ones with randomization, additive accuracy and a density domination assumption. Their arity counts **observations**. I18 limits the number of **labels** read within one observation. Their result does not show equality of traces for adaptive deterministic exact unary probes.

These comparisons give no reason to claim priority for the norm, maximum-density auxiliary or pairwise proposal. I found no direct theorem in the checked sources covering the full scope.

## Small arithmetic checks

Python 3.14.10 via `python3 -B` reading the code below on standard input, exit 0. For A22-I the two laws on $q=0,1/3,2/3,1$ have matching moments through two and different third moments. This checks recovery from a single coordinate at $M=7$. For A22-C the code compares every lexicographic prefix of 64 words to the union of the corresponding cylinders. It uses $M=3,d=2$ and a deliberately large $\kappa=1/8$ to expose crossings. The final assertions check a few A22-G inequalities. All arithmetic is rational. These diagnostics only check the indicated instances.

```python
from fractions import Fraction as F
from math import comb
from itertools import product

def probe(w,j):
    ans=F(0)
    for i,wt in enumerate(w):
        q=F(i,3)
        for s in range(1,8):
            mu=F(s,7)*F(wt,4)*q**(s-1)*(1-q)**(7-s)
            ans+=comb(6,s-1)*mu*F(7,s)*F(comb(s-1,j),comb(6,j))
    assert ans==sum(F(wt,4)*F(i,3)**j for i,wt in enumerate(w))
    return ans

for w in ((1,0,3,0),(0,3,0,1)):
    print(*[str(probe(w,j)) for j in range(4)])

t=(F(1,2),F(1,2),F(-1))
k=F(1,8)
th=[F(3,2**a) for a in range(3)]
def cdf(f):
    def v(i,u):
        return (1-k)*f[i]+k*(1+t[i]*(2*u-1))
    def crossing(i,z):
        return max(0,min(1,(z-v(i,0))/(2*k*t[i])))
    br=sorted({0,1}|{crossing(i,z) for i in range(3) for z in th})
    def digit(i,u):
        return next((j for j,z in enumerate(th,1) if v(i,u)>=z),0)
    pieces=[(tuple(digit(i,F(1,2)*(a+b)) for i in range(3)),b-a)
            for a,b in zip(br,br[1:])]
    total=0
    for row in product(range(4),repeat=3):
        lo,hi=0,1
        for i,b in enumerate(row):
            for j,z in enumerate(th,1):
                x=crossing(i,z)
                if (b>0 and b<=j)==(t[i]>0):
                    lo=max(lo,x)
                else:
                    hi=min(hi,x)
        total+=max(0,hi-lo)
        assert total==sum(p for r,p in pieces if r<=row)
    assert total==1
    print(len(pieces),len(set(r for r,p in pieces)),total)

cdf((F(3,4),F(3,4),F(3,2)))
cdf((F(5,4),F(5,4),F(1,2)))
for q,d in [(128,5),(131,5),(256,7)]:
    L=(q**d-1)//(q-1)
    C=q**(d-1)+1
    lam=F((L-1)**2,L*C-1)
    assert 1<=lam<=F(L,C)<=F(3,2)
    assert F(4,q*q)+F(4,q)+F(3,5)+F(1,24)+F(4,3*q)<F(3,4)
    assert F(1,12)+F(4,3*q)<F(7,48)
print("three parameter checks")
```

```text
1 1/2 1/3 2/9
1 1/2 1/3 5/18
2 2 1
1 1 1
three parameter checks
```

## Formal scope and remaining action

I checked the declaration scopes against the preceding comparisons and the saved exits below. Each row gives the `Statement.` module suffix, `MinimaxTesting.` declaration suffix and the original command and replay log. The command is `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.<declaration>` with `f1` in place of `theorem` on the first row. See [environment](../ENVIRONMENT.md) for Lean 4.37.0-rc1, Mathlib, Lean4Lean and the toolchain setup. Verification is confined to the recorded declarations, with axiom audit limited to `propext`, `Classical.choice` and `Quot.sound` and successful replay in both kernels. Use the [board](../BOARD.md) for the separate clean validation status. Computation passed its first replay during this review.

| Module | Declaration | Revision and replay |
| --- | --- | --- |
| [Formal](../../Statement/Formal.lean) | `mixtureProof` | Source `39492f2`, [replay a0bfb55](../logs/f1-a0bfb55.log), [clean 9b2858b](../logs/clean-f1-9b2858b.log) |
| [Exponents](../../Statement/Exponents.lean) | `Transfer.comparison` | [9b2858b](../logs/comparison-9b2858b.log) |
| [Realization](../../Statement/Realization.lean) | `Realization.realize_rates` | [c815492](../logs/rates-c815492.log) |
| [GapRecovery](../../Statement/GapRecovery.lean) | `Gap.recovery` | [722fa9d](../logs/gap-722fa9d.log) |
| [Synthesis](../../Statement/Synthesis.lean) | `FourierTests.synthesis` | [01d1a31](../logs/synthesis-01d1a31.log) |
| [Precision](../../Statement/Precision.lean) | `Precision.results` | [2c59026](../logs/precision-2c59026.log) |
| [Certified](../../Statement/Certified.lean) | `Experiment.certified` | [119f6cb](../logs/clean-certified-119f6cb.log), [replay 18ee791](../logs/certified-18ee791.log) |
| [RateAndOracle](../../Statement/RateAndOracle.lean) | `rateAndOracle` | [4a2bb88](../logs/clean-rate-oracle-4a2bb88.log), [replay f2b5fa1](../logs/rate-oracle-f2b5fa1.log) |
| [Streaming](../../Statement/Streaming.lean) | `streaming` | [e6d5475](../logs/streaming-e6d5475.log) |
| [CostObstruction](../../Statement/CostObstruction.lean) | `costObstruction` | [e6d5475](../logs/cost-obstruction-e6d5475.log) |
| [Computation](../../Statement/Computation.lean) | `computation` | [4639118](../logs/computation-4639118.log) |

The next necessary step is to audit and verify `MinimaxTesting.execution` in [Statement.Execution](../../Statement/Execution.lean), joint target `33ce96d`, then inspect the independent replays and the scope of the actual write-up. In particular require explicit access costs and a distinction between the estimator's success event, the pilot without a scale and the promised finite guarantee. A22-B, I, G and the continuous-integrand reduction are optional extensions. If deterministic polynomial evaluation at a common positive scale becomes a separate goal, revisit I12 and I18 with correlated embeddings, preserving the full arbitrary unary access and checking the required **coarse** interval on both inputs. The restricted impossibility statements cannot close that question. This interim review cannot replace the final independent referee.
