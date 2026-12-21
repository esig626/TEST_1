# C1_cert_01 · Single-observation certificate for zero risk and precision

[Board](../BOARD.md) · [Research brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | C1_cert_01 / C1 |
| Agent and date claimed | cert, 2026-12-21 |
| Starting revision | `64169cbb62abcf0e64c32a3c863cea483313929b6da10521f0efe447531a99e7` |
| Exact question and method | For every frozen experiment and every dominating probability, use one-observation pairwise overlap integrals to characterize zero minimax risk and supply a positive lower scale when risk is positive. Connect this to the P1 enclosure test. |
| Dependencies and their verification status | F1 verified. T2-P/Q motivate the question. T4 and P1 replay and review status are tracked on the board. No numerical integration guarantee is assumed for arbitrary laws. |

## Claims

Use any frozen experiment on any measurable space with $n\ge1$ and $M\ge2$, and any probability $\mu$ dominating the $M$ individual laws. Write $f_i=dR_i/d\mu$ with the frozen real versions, $r=e_n^\star$, $B$ for the full mixture and $t$ for the Fourier score of [T4](T4_construct_03.md). Define the individual-observation quantities

$$d_{ij}=\int\min(f_i,f_j)\,d\mu,\qquad A_{ij}=\int\sqrt{f_i f_j}\,d\mu,\qquad
L_{ij}=\max\left\{\frac{d_{ij}^n}2,\frac{1-\sqrt{1-A_{ij}^{2n}}}2\right\}.$$

The proof also uses $D_{ij}$, the overlap of the two product densities, and $H=\sum_{i<j}D_{ij}$. No input query for $D_{ij}$ or $H$ is required. In [T2](T2_coord_01.md) the latter quantity is denoted by $A$.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| C1-M | The arithmetic mean of the individual laws dominates all of them. Relative to this mean, $\sum_i f_i=M$ and simultaneously every $f_i\le M$ almost everywhere. | proved | [CertificateMean](../../Statement/CertificateMean.lean#L16) | Radon–Nikodym uniqueness |
| C1-O | For every distinct pair, $d_{ij}^n\le D_{ij}\le2r$. Each of $d$ and $D$ has a row with off-diagonal sum at least $r$. Some distinct pair has $(M-1)d_{ij}\ge r$. Also $r\le H\le M(M-1)r$. Risk vanishes iff every off-diagonal $d_{ij}$ is zero. | proved | [CertificateOverlap](../../Statement/CertificateOverlap.lean#L38), [total mass](../../Statement/Certificate.lean#L38) | FormalDual, FormalRules and product integrals |
| C1-A | For every distinct pair, $D_{ij}\le A_{ij}^n$, $A_{ij}^{2n}\le D_{ij}(2-D_{ij})$, $r\ge L_{ij}$ and $r\ge A_{ij}^{2n}/4$. Some row of $(A_{ij}^n)_{ij}$ has off-diagonal sum at least $r$. Risk vanishes iff every off-diagonal affinity is zero. | proved | [CertificateAffinity](../../Statement/CertificateAffinity.lean#L63) | C1-O and product integrals |
| C1-S | At $r=0$ also $B=t=0$ and the exact enclosure passes P1. At $r>0$ there is a distinct pair with $d_{ij}>0$ and a dyadic radius for which every valid enclosure of that or smaller radius passes P1. For any distinct pair the condition $(16M+4)\delta\le L_{ij}$ suffices. In particular $2^a\ge32M+8$, $2^{-b}\le d_{ij}$ and $\delta\le2^{-(a+bn)}$ suffice for natural $a,b$. | proved | [Certificate](../../Statement/Certificate.lean#L76) | C1-O, C1-A, FourierTests and [P1](P1_coord_01.md) |
| C1-C | The conditional oracle and bit costs below concern obtaining the scale only. | sketch | Cost derivation below | A zero flag for termination at zero and certified enclosures when positive |

### Derivation

For C1-M, write the uniform mixture as its own measure with density $\sum_i f_i/M$. Uniqueness gives the sum identity after discarding a common null set. Zero measure of a set under the mean forces every summand to vanish there.

For C1-O, write $p_i$ for the product density. For any common rule $K$ and distinct $i,j$,

$$\min(p_i,p_j)\le p_i(1-K_i)+p_jK_i.$$

Both terms integrate to at most the global error. Take the infimum over rules. The product of the individual minima is pointwise below the minimum of the products and integrates to $d_{ij}^n$. For the reverse estimate use a measurable maximizing rule with equal splitting of ties, either on the entire sample or on the first observation. For any nonnegative scores $g_i$ this rule satisfies $g_iK_j\le\min(g_i,g_j)$ because $K_j$ can be positive only at a maximizing index. The worst row of the resulting error matrix gives each row-sum bound. Each row of $D$ uses a subset of the pairs counted by $H$. The upper bound on $H$ follows by summing $D_{ij}\le2r$. The row bound for $d$ gives the asserted large pair and resolves the all-zero case.

For C1-A the geometric mean integrates on the sample space to $A_{ij}^n$ and majorizes the minimum. For $m=\min(p_i,p_j)$ and $u=\max(p_i,p_j)$, use

$$2sv\sqrt{p_i p_j}\le s^2m+v^2u.$$

With $s=2-D_{ij}\ge1$ and $v=A_{ij}^n$, integration and cancellation give $A_{ij}^{2n}\le D_{ij}(2-D_{ij})$. Inverting this and using $D_{ij}\le2r$ gives both lower estimates. Summing the upper estimates provides the row bound.

For C1-S a valid interval satisfies $|z-t|\le\delta$. Its clipped lower endpoint $y=\max(0,z-\delta)$ satisfies

$$y\ge t-2\delta\ge r/2-2\delta\ge L_{ij}/2-2\delta.$$

Thus $(16M+4)\delta\le L_{ij}$ implies $8M\delta\le y$. The dyadic rule uses only the first term in $L_{ij}$. At positive risk, some $d_{ij}>0$, so sufficiently small dyadic radii exist. At zero use the known exact value zero. Nothing here supplies an exact zero flag from finite additive data.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `121e664` | Claim published. Include an explicit bounded dominator for T6. | [C1-M](../../Statement/CertificateMean.lean) at `a1a0456` | The first compilation needed an explicit sum type and a division identity. | The mean construction applies even to singular and coincident laws. |
| 2026-12-21, `44104fd` | Use the defining decision-rule infimum for the lower bound and maximize on a projection for the upper bound. | C1-O local compiler pass for the pair and row estimates. | Correct the subtraction under the integral and the implicit source measure of the projection. | No minimax attainment for decision rules is used. |
| 2026-12-21, `1684381` | Integrate the quadratic inequality for affinity. | C1-A local compiler pass. | Reduce function application before rewriting the square root of a product. | Both the quadratic and weaker power lower bound hold. |
| 2026-12-21, `7615004` | Sum the sample overlaps and prove the stopping rule with the explicit bit budget. | Combined theorem compiles. | A positive radius at exactly zero does not force a successful test. | An exact zero flag suffices together with a source of arbitrarily fine valid score enclosures. |

## Tightness and cost

The precision certificate is a preprocessing step for the score $y$ from P1. All four comparisons below concern that score with a valid enclosure satisfying C1-S. The lower scale $L_{ij}$ alone is not a proposed replacement score. Fix an arbitrary triangular array of experiments on the entire admissible $(n,M)$ grid. Keep the array fixed across all $\gamma>0$. Evaluate the exponential and admissible linear ceiling paths separately.

| Test | Full mixture compared with $r$ | Certified score compared with the mixture and $r$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B\le r$ | $1-\sqrt{1-r}\le y\le r$ and $1-y\le3(1-r)$. Thus $1-\sqrt{1-B}\le y\le1-(1-B)^2$. | F1, C1-S and P1-M |
| Error exponent | Both lower and upper limits match $r$ for exponential and linear growth. | Both limits match $r$ and $B$ on the exponential path and on the linear path, including exact zeros. | Both scores are between $r/2$ and $r$. |
| Success exponent | On the exponential path either limit can differ from that of the true success as in I3. On the linear path both limits are zero. | On the exponential path both limits match $1-r$. On the linear path both limits are zero. | $1-r\le1-y\le3(1-r)$, P1 precision_limits |
| Endpoint sets | Both sets and all boundary memberships match those of $r$ on each path. | Same for $y$ on the exponential path and on the linear path separately. | P1 precision_limits, conditional on eventually approved scores |

For C1-C assume access to the individual density vector and to certified intervals of width at most $2^{-k}$ around each $d_{ij}$, with dyadic endpoints of $O(k+1)$ bits after clipping to $[0,1]$. Computing densities, the average law and the intervals incurs its actual representation-dependent cost. Use an exact joint zero flag, or exact zero decisions on all unordered pairs. When positive, a flag is unnecessary. Put $d=\max_{i\ne j}d_{ij}>0$ and $b_0=1+\lceil\log_2(1/d)\rceil$. Query every pair at successive widths $2^{-k}$, $k=1,2,\ldots$, until some lower endpoint is at least $2^{-k}$. This happens by $b_0$ because the pair attaining $d$ has lower endpoint at least $d-2^{-b_0}\ge2^{-b_0}$. Take $b=k$ and $a=\lceil\log_2(32M+8)\rceil$. A streaming implementation need only retain a current pair, an interval and counters. Write $p=a+bn$ for the sufficient score precision in bits.

| Quantity | General $n,M$ | Exponential path | Linear path |
| --- | --- | --- | --- |
| Individual integrals and terms | $O(M^2)$ scalar overlaps, optionally as many affinities. No product-space input. | $O(e^{2n\gamma})$ | $O_\gamma(n^2)$ |
| Free parameters and constraints | Discrete scan of pairs. No continuous optimization for the scale. | Same | Same |
| Integral calls at positive risk | $O(M^2 b_0)$ calls through precision $b_0$ | $O(e^{2n\gamma}b_0)$ | $O_\gamma(n^2 b_0)$ |
| Required score precision | $p=O(1+\log M+nb_0)$ | $O_\gamma(n b_0)$ | $O_\gamma(n b_0)$ |
| Scale arithmetic and working memory outside the oracle | With $q=b_0+\lceil\log_2(nM+2)\rceil$, $O(M^2 b_0 q+q^2)$ bit operations and $O(q)$ bits for a binary exponent. Writing a fixed-point threshold adds $O(p)$ bits. | $O(e^{2n\gamma} b_0 q+q^2)$ work and $O(q)$ memory with $q=O_\gamma(b_0+n)$ | $O_\gamma(n^2 b_0 q+q^2)$ work and $O(q)$ memory with $q=O_\gamma(b_0+\log(n+1))$ |

At zero the flag cost remains part of the input model. At positive risk the required precision depends on the row and can be arbitrarily large. The work to obtain the final score enclosure at precision $p$ must be added separately. See [T4-C](T4_construct_03.md) and [T2](T2_coord_01.md) for distinct proposed models. Neither procedure is certified by this attempt.

## Impossibility and recovery

C1 supplies an exact mathematical zero criterion and sufficient positive precision. Whether an input representation supports an exact joint zero decision and arbitrarily accurate certified score intervals is a separate computational question. [I4](I4_precision_01.md) investigates what can fail with only positive additive tolerances. No new impossibility claim is made.

## Independent audit

Pending. Review the projection and tie handling, the asymmetric cross-error estimate, the factor of two in the pair mass, the positive-radius hypothesis and the distinction between an oracle for overlaps and an oracle for score enclosures. C1-C is an analytical cost sketch without Lean verification. There are no empirical numerical claims.

## Formal verification

The combined source revision is `7615004b2171077d6010b2fb91d14e53dd214b7b0135dfe766aa199fe57408dd`. The exact Lean assertion and the declarations it proves are linked below. Local compiler is the pinned Lean 4.37.0-rc1. All four final direct commands produced empty output with exit status 0. The author has run no official verification or independent audit.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| C1-M, C1-O, C1-A, C1-S | [Full conjunction](../../Statement/Certificate.lean#L162) including [stopped](../../Statement/Certificate.lean#L30) | `7615004`, `Statement.Certificate`, `MinimaxTesting.Experiment.overlapCertificate` | Commands below | Direct 0. Official axiom list and both kernel logs pending. | Pending |

Direct compiler commands used after the dependency caches were available.

```sh
source .lake/env.sh
export LEAN_PATH=$(cat .lake/leanpath) LEAN_NUM_THREADS=1
flock .lake/lean.lock lean Statement/CertificateMean.lean -o .lake/build/lib/lean/Statement/CertificateMean.olean
flock .lake/lean.lock lean Statement/CertificateOverlap.lean -o .lake/build/lib/lean/Statement/CertificateOverlap.olean
flock .lake/lean.lock lean Statement/CertificateAffinity.lean -o .lake/build/lib/lean/Statement/CertificateAffinity.olean
flock .lake/lean.lock lean Statement/Certificate.lean -o .lake/build/lib/lean/Statement/Certificate.olean
```

Coordinator replay command for the combined declaration.

```sh
bash scripts/verify.sh theorem Statement.Certificate MinimaxTesting.Experiment.overlapCertificate
```

## Outcome

Open pending the independent derivation, review and official replay of `7615004`. The next mathematical dependency for a terminating deterministic evaluation algorithm is a validated score enclosure procedure at the indicated precision for the stated law access. The bit-cost sketch also needs separate review. No changes to the frozen statement or the full mixture optimization.

## Joint verification on 2026-12-21

**Proved** within the [exact type](../../Statement/Certified.lean#L13-L86) of `MinimaxTesting.Experiment.certified` at `18ee791` with source `119f6cb`. Mean domination, overlap and affinity comparisons and stopping criteria. C1-C remains a cost sketch.

`bash scripts/verify.sh theorem Statement.Certified MinimaxTesting.Experiment.certified` passed on the [pinned toolchain](../ENVIRONMENT.md). The [log](../logs/certified-18ee791.log) records only `propext`, `Classical.choice` and `Quot.sound`, acceptance by the Lean kernel, Lean4Lean replay of 53,564 declarations and exit 0. Review by [A5](A5_oracle_01.md) and for the cost discussion [A6](A6_exact_01.md). This supersedes the pending status above for this scope. The clean validation and manuscript are tracked on the board.
