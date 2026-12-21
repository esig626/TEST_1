# Finite certificates for minimax identification from individual observations

## Abstract

We give a finite accuracy certificate for a lower bound on the minimax error of identifying one of M arbitrary laws from n independent observations. A single positive pair overlap gives a sufficient precision scale even when the risk is very small. Vanishing of all off-diagonal overlaps characterizes zero risk. For positive risk a finite table of individual-observation moments with certified entrywise errors suffices. We give the size of the raw table, a grid comparison for the optimization, and the resulting stopping rule. The certificate requires access to the moments at the specified accuracy. We give no polynomial running time guarantee.

## Setting and score

Let $n\ge1$ and $M\ge2$. Label i has sampling law $R_i$ on any common measurable space. One measurable randomized rule outputs one label. Write $r=e_n^\star$ for the infimum of its maximum error. The entire optimized mixture converse B in the [frozen problem](../../Statement.lean#L85-L118) allows all mixture weights, a common mixture, and separate orders and directions for each label.

Take a dominating probability $\mu$, write $f_i=dR_i/d\mu$ with infinite values changed to zero on a null set, and put $p=M+2$. The [single-observation Fourier score](fourier.md) T has the following representation for the proof. For simplex weights w let
$$F(w)=\int\left\|\left(w_i\prod_{a=1}^n f_i(x_a)\right)_{i=1}^M\right\|_p\,d\mu^n,
\qquad T=1-\inf_w F(w).$$
The finite computation below uses only individual-observation integrals. The mean $\bar R=M^{-1}\sum_i R_i$ always dominates all the laws. For this choice $\sum_i f_i=M$ and all $f_i\le M$ almost everywhere.

Call an output y acceptable here when
$$1-\sqrt{1-r}\le y\le r,\qquad 1-y\le3(1-r).$$
We call y [approved](../../Statement/ScorePrecision.lean#L12-L13) when there is an admissible experiment with these same $n,M,r,B$ and Fourier score t satisfying $0\le t-y\le r/(4M)$. In particular it suffices to check this margin using the current experiment and $t=T$.

The verified transfer theorem applies when approval holds eventually along the chosen growth law. Ignore any initial indices with $n<1$ or $M<2$. Along both $M=\lceil e^{n\gamma}\rceil$ and $M=\lceil n\gamma\rceil$ at every $\gamma>0$, the lower and upper error exponents and the lower and upper success exponents agree with those of the minimax risk r and success $1-r$, using $-\log 0=+\infty$. Both sets of rates giving convergence to zero and to one agree, including boundary membership. This holds for a fixed arbitrary array of experiments indexed by admissible cells $(n,M)$, with the same array when varying $\gamma$.

## Theorem 1. Zero risk and the scale of an enclosure

Set $d_{ij}=\int\min(f_i,f_j)\,d\mu$ and $A_{ij}=\int\sqrt{f_if_j}\,d\mu$. Then $r=0$ precisely when all off-diagonal $d_{ij}$ vanish, equivalently when all off-diagonal $A_{ij}$ vanish. In this case $B=T=0$. For every distinct pair,
$$r\ge L_{ij}=\max\left\{\frac{d_{ij}^n}{2},\frac{1-\sqrt{1-A_{ij}^{2n}}}{2}\right\}.$$
For any enclosure $|z-T|\le\delta$ put $y=\max(0,z-\delta)$. If $(16M+4)\delta\le L_{ij}$, the stopping test $8M\delta\le y$ holds and y is approved and acceptable. A sufficient precision condition, given integers $a,b\ge0$, is
$$2^a\ge32M+8,\qquad d_{ij}\ge2^{-b},\qquad \delta\le 2^{-(a+bn)}.$$

**Proof.** The overlap D of the two product densities satisfies $d_{ij}^n\le D\le2r$ and $A_{ij}^{2n}\le D(2-D)$. The former uses the product of the individual minima and the binary comparison. The latter applies Cauchy–Schwarz to the square roots of the minimum and maximum. These yield the displayed lower bound. In the other direction some row of the d matrix has off-diagonal sum at least r, and the same holds for the matrix of $A_{ij}^n$. These comparisons give both zero criteria. Since $T\ge r/2$ and $y\ge T-2\delta$, the scale condition implies the stopping inequality. The enclosure theorem then gives approval and the two accuracy inequalities. The dyadic condition uses $L_{ij}\ge 2^{-bn}/2$.

Exact detection of the zero case is a separate information requirement. Arbitrary positive additive precision at finitely many probes has a [verified limitation](precision.md).

## Theorem 2. Finite weights

Normalize each integer vector in $\{0,\ldots,N\}^M$ by its sum, using uniform weights at the all-zero vector. Write $G_N$ for the resulting grid and $Y=1-\min_{w\in G_N}F(w)$. For $N>M$,
$$\frac{N}{N+M}T\le Y\le T,\qquad 1-Y\le\frac{N}{N-M}(1-T).$$
For $N\ge4M^2$ the grid is nonempty with at most $(N+1)^M$ points, Y is approved and acceptable, and
$$1-\sqrt{1-B}\le Y\le1-(1-B)^2.$$

**Proof.** Flooring the coordinates of $Nw$ and normalizing gives coordinatewise upper bounds $Nw_i/(N-M)$. Monotonicity and homogeneity of the norm bound the integrated norm. Ceilings instead give lower bounds $Nw_i/(N+M)$. Apply this comparison to the deficit of the norm from the sum of its nonnegative coordinates. That deficit is homogeneous and increasing in each coordinate by the triangle inequality. The two arguments bound the two sides separately. The verified grid comparison at the stated resolution gives the approval margin, and the accuracy tests follow.

## Theorem 3. A finite moment enclosure

Use $\mu=\bar R$, $g_i=\min(f_i,M+1)/(M+1)$ and $C=(M+1)^n$. Set $P_0=0$, $P_{k+1}(s)=P_k(s)+(s-P_k(s)^p)/p$. Write $D=\deg P_k$ with degree zero for the zero polynomial, $a_j=[s^j]P_k$ and $H=\sum_{j=0}^D|a_j|$.

The raw table has $\sum_{j=0}^D M^j$ slots, indexed by ordered label strings c of length j including the empty string. Each slot asks for a number $v_{jc}\in[0,1]$ within $\rho$ of
$$m_{jc}=\int\prod_{l=1}^j g_{c_l}(x)^p\,d\bar R(x).$$
Set
$$z=1-C\min_{w\in G_N}\sum_{j=0}^D a_j\sum_c\left(\prod_{l=1}^j w_{c_l}^p\right)v_{jc}^{\,n}.$$
For $N>M$, $\rho,\eta\ge0$ and $p\le k\eta^p$ one has
$$|z-T|\le\delta=\frac{M}{N-M}+C(\eta+Hn\rho).$$
Every positive target radius admits finite N and k and positive $\eta,\rho$ meeting the conditions with $\delta$ at most the target. With the dyadic target in Theorem 1 the lower endpoint is therefore approved and acceptable.

**Proof.** The polynomial iterates increase from below toward the pth root on $[0,1]$. Summing their increments bounds the residual by $p/k$ for positive k. The pth power of the root error is at most that residual. Expanding the polynomial into ordered strings and using independence gives the displayed powers of the individual moments. Perturbing each moment changes its nth power by at most $n\rho$. At each degree the nonnegative weight products sum to at most one. The uniform error thus passes through the finite minimum. Rescaling and adding the grid error gives the stated radius. Choose the grid, root tolerance and then polynomial index before selecting the moment precision, since H depends on that index.

## Verification map

All three theorems use [the joint declaration](../../Statement/Certified.lean#L13-L86) `MinimaxTesting.Experiment.certified`, source `119f6cb`, replay `18ee791`. See the [audit and replay excerpt](../logs/certified-18ee791.log) and [complete output](../logs/certified-18ee791.log.gz). The first three rows identify components of this dependency graph. The last row gives the transfer theorem and its separate replay.

| Result | Lean components in the namespace MinimaxTesting |
| --- | --- |
| Theorem 1 | [Experiment.overlapCertificate](../../Statement/Certificate.lean) and [Experiment.stopped](../../Statement/Certificate.lean) |
| Theorem 2 | [Experiment.powerGrid_relative](../../Statement/WeightGridRelative.lean), [Experiment.powerGrid_approved and powerGrid_tests](../../Statement/WeightGridTests.lean) |
| Theorem 3 | [Power.momentSlots_card](../../Statement/FiniteMoments.lean), [Power.slot_unit](../../Statement/MomentPrecision.lean), [Experiment.finite_error, finite_budget and finite_stop](../../Statement/FiniteEvaluation.lean) |
| Score identity, approval and asymptotic transfer | [FourierTests.synthesis](../../Statement/Synthesis.lean) at `01d1a31` with [replay](../logs/synthesis-01d1a31.log) |

The grid and slot counts describe a finite construction. They give no bound on the cost of integrating an arbitrary input law. The polynomial required for the moment enclosure can have very high degree.
