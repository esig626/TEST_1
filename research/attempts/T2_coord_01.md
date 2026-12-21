# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T2_coord_01 / T2 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 1cff2e188459d9444087e34abec5f38d1fe1e1e746e0fe0f701cd8c2a9922922 |
| Exact question and method | Investigate polynomial relative evaluation via pairwise importance sampling with discretized log ratios and stochastic optimization. |
| Dependencies and their verification status | T1 power mean sketch or related bounds. Oracle model to specify. |

## Claims

| ID | Label | Scope |
| --- | --- | --- |
| T2-P | sketch | For arbitrary experiments, the power deficit can be averaged using pair-overlap measures on the single-observation likelihood vectors, with polynomially bounded normalized scores. |
| T2-Q | sketch | In the stated scalar integration model a truncated, discretized pair proposal gives uniform additive error at most 10ηA, without enumerating the joint bins. |
| T2-R | sketch | A randomized algorithm can meet the finite and exponent comparisons with specified high probability, in polynomial work in n, M and the scale bits. Deterministic evaluation with the same cost remains open. |

These claims concern numerical evaluation of the exact score in [T1](T1_construct_01.md) and [T3](T3_construct_02.md). A random answer of high confidence is not a certified universal lower bound. No numerical output is used as proof.

## T2-P. A proposal normalized by overlaps

Fix any row n,M. Use the densities fᵢ with respect to the uniform average μ of the single-draw laws, and let aᵢ denote their products **only in this derivation**. Let p=M+2, K=M(M−1)/2. Write r for minimax risk and S=1−r. For a nonnegative vector z write

$$G_w(z)=\sum_i w_i z_i-\|(w_i z_i)_i\|_p,\quad H(z)=\sum_{i<j}\min(z_i,z_j),\quad h_w(z)=G_w(z)/H(z),$$

setting the ratio to zero at H=0. Both numerator and denominator increase coordinatewise and are homogeneous. For G use the triangle inequality for the norm of an increment. The numerator is at most the sum of all zᵢ except the largest by retaining that coordinate in the norm. This is at most H, so the ratio lies in [0,1]. For numerical evaluation one may sum the deficits added at each successive p-norm update, starting at zero. The algorithm uses no decision rule, no product-mixture divergence and no least favourable prior.

Write A for the integral of H(a). By the binary uniform-weight choice in the dual, each pair overlap is at most 2r. By choosing the largest likelihood, r is at most A (charge each false decision to a pair), or use that every weighted deficit from the maximum is at most H. Hence r≤A≤2Kr. With T the power converse,

$$T=\max_w\sum_{i<j}\mathbb E_{R_i^n}[\min(1,Z_j)h_w(Z)],\qquad Z_k=\prod_{l=1}^n(f_k/f_i)(X_l).$$

This identity justifies a simulation on discrete summaries. It follows by homogeneity and support of each pair's minimum on the support of i. Direct Monte Carlo under individual laws could require reciprocal-risk work. The univariate pair tilt below avoids that loss.

## T2-Q. Integral access and precision

Use individual integrals under Rᵢ for likelihood-ratio bins and prefixes of bins in lexicographic order, with deterministic enclosures of requested dyadic width (answer conversion to O(P+1) bits at precision P charged to the oracle) and explicit endpoint conventions. These are predicates on one observation and the density vector. Ratios on {fᵢ=0} may be assigned zero under Rᵢ. Also use one-observation overlaps dᵢⱼ=∫min(fᵢ,fⱼ)dμ. Denote the largest by d. If d=0 all pair overlaps are zero at every n, so return zero. Distinguishing this case requires a zero flag, a promised positive scale on nonzero inputs, or nonuniform termination. This is a genuine limitation under bounded additive queries, see I1.4.

If d>0 use a lower power of two 2^(−b)≤d with b=O(1+log(1/d)). This can be obtained without knowing the exact exponent by increasing absolute precision until the lower endpoint exceeds the enclosure width, then rounding downward. The integral of the product of one-letter minima gives A≥d^n≥L=2^(−nb). Also d≥r/K since each product overlap is at most its single-observation counterpart. These access assumptions charge the cost of computing predicates and enclosures to the integral oracle. They do not assume free density preparation or universal computability of arbitrary measures.

Take η=1/(1024 MK), J=⌈4n/η⌉, a base β=1+1/J and an integer U with

$$2^{-U}\le \eta L/[Kn(M+1)],\qquad U=O(nb+\log(nM/\eta)).$$

For each pair i<j discard a letter if fⱼ/fᵢ<2^(−U) or any fₖ/fᵢ>2^U. Under pair weight min(1,Zⱼ), discarding at least one letter costs at most n(M+1)2^(−U). For the small ratio use domination by Zⱼ and independence, for the large ratios use domination by one and Markov under Rᵢ. Thus the total lost mass is ≤ηA.

For other coordinates replace ratios below 2^(−V) by zero with V=2nU+⌈log₂(8M²/η)⌉. The resulting change in each product is at most 2^((n−1)U−V). The pair coordinates are unchanged and H≥2^(−nU). The absolute changes of G and H are bounded by 2 and K times the largest coordinate change respectively, using the triangle inequality and the Lipschitz property of min. Thus the score changes by at most η. Round every positive ratio down to a power of β. Each aggregated coordinate is reduced by a factor between β^(−n) and 1. Both G and H stay within these factors. The ratio changes by at most β^n−1≤η, and the pair mass factor min(1,Zⱼ) changes relatively by at most η. In particular these errors are scaled by the **original pair mass**, including when the event is very rare.

All exponent bins are integers of absolute value ≤D=2J(V+1), by log β≥1/(2J). Use a separate zero code and discard code. Set coordinate i implicitly to one. Encode j first by a positive-ratio exponent, then each other coordinate by an exponent or a zero code. Even impossible non-discard tuples have this interpretation, because rounding can assign them positive mass. This keeps each j marginal contiguous. Pad to a power of two with at most C=2(2D+4)^M slots, and put the discard code last. For the coding convention, assign all unused slots and the entire padded suffix to discard, using the true cumulative distribution below padding. No index table is stored. Choose

$$P=\left\lceil\log_2(4CKn/(\eta L))\right\rceil+2.$$

At the root use cumulative endpoints 0,1. On any requested interval of the binary tree query the true cumulative mass up to its midpoint to width 2^(−P), round down its clipped lower endpoint on that dyadic grid and clamp it to the two parent endpoints. Each midpoint has error ≤2·2^(−P) by induction and monotonicity of true probabilities. Memoize or use a fixed oracle for consistency. All slot masses are nonnegative with error ≤4·2^(−P), so replacing the distribution of letters costs at most ηL over all pairs in n convolutions for either a bounded score or the pair mass. This avoids the unstable division by tiny conditional probabilities in an attempted direct conditional sampler.

Summing the errors gives uniform discrepancy ≤10ηA in the unnormalized objective for all w and ≤3ηA for total proposal mass A′. This uses no bound on the number of nonempty atoms of the original laws.

## T2-R. Sampling and optimization

Using only the marginal codes for j under each i, convolve their non-discard subprobabilities n times on integer exponent sums. Store each prefix distribution. Weight each terminal sum l by min(1,β^l), and pool all K tables to give A′. Sample a pair and terminal sum from this pooled measure divided by A′. Recursively draw the last exponent conditional on the running sum with probabilities proportional to its marginal mass times the preceding table entry. Draw remaining letter codes conditional on that exponent by binary search within its cumulative interval using the prefix oracle above. Accumulate the vector of exponent sums with zeros absorbing. The accumulated vector alone suffices for all subsequent h evaluations. This samples the approximating normalized measure by the convolution identity. No integral over samples, success maximum, original mixture objective or table of all M-dimensional bins is evaluated.

Shrink the simplex by requiring wᵢ≥η/M. Mixing any optimum with η times the uniform vector loses at most η in normalized expectation by concavity and nonnegativity. On this domain h is concave in w and M/η Lipschitz for the sup norm. Indeed, each weight under a perturbation of size t is bounded by 1+tM/η times its original value. Use monotonicity and homogeneity in both directions. The nonnegative gradient has Euclidean norm ≤M/η by Euler's identity, and the score at H=0 is identically zero.

Use an integer a≥1 with α=2^(−a) and replace logarithms in the sample count by ceiling base-two upper bounds. Take N=⌈(M log(2+4M/η²)+log(4/α))/(2η²)⌉ independent samples for failure budget α∈(0,1). Partition the simplex into cubes of side η²/(2M), net one point per occupied cube. Hoeffding and the union bound give uniform deviation ≤2η except with probability α/2. The net is a counting argument only. Maximize the empirical concave score to additive 4η using projected gradient ascent, averaging the iterates. More explicitly, take B=2M/η, m=⌈4B/η⌉, m² iterations and step 1/(Bm). Gradient Euclidean error ≤η/4 suffices. The squared-distance recursion gives average suboptimality ≤(2B/m+B/(2m))+2η/4, since the domain diameter is at most 2 and approximate gradient norms are ≤B. Computing the final score to η adds one further η. Projection onto the shifted simplex is sorting and rational thresholding. The total error between T and the estimated objective multiplied by A′ is ≤30ηA on the good event. Subtract 40ηA′ and clip to [0,1]. As A′/A differs from one by at most 3η, the answer lies in [T−80ηA,T].

Rational sampling uses integer cumulative weights with common denominators. Draw a uniform integer by rejection, capping repetitions at ⌈log₂(2N(2n+2)/α)⌉ per draw. Each trial succeeds with probability at least 1/2. On a capped failure return zero and count this as failure. This adds at most α/2 to the failure probability. The entire procedure uses polynomial work even on a failed run. No stochastic guarantee here certifies a reported numerical value.

### Bit cost

Here are deliberately conservative estimates. Let H₀=⌈log₂ C⌉ and W=n(P+D⌈log₂(J+1)⌉+1). Each terminal weight has common denominator dividing 2^(nP) times (J+1)^(nD). Pair and marginal summations add at most O(log(KnD)) bits. All log bin boundaries are represented by rational powers of β and dyadic cutoffs. A query uses O(MD log(J+1)) bits for such thresholds or explicit integer exponents. Individual preparation and calls must be charged at their actual cost.

* At most O(KD H₀ + Nn H₀²) prefix queries at P bits suffice by walking to each required endpoint from the root. Overlap preparation adds O(K(b+1)) individual integral calls. A prefix predicate requires O(M) comparisons once the thresholds are computed. A single prefix is a lexicographic comparison on the rounded vector, which can use binary search in O(M log D) comparisons without expanding the C slots.
* Arithmetic on tables takes O(K n² D²) operations and O(K n² D) entries. Sampling adds O(N(KnD+n(D+H₀²+M))) operations plus O(N n c) rejection trials with cap c. For concentration use ideal draws and couple to the capped algorithm until its first capped failure. Storing N accumulated summaries takes O(NM log(nD+2)) bits. It suffices to store one prefix traversal at a time if oracle answers are deterministic.
* Use rational arithmetic for the steps and dyadic rounding of individual gradient coordinates to error η/(8M). For a summary z, the derivative is zᵢ[1−(wᵢzᵢ/‖wz‖ₚ)^(p−1)]/H(z) for H>0. Compute the norm by rational bisection. All positive coordinates are between 2^(−O(W)) and 2^O(W), H≥2^(−O(W)) and the norm is at least η/M times a positive coordinate. On the interval above half this lower bound, the elementary power and division derivatives are bounded by 2^O(p(W+log(M/η))). Hence O(p(W+log(M/η))) fractional bits with a sufficiently large absolute constant give the stated gradient and score precision. For a concrete alternative, use bisection until rational interval arithmetic gives endpoint width η/(16M) for each scalar. The same derivative estimate bounds iterations. Round the individual scores to a common grid before the final average. Exact projected updates with common gradient denominator N times a fixed power of two, a fixed rational step and projection dividing by at most M increase common denominator length by at most O(log M) per iteration after taking the initial fixed common denominator.
* For an explicit loose polynomial bound put Z=2+n+M+K+b+P+D+N+m+⌈log₂(1/α)⌉. Then W=O(Z³), O(Z⁴) bisections suffice per scalar, and all exact integers in a single rational power comparison use O(Z⁶) bits by common denominators. Computing all gradients by repeated multiplication, sorting by insertion, rejection and table construction use at most O(Z¹²) elementary rational arithmetic operations with O(Z⁶) bits each. Even O(Z²⁴) bit operations and O(Z¹²) bits of working memory suffice using schoolbook arithmetic. These deliberately loose estimates exclude oracle internals. With exponential growth replace each M by Θ(exp(nγ)), giving exp(O(nγ)) times a polynomial in n,b,log(1/α). With linear growth M=Θ(nγ), cost is polynomial in n,b,log(1/α) for fixed γ. The scale b need not be bounded by any function of n alone.

## Four tests and limitations

On the success event 80ηA≤r/(4M)≤√S r/4 since S≥1/M. Thus the margin in T1-B gives test 1 for the computed lower bound and also the N1 thresholds. Success is between S and 2S+r/(4M)≤(9/4)S. The discrepancy between both error exponents is at most log(2)/n with simultaneous zeros, and for success at most log(9/4)/n. Thus lower and upper limits agree for either growth law. The square-root comparison preserves both endpoint sets and boundary membership. For a fixed sequence take summable failure probabilities to obtain eventual agreement almost surely. Summing failure budgets over the entire countable grid covers all paths on one event of arbitrarily high probability. None of these probabilistic statements implies deterministic verification on every input.

The **exact** T remains the mathematical object. T1-D proposes a bounded-size function-valued formula. X1 with T3 passed both replays for a different mixed-moment representation. Here the evaluation tables themselves grow with n and precision and do not meet the analytical size target if read as a new formula. I1.3 would preclude a uniformly bounded deterministic number of scalar queries in its specified model. Exact high-confidence evaluation of the full optimized mixture itself is not supplied.

## Attempt history, literature and audit

2026-12-21. Direct sampling fails to control vanishing errors at fixed work. Both coordinator and construct considered the pair proposal. Naively rounding conditional distributions is unstable at small denominators. The fixed cumulative tree resolves this by bounding unnormalized total variation before conditioning. The binary finite-input problem has a deterministic approximation scheme in Bhattacharyya et al., [Theorem 5](https://arxiv.org/pdf/2502.10527#page=4). Its input, objective and computational model differ from this multiway minimax problem. No claim of novelty.

[A3](A3_cost_01.md) challenged the oracle encoding, tail bounds, gradients and cap. This revision adopts its coding, bit and sampling qualifications including the omitted trial cost. All three claims still require Lean statements, proofs, axiom checks and replay. There is no certified numerical experiment and no manuscript. Next investigate exact finite analytical implementation, alternatives to the scale oracle, and deterministic quadrature or a corresponding lower bound.
