# Attempt record



## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T12_coord_09 / T12 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | bda399f08df36711baf9fda0ba88a14b0aa822a5655dc91b28ea3f989bc036ff |
| Exact question and method | Replace pair-dependent truncation by a common relative grid of capped densities. Control the score and proposal mass before the two-coordinate convolution. |
| Dependencies and their verification status | T2, T9, T10 and T11. The numerical implementation uses unary bin prefix queries, no conditional densities. |

## Claims and history

All claims are **sketch** pending joint replay. Use $H,G_w,h_w,A,T$ from [T9](T9_coord_05.md) and the mean reference law from [C1](C1_cert_01.md).

**T12-G.** For $0\le\beta\le1$ use the first level in $M,M\beta,\ldots,M\beta^d$ no larger than the input, defaulting to zero. Apply this separately to each one-observation density. Write x and y for the original and rounded product vectors, used only in the comparison proof. Almost everywhere, $0\le y_i\le x_i$ and $\beta^n x_i\le y_i+\delta$, $\delta=M^n\beta^d$. Indeed, either all factors satisfy the lower multiplicative comparison or a dropped factor is at most $M\beta^d$ and all others are at most M. The density cap holds on all sampled coordinates simultaneously.

**T12-I.** Let $Y=\int H(y)$ and $Z_w=\int G_w(y)$ under the product reference, and let $F_w=1-\operatorname{powerIntegral}(w)$ at order $p=M+2$. Then
$$Y\le A,\qquad \beta^n A\le Y+M^2\delta,\qquad Z_w\le F_w,\qquad \beta^n F_w\le Z_w+\delta.$$
For $c x_i\le y_i+\delta$, $c,\delta\ge0$, use the supporting vector for the norm at $w y$ in the expression for $G_w$. Its entries lie in $[0,1]$, so the additive loss after weighting is at most δ. For H apply the same coordinate bound to minima. Apply both comparisons a second time with $y\le x$, then integrate. **The rounded vector need not have unit integral in each coordinate.** Subtracting its integrated norm from one would introduce an extra term. This method retains the actual deficit.

**T12-B.** For integer $J\ge1$, take $\beta=J/(J+1)$ and $d=J b_0$. Then $1-n/J\le\beta^n$ and $\beta^d\le2^{-b_0}$ by Bernoulli's inequality twice.

## Precision and computational scope

**T12-C, sketch outside replay.** If the one-letter overlap of one distinct pair is at least $2^{-b}$, take $L=2^{-bn}\le A$. Use $J=\lceil n/\eta\rceil$ and $b_0=\lceil\log_2(M^{n+2}/(\eta L))\rceil$ for $0<\eta<1$. This gives $A-Y\le2\eta A$ and $0\le F_w-Z_w\le2\eta A$ for every w since $F_w\le A$. The error is uniform in the weights before optimization. There are $d+2$ scalar codes with $d=O((n/\eta)(nb+(n+2)\log M+\log(1/\eta)))$. The joint alphabet can have $(d+2)^M$ slots. Binary indices cost $O(M\log(d+2))$ bits. Preparing the positive levels exactly by successive rational powers costs $O(dB^2)$ bit operations and $O(dB)$ bits with $B=O(1+\log M+d\log(J+1))$. Each query predicate can locate codes by $O(M\log(d+2))$ comparisons given exact local densities. Access to certified integrals of those predicates is additional. For $1/\eta=O(M^3)$ the level bound is $O(n e^{3n\gamma}(nb+n^2))$ and $O(n^4(nb+n\log n))$ for fixed positive γ eventually on the exponential and linear paths respectively. There is no bound depending only on n for arbitrary b.

2026-12-21. [T2](T2_coord_01.md) needed separate ratio tails, a lower bound on the denominator and zero codes. Using the common density grid avoids those divisions before rounding. The new quantization uses one distribution before finite precision. Rounding cumulative probabilities separately for each observed pair can break exact agreement of those distributions. [T13](T13_coord_10.md) must bound each pair contribution against the common original before summing. The four comparisons follow conditionally from T9 only after controlling the remaining numerical and optimization errors. No unconditional computational result follows from this step alone.

## Verification

[A10](A10_online_01.md) reviewed [DensityBounds](../../Statement/DensityBounds.lean) at `56ff11d`, [DensityGrid](../../Statement/DensityGrid.lean) at `74592b9`, [DensityIntegral](../../Statement/DensityIntegral.lean) at `d4a08cd` and [GridBudget](../../Statement/GridBudget.lean) at `416f96d`. The [combined type](../../Statement/Streaming.lean) at `b7dd371` compiles and is queued for `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming`. Arithmetic and sampler complexity are separate.


## Streaming replay update

2026-12-21. **Proved in the exact joint scope.** This supersedes pending status for the corresponding conjuncts in [MinimaxTesting.streaming](../../Statement/Streaming.lean) at `e6d5475`. The [complete log](../logs/streaming-e6d5475.log) records `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` on the [pinned setup](../ENVIRONMENT.md), propext, Classical.choice and Quot.sound, Lean acceptance, Lean4Lean replay of 53,559 declarations and exit 0. See [W9](W9_optimizer_01.md) for the declaration map. No promotion of informal complexity estimates, executable sampling statements or stronger standalone helper types. The first build failed before audit, as documented in [H1](H1_coord_12.md).
