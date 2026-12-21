# X2_coord_02

[Board](../BOARD.md) · [Environment](../ENVIRONMENT.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | X2_coord_02 / X2 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 2389a25a4b1438af31e0d74eea8c7a3ef8e821493ab4422e92a057be7246cbfa |
| Exact question and method | Formalize the law-based Fourier score on both growth grids, all four tests and inclusion of sample-size sets. |
| Dependencies and their verification status | T4, X1, R1 and F1. |

## Claims and comparisons

**X2-F, proved.** For every experiment and every dominating probability, let t be the T5 explicit Fourier converse. It equals the order M+2 integrated power converse. With r the minimax risk, B the entire optimized mixture and f=1−1/(M+2), the [exact finite tests](../../Statement/FourierTests.lean) include

* f r ≤ t ≤ r, 1−t ≤ 2(1−r) and t≥1−√(1−r)+√(1−r)r/4.
* 1−√(1−B) ≤ t ≤ 1−(1−B)². B separately meets the square-root guarantee by F1.

**X2-S, proved.** Fix ε∈[0,1]. At any legal n,M, reliability r≤ε requires t≤ε and is sufficient when t≤f ε. The gap in these thresholds is ε/(M+2). Near-certain error r≥1−ε requires t≥max(f(1−ε),1−2ε), while t≥1−ε suffices. Their separation is min((1−ε)/(M+2),ε). This follows by the weighted arithmetic-geometric mean bound on (1−r)^(1−1/(M+2)) and the success comparison. These conditions hold for arbitrary sample sets and also for their tails under any size function m. Use m(n)=M, ⌈exp(nγ)⌉ or ⌈nγ⌉. See [N1](N1_coord_01.md) for the interpretation of empty sets, first sizes and permanent guarantees. The thresholds need not give the exact qualifying set.

**X2-L, proved.** Fix one array before varying γ. On each grid for every γ>0, extended lower and upper error exponents agree for r,t,B, and success exponents agree for r and t. Both B and t preserve zero and one convergence in both directions, including all boundaries of both sets. In fact |t−r|≤1/(M+2), so t preserves every real limit, including intermediate values and nonconvergence. No monotonicity, fixed measurable space, or choice of a universal threshold is required. [I3](I3_formal_02.md) addresses the separate question about B's success exponent.

## History and cost

2026-12-21. At `e176667` used the T4 Fourier score and the verified X1 implications. The first radial cutoff used a nonconstructively chosen bump, which did not give a term count. [T5](T5_construct_04.md) resolves this issue with an elementary radial transition and pointwise equality of the optimized scores. [Synthesis](../../Statement/Synthesis.lean) exposes the explicit cutoff, all row witnesses, sharper finite bounds, stability and joint grid results. Its formula uses one parameterized single-observation integral, two auxiliary M-dimensional integrals, M weights and two scalars. It has O(M) arithmetic terms with powers counted analytically. Scalar oracle calls indexed by frequency are a continuum. T4-C counts deterministic quadrature, T2 investigates randomized evaluation. Neither algorithm's complexity is proved by this Lean target.

## Audit and verification

[A4](A4_fourier_01.md) independently checked the scope and numerical distinctions. The combined target is [Statement.Synthesis](../../Statement/Synthesis.lean) at `a9c60fd`. Run `bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis`. The compiler accepted the source. The [joint synthesis replay](../logs/synthesis-01d1a31.log) at `01d1a31` passed the permitted axiom audit (propext, Classical.choice, Quot.sound) and both kernels, exit 0. Lean4Lean checked 53,521 declarations. The only unrelated files at launch were an audit note and a separate untracked precision experiment. The cited modules were committed and unchanged. The numerical algorithms are outside this target. No numerical experiment is evidence for these statements.
