# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T9_coord_05 / T9 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 95c61f5b55cfb4ad91465487d954c7e479aeba58b0c0bb66c0129230cad9ba2d |
| Exact question and method | Formalize a bounded integrand for the T2 importance proposal, unconditional normalization and uniform output error sufficient for all four tests. |
| Dependencies and their verification status | T2 sketch, C1, Synthesis, T8. Algorithmic implementation separate. |

## Claims

| ID | Scope for every admissible n,M and dominating probability μ | Label | Evidence |
| --- | --- | --- | --- |
| T9-G | For every weight w including boundary weights, $0\le G_w(z)\le H(z)$ for all nonnegative z, and $H h_w=G_w$ with the zero convention. | sketch | [Power.normalize](../../Statement/OverlapProposal.lean) |
| T9-A | For the vector of product densities, H has integral A between r and $M(M-1)r$, and the integral of $H h_w$ is one minus the integrated power norm. | sketch | [proposal_mass, proposal_score](../../Statement/OverlapProposal.lean) and C1 |
| T9-P | If $A\le2A'$, $A'\le2A$, $\epsilon\ge0$, $20 M^3\epsilon\le1$ and $|z-T|\le\epsilon A$, then $y=\max(0,z-2\epsilon A')$ passes the P1 comparison, with $1-y\le3(1-r)$. | sketch | [proposal_approved](../../Statement/ProposalPrecision.lean) |

## Derivation and history

On 2026-12-21, formalized the deterministic part of [T2](T2_coord_01.md) at `c4a92e0`. Write $G_w(z)=\sum_i w_i z_i-\|wz\|_{M+2}$, $H(z)=\sum_{i<j}\min(z_i,z_j)$ and $h_w=G_w/H$ with zero on the zero denominator. A row of pairwise minima is bounded above by H, since the off-diagonal symmetric matrix counts each unordered pair twice. Keeping the weighted coordinate corresponding to the **unweighted** maximum inside the norm leaves at most the sum of the other unweighted coordinates, exactly the corresponding row. Nonnegativity follows from the norm versus sum bound. The product densities used for the analysis integrate to one. The deficit therefore integrates to the optimized objective at fixed w before optimization. The total mass identity follows by linearity. Product integrals are used only in this argument.

The radius $2\epsilon A'$ dominates the score error, so $y\le T$. Its loss is at most $5\epsilon A\le r/(4M)$ by C1. Apply P1 to obtain the finite guarantee and both lower and upper logarithmic limits including exact zeros. The same comparison preserves both sets of limiting rates with all boundaries along both growth laws. The original mixture itself satisfies the finite comparison and preserves the error exponents and the endpoint sets. Its success exponent can differ on exponential paths by I3. No success discrepancy occurs on linear paths. The direct comparison of y with B follows from their common square-root bounds.

## Computation and limitations

The formalized identities concern a prospective proposal of density $H/A$ when $A>0$. They do not supply samples or assume that product-space integration is a permitted numerical primitive. Given the vector, H costs $O(M^2)$ operations and the norm $O(M\log M)$ multiplications by powering plus one root, with $O(M)$ storage. On exponential paths the pair sum costs $O(e^{2n\gamma})$ and on linear paths $O((n\gamma)^2)$ for fixed γ. Producing the vector, approximation and statistical error are separate. The clipping step needs just scalar arithmetic after a certified estimate. Arbitrage between exact-zero and positive scales remains as in I4 and C1.

[A7](A7_scope_01.md) observed that this conservative sufficient bound does not follow directly from T2-R's original constants. Keep the original variant as a separate sketch. For the T9 interface set $K=M(M-1)/2$, $\eta=1/(4096 MK)$, $\epsilon=30\eta$. Then $20 M^3\epsilon=(1200/4096)M/(M-1)\le1$ for $M\ge2$. If the T2-R estimates meet their two error tolerances, subtract $60\eta A'$ and clip. This loses at most $150\eta A$. The extra constant affects neither polynomial degrees nor the roles of b, oracle cost and failure probability. There is no verified claim yet that those estimates can be produced efficiently. The next step is [T10](T10_coord_06.md) on optimization from approximate supporting vectors.

## Verification and audit

[A7](A7_scope_01.md) reconstructed the bounds and checked the revised interpretation. Both modules passed direct compilation in the [pinned environment](../ENVIRONMENT.md). The exact [joint declaration](../../Statement/ProposalPrecision.lean#L41) is `MinimaxTesting.Experiment.proposal`. Run `bash scripts/verify.sh theorem Statement.ProposalPrecision MinimaxTesting.Experiment.proposal`. Axiom audit and independent replay pending. No numerical evidence is used.


## Streaming replay update

2026-12-21. **Proved in the exact joint scope.** This supersedes pending status for the corresponding conjuncts in [MinimaxTesting.streaming](../../Statement/Streaming.lean) at `e6d5475`. The [complete log](../logs/streaming-e6d5475.log) records `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` on the [pinned setup](../ENVIRONMENT.md), propext, Classical.choice and Quot.sound, Lean acceptance, Lean4Lean replay of 53,559 declarations and exit 0. See [W9](W9_optimizer_01.md) for the declaration map. No promotion of informal complexity estimates, executable sampling statements or stronger standalone helper types. The first build failed before audit, as documented in [H1](H1_coord_12.md).
