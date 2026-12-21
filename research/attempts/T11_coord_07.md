# Attempt record


## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T11_coord_07 / T11 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | f47941a48e5a4eb3ef7af41b0ca5de69f1d025eae8147c58489aae94781f6ba4 |
| Exact question and method | Bound the error probability for one proposal vector per iteration by pathwise regret and elementary finite martingale moments. |
| Dependencies and their verification status | T10 finite optimization and A8 suggestion, T2 and T9. Independent audit needed. |

## Claims

**T11-F, sketch.** Let M be positive and $0<\eta\le1$. Take a distribution π on D nonnegative vectors $z_j\in\mathbb R^M$ and set $F(v)=\sum_j\pi_j h_v(z_j)$, $P=\sup_v F(v)$, with the normalized score of [T9](T9_coord_05.md). Use the smoothing and pulled gain of [T10](T10_coord_06.md) at each individual sample. Assume a fixed map $G(w,j)$ with all entries in $[0,M/\eta]$, within η coordinatewise of that single-vector gain. Start at uniform weights. At each step draw a fresh index j from π, add $w\cdot G(w,j)$ to a running total and update w proportionally to $w_i(1+\alpha G_i(w,j))$, with $\alpha=\eta^2/M$. If $N\ge1$ and $N\alpha\eta\ge\log M$, the average of these N dot products lies in $[P-6\eta,P+2\eta]$ except with probability at most $2/(N\eta^2)$.

The Lean probability is a finite recursion taking the π-weighted mean of the continuation at each step and a zero-one indicator of a strict violation at time zero remaining. It does not assert that all histories give an accurate output. The recursion defines the probability mathematically. For a sample path, update the current state once per step.

## Derivation and history

On 2026-12-21 followed the fresh-sample suggestion of [A8](A8_methods_01.md) using second moments. Fix a comparator v with $F(v)>P-\eta$. The potential $V(w)=\sum_i v_i\log(w_i)/\alpha$ is nonpositive on the iterates, and starts at $-\log M/\alpha$. By the scaled logarithmic regret inequality and the T10 supporting vectors the current dot product D satisfies
$$h_v(z_j)-3\eta+V(w)-V(w')\le D\le h_{u(w)}(z_j)+\eta.$$
Here $u(w)$ is the smoothed weight. The lower comparison uses the *same* v on every history. The upper comparison can change with earlier draws, since its conditional mean before adding η is at most P. Center each of the two scores at its current conditional mean. The expected square of either accumulated centered sum increases by at most one per step. If the terminal total violates either target then the corresponding centered sum has magnitude at least $N\eta$. Divide the bound $2N$ on the expected sum of their squares by $(N\eta)^2$. The Lean proof maintains both inequalities by induction on the remaining time, including all positivity requirements.

## Tightness and cost

**T11-C, sketch.** With a successful estimate and the T10 input conditions $A/2\le A'\le2A$ and $|A'P-T|\le10\eta A$, scaling the average by $A'$ gives absolute error at most $22\eta A$. Thus $440 M^3\eta\le1$ suffices in T9. This gives all four tests conditionally as in T9, including lower and upper limits and both endpoint memberships on both growth paths when the approvals hold eventually. A single draw of the algorithm can fail. There is no deterministic certificate per execution under the hypotheses of T11-F.

For positive integer $Q=1/\eta$ and rational failure budget $0<\xi<1$, use the larger of the T10 horizon and $\lceil2Q^2/\xi\rceil$. There are N calls to a fresh vector sampler and N update steps. The rational comparisons of T10-C need just one vector at a time and no averaging over the input distribution for the individual gains. A single rounding to ticks $1/(2Q)$ is enough. Charge the encoding length of ξ to L, including the division to select N. For the same definitions of h and B, taking L to cover that length, one input vector and Q, an upper bound outside the sampler is $O(N(L+M^2+Mph)B^2)$ bit operations with $O((L+M+N)B)$ bits of memory. On $Q=O(M^3)$ the horizon is $O(M^{10}\log(2M)+M^6/\xi)$. For fixed γ this is $O(e^{10n\gamma}(1+n\gamma)+e^{6n\gamma}/\xi)$ on the exponential grid and $O((n\gamma)^{10}\log(2n\gamma)+(n\gamma)^6/\xi)$ on the linear grid eventually. All work still depends on the sample precision and cost. T12 investigates the input to the sampler. Neither the finite path probability nor the recursion is proposed as a new analytical formula.

## Audit and verification

[A10](A10_online_01.md) assigned. Development compilation on the pinned environment succeeded at `c812568`. The [joint type](../../Statement/OnlineOptimizer.lean#L10-L23) is `MinimaxTesting.MW.online`, with dependencies [OnlineStep](../../Statement/OnlineStep.lean) and [OnlineTail](../../Statement/OnlineTail.lean). Pending `bash scripts/verify.sh theorem Statement.OnlineOptimizer MinimaxTesting.MW.online` or an exact joint replay including this type. The implementation costs require separate formalization.


## Streaming replay update

2026-12-21. **Proved in the exact joint scope.** This supersedes pending status for the corresponding conjuncts in [MinimaxTesting.streaming](../../Statement/Streaming.lean) at `e6d5475`. The [complete log](../logs/streaming-e6d5475.log) records `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` on the [pinned setup](../ENVIRONMENT.md), propext, Classical.choice and Quot.sound, Lean acceptance, Lean4Lean replay of 53,559 declarations and exit 0. See [W9](W9_optimizer_01.md) for the declaration map. No promotion of informal complexity estimates, executable sampling statements or stronger standalone helper types. The first build failed before audit, as documented in [H1](H1_coord_12.md).
