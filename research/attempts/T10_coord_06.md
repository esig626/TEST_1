# Attempt record


## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T10_coord_06 / T10 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | b5540f97bf370c91f14f1c78497bc8435b8af229b90c347c75d1a047da23713f |
| Exact question and method | Prove a finite regret inequality and an explicit optimization guarantee for normalized scores with nonnegative supporting vectors. Track gradient precision and work. |
| Dependencies and their verification status | T9 normalized deficit and T2 simulation, access assumptions to state. |

## Claims and history

All claims here are **sketch** pending verification. Let $\pi$ be any distribution on D nonnegative vectors $z_j$ of length M, and let $F(w)=\sum_j\pi_j h_w(z_j)$, with h as in [T9](T9_coord_05.md). There are no assumptions that coordinates are positive or bounded above.

| Claim | Scope | Argument |
| --- | --- | --- |
| T10-S | With $0<\eta\le1$ and $u(w)=(1-\eta)w+\eta/M$, the direction $g(w)$ lies in $[0,M/\eta]^M$, satisfies $w\cdot g(w)=F(u(w))$ and $v\cdot g(w)\ge F(u(v))$ for every v. Also $F(w)\le F(u(w))+\eta$. | [PowerSupport](../../Statement/PowerSupport.lean), [NormalizedOptimization](../../Statement/NormalizedOptimization.lean) and [FiniteOptimizer](../../Statement/FiniteOptimizer.lean) |
| T10-O | Clip an oracle G to the same box and assume coordinate error at most η relative to g for every w. From uniform weights update proportionally to $w_i(1+\alpha G_i(w))$ with $\alpha=\eta^2/M$. For positive N with $N\alpha\eta\ge\log M$, the average of the N current dot products $w\cdot G(w)$ lies in $[\sup F-4\eta,\sup F+\eta]$. | [Multiplicative](../../Statement/Multiplicative.lean), [Optimization](../../Statement/Optimization.lean), [FiniteOptimizer](../../Statement/FiniteOptimizer.lean) |
| T10-C | Rational input and integer $Q=1/\eta$ permit a deterministic implementation polynomial in the explicit input length, N and M. | Arithmetic argument below, outside the replay target |

2026-12-21. The raw gain is $r_i=z_i[1-(x_i/\|x\|_p)^{p-1}]/H(z)$ with $x_i=w_i z_i$, $p=M+2$, and zero quotients interpreted as zero. Hölder gives an upper support tight at w, even when $x=0$. The raw direction need not be bounded uniformly on the simplex. For $w=(0,1)$ and $z=(R,1)$ the first component is R when $R>1$. Evaluate instead at $u(w)$ and pull the coefficients back by $g_i=(1-\eta)r_i+\eta\sum_k r_k/M$ before averaging over j. The cap follows from $u_i\ge\eta/M$, nonnegativity and $u\cdot r=h_u\le1$. The loss of smoothing follows from $h_u\ge(1-\eta)h_w$. Comparing logarithms of weights before and after all steps gives regret at most $\log M$ for the scaled gains with comparator factor $1-\eta$. This uses $\log(1+x)\ge(1-\eta)x$ for $0\le x\le\eta$. The two errors in T10-O need no union bound. G is one function defined everywhere, with deterministic extension to all real simplex points.

## Arithmetic and scaling

For finite rational input, the following is a **sketch**. Write $x_i=u_i z_i$, $S=\sum_i x_i^p$. Return zero on $H=0$. Otherwise $S>0$, and the individual pulled coefficient before averaging has form $C_i-D_i/S^{(p-1)/p}$, where
$$C_i=\frac{(1-\eta)z_i+\eta\sum_j z_j/M}{H},\qquad
D_i=\frac{(1-\eta)z_i x_i^{p-1}+\eta\sum_j z_j x_j^{p-1}/M}{H}.$$
It is at least r precisely when $C_i\ge r$ and $(C_i-r)^p S^{p-1}\ge D_i^p$. Binary search over ticks $0,\ldots,2MQ^2$ of size $1/(2Q)$. Round down individually, average with π and round down again to obtain G. Both roundings together cost at most η. The same comparisons define G away from rational points.

Let $L$ be the total binary input length including all denominators and $h=1+\lceil\log_2(2MQ^3+1)\rceil$. Use $N=MQ^3\max(1,\lceil\log_2 M\rceil)$. Each step multiplies the current unnormalized integer weights by $2MQ^3+$ the final integer tick, discarding the common denominator. These weights use $O(Nh)$ bits each. Form the exact running sum using an unreduced common denominator of $O(N^2 h)$ bits. Clear all input denominators once by their product of at most L bits. Per-sample powers can be taken with common denominators for x, then for $x^{p-1}$ and S. Nested powers need $O(p^2(L+Nh))$ bits, including factors from summation. Thus $B=O(p^2(L+Nh)+N^2 h)$ bits per integer suffice. With schoolbook arithmetic one loose cost is $O((L+ND(M^2+Mph))B^2)$ bit operations and $O((L+DM+N)B)$ bits of memory. The explicit D entries can be prohibitive. No one-observation integral oracle is used after this finite input is supplied.

With $Q=O(M^3)$ as in T9 one gets $N=O(M^{10}\log(2M))$, or $O(e^{10n\gamma}(1+n\gamma))$ and $O((n\gamma)^{10}\log(2n\gamma))$ respectively for fixed positive γ eventually. The work bound then grows as a polynomial in L,D and $e^{n\gamma}$ or $n\gamma$. Neither L nor D is controlled for arbitrary measures by this argument.

## Tightness, verification and outcome

The claimed optimizer addresses one numerical step for each row. No unconditional implication for any of the four tests follows without an input approximation. If a finite proposal has mass $A'\in[A/2,2A]$ and $|A'\sup F-T|\le10\eta A$, T10-O gives error at most $18\eta A$ after rescaling by $A'$. T9 then applies when $360 M^3\eta\le1$, with the same finite conclusion, both lower and upper exponent limits and both endpoint sets including boundaries under both growth laws. The original scalar mixture's success gap is handled separately by I3.

[A8](A8_methods_01.md) reviewed the inequalities, the explicit type and the arithmetic. Development compilation complete at `d375286`. The [exact joint type](../../Statement/ProposalOptimizer.lean) for T9, T10-S and T10-O at `f47941a` is queued for `bash scripts/verify.sh theorem Statement.ProposalOptimizer MinimaxTesting.proposalOptimizer` with [pinned versions](../ENVIRONMENT.md). T10-C remains informal. Next [T11](T11_coord_07.md) investigates fresh samples without enumerating the whole distribution. Input construction and the method's probability of success are distinct issues.


## Streaming replay update

2026-12-21. **Proved in the exact joint scope.** This supersedes pending status for the corresponding conjuncts in [MinimaxTesting.streaming](../../Statement/Streaming.lean) at `e6d5475`. The [complete log](../logs/streaming-e6d5475.log) records `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` on the [pinned setup](../ENVIRONMENT.md), propext, Classical.choice and Quot.sound, Lean acceptance, Lean4Lean replay of 53,559 declarations and exit 0. See [W9](W9_optimizer_01.md) for the declaration map. No promotion of informal complexity estimates, executable sampling statements or stronger standalone helper types. The first build failed before audit, as documented in [H1](H1_coord_12.md).
