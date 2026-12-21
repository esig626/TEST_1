# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T19_coord_13 / T19 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 0aec0c36ca779f363ab1f932aa0051a3c6b3eac7c6a5c14e86a20fd57a6de8cc |
| Exact question and method | Give polynomial integer choices of the grid, prefix precision, rational gain resolution and optimizer horizon for a stated positive scale. Combine T13–17 and one-letter overlap. |
| Dependencies and their verification status | T12 grid budget, T13–16 sampler and T17 GainRound at 4c73fef. C1 certified bounds. |

## Claims and history

All new claims are **sketch** pending the joint replays. The following budgets apply to every frozen cell with arbitrary sampling laws and fixed deterministic cumulative replies independent of the draws. Set $\ell(v)=1+\lfloor\log_2 v\rfloor$ on positive integers, $\ell(0)=1$. Fix a positive integer K. In the zero case test all the one-letter overlaps as in [C1](C1_cert_01.md) and return zero. Otherwise let some off-diagonal overlap be at least $2^{-b}$.

**T19-P.** Take
$$Q=440M^3,\quad\eta=1/Q,\qquad J=nQ,\qquad\beta=J/(J+1),$$
$$u=\ell(Q)+(n+2)\ell(M)+bn,\qquad d=Ju,\qquad
s=\ell(6n)+M\ell(d+2)+u.$$
Use all grid codes up through index d plus the discard code. Use the absolute tolerance $2^{-s}$ for the one-observation prefix probabilities and exact endpoints. Then $M^{n+2}\beta^d$ and $6n(d+2)^M M^{n+2}2^{-s}$ are both at most $\eta A$, and $1-\eta\le\beta^n$. Indeed, $v\le2^{\ell(v)}$ and $\beta^J\le1/2$. Also $2^{-bn}\le A$ by counting both orientations of the witnessing pair and integrating the product of minima. No product query is used for these choices.

**T19-N.** Use the rounded gains of [T17](T17_gain_01.md). For $N=M^2Q^3+2KQ^2$, $N\eta^3/M\ge\log M$ and $2/(N\eta^2)\le1/K$. [T16](T16_coord_11.md) gives failure probability at most $1/K$ under ideal independent draws. The theorem applies to arbitrary encodings and replies satisfying the mathematical assumptions. Efficient access in the algorithm uses the pair-first encoding of [T14](T14_convolution_01.md) and fixed dyadic replies. [T21](T21_coord_14.md) accounts for capped random draws. A predetermined stopping point avoids pretending that the unknown optimizing score can be checked during the algorithm.

## Tightness, access and cost

Each successful outcome passes the finite comparison and the success-factor bound. A cellwise probability cannot be substituted for a universal quantifier over rates. [T22](T22_allcells_01.md) addresses joint confidence, both lower and upper error and success exponents, both sets of rates, their boundaries and sample sets. The exact comparison and the separate gap for the full scalar mixture remain those of [W4](W4_coord_04.md) and [W3](W3_coord_03.md).

For the stated oracle one may ask for error $2^{-s-1}$, round to the nearest multiple of $2^{-s}$, clip to $[0,1]$ and fix both endpoints. The oracle integrates predicates computed from the joint density vector on one observation. If the nonzero scale is unknown, one may use a separate exact zero flag, then refine certified overlap enclosures to obtain a positive lower endpoint. The scale b can be arbitrarily large, even within a single cell. Without that flag or an equivalent promise one cannot in general do this by finite positive-precision queries alone. See [I4](I4_precision_01.md).

The following operation estimates are sketches outside the arithmetic conjunction. Put $I=1+M\ell(d+2)$ and $S=1+nd$. The number of scalar prefix calls is at most $2M(M-1)(d+1)^2+NnI$ using cached block endpoints. The tables store $O(M^2(n+1)S^2)$ numbers and require $O(M^2(n+1)S^2(d+1)^2)$ arithmetic steps. There are M simplex weights, M nonnegativity constraints and one normalization. Charge gain and integer arithmetic separately as in [A13-C](A13_arithmetic_01.md#a13-c-cost-scope-and-recovery), which gives the full work and memory bounds, and [T17](T17_gain_01.md) for the integer formulas. These tables grow with n. The analytically bounded formula is the Fourier transform in W4. Its continuous law-dependent input can require infinitely many scalar values. No cost has been hidden in an assumption that arbitrary one-observation integrals are computable.

| Budget | Fixed $\gamma>0$, exponential grid | Fixed $\gamma>0$, linear grid |
| --- | --- | --- |
| d | $O(n^2 e^{3n\gamma}(b+n))$ | $O(n^5(b+\log n))$ |
| s | $O(n(b+n)+e^{n\gamma}\ell(d+2))$ | $O(n(b+\log n+\ell(d+2)))$ |
| N | $O(e^{11n\gamma}+K e^{6n\gamma})$ | $O(n^{11}+Kn^6)$ |
| Prefix calls | $O(e^{2n\gamma}(d+1)^2+NnI)$ | $O(n^2(d+1)^2+NnI)$ |
| Outside-oracle work and memory | Polynomial in $e^{n\gamma},n,b,K$ | Polynomial in $n,b,K$ |

## Verification and audit

Local compilation succeeded on the [pinned setup](../ENVIRONMENT.md). The initial rewrite of the denominator powers expanded the wrong factor. Explicit bases and casting lemmas fixed elaboration. [A13](A13_arithmetic_01.md) independently reconstructed T19 and checked examples. The exact target is [MinimaxTesting.arithmetic](../../Statement/Arithmetic.lean) at `19a2407`, reproducible via `bash scripts/verify.sh theorem Statement.Arithmetic MinimaxTesting.arithmetic`. Also eligible for a larger joint replay preserving that type. Axiom check and both replays pending.

| Claim | Exact declarations in MinimaxTesting.Prefix | Revision |
| --- | --- | --- |
| P | [width_bounds, level_bits, answer_bits, grid_bits](../../Statement/SamplingBits.lean) | `dfcd81b` |
| P,N | [scale_lower, no_pair, steps_bound](../../Statement/SamplingScale.lean) | `bcc3188` |
| N | [budget](../../Statement/SamplingBudget.lean) | `bcc3188` |

Local arithmetic identities apply to real-valued vectors or integer encodings as specified by each conjunct. No claim of unconditional deterministic polynomial evaluation or general impossibility.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
