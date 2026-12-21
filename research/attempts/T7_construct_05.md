# T7_construct_05 · Rational simplex grid

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T7_construct_05 (T7) |
| Agent and date claimed | construct, 2026-12-21 |
| Starting revision | `f9dc3911cec5e8101b0548cd85f651a560c336010284e1e48c1f91926919e2ce`. Claim published in `dfaa9ea`. |
| Exact question and method | Floor and renormalize simplex coordinates at integer resolution $N>M$. Prove a finite nonempty grid, cardinality, coordinate domination and optimized score error for every experiment and dominating probability at power $M+2$. |
| Dependencies and their verification status | [PowerFinite](../../Statement/PowerFinite.lean), [PowerTransform](../../Statement/PowerTransform.lean) and the dual result. Independent T7 verification pending. |

Keep the entire arbitrary experiment array fixed as $\gamma>0$ varies along each growth law. Write $E=e_n^\star$, $S=1-E$, $B$ for the full optimized mixture and $T=1-\inf_w F(w)$ for the integrated power converse at $p=M+2$ and a dominating probability $\mu$ as in [T1](T1_construct_01.md).

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T7-A | For each experiment and $N\in\mathbb N$, the grid $G_N$ below is nonempty of cardinality at most $(N+1)^M$. For $N>M$ and each simplex $w$ some $v\in G_N$ has every $v_i\le Nw_i/(N-M)$. | sketch | First four declarations in [WeightGrid](../../Statement/WeightGrid.lean#L21-L72) | Floor identities and finiteness |
| T7-B | For every frozen experiment, every $N>M$, and every dominating $\mu$, $0\le\min_{v\in G_N}F(v)-\inf_w F(w)\le M/(N-M)$. | sketch | [Integrated comparison and grid specification](../../Statement/WeightGrid.lean#L76-L167) | T7-A, power homogeneity and finite comparison |
| T7-C | The stated enumeration and arithmetic bounds hold when the scores and their enclosures are supplied separately. | sketch | Cost discussion below | T7-A |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `dfaa9ea` | Normalize all count vectors and floor each target simplex vector to prove coordinate domination. | Covers all zero coordinates. | The all-zero count vector needs a specified value. | Map it to the uniform vector. Floor witnesses have strictly positive totals. |
| 2026-12-21, `a1a0456` | Use monotonicity and homogeneity before integration and then take infima. | Lean compiler exit 0 after fixing a rewrite under function application. | The additive comparison alone does not ensure all four tests for fixed $N$. | The grid supplies one controlled part of the numerical error in T6. |

### T7-A and B. Derivation

Take all $c\in\{0,\ldots,N\}^M$. When $\sum_i c_i>0$ use the vector $c/\sum_i c_i$. Use the uniform vector otherwise. The grid $G_N$ is the finite image of this nonempty domain. For any $w$, choose $c_i=\lfloor Nw_i\rfloor$. Each $c_i\le N$ and $C=\sum_i c_i\ge N-M>0$. Thus $v_i=c_i/C\le Nw_i/(N-M)$. This argument includes weights on the boundary, with $v_i=0$ whenever $w_i=0$.

For every $u,w$ with $u_i\le c w_i$ and $c\ge0$, nonnegative weighted densities, pointwise monotonicity of $\ell_p$ and positive homogeneity give $F(u)\le cF(w)$. Integrability follows by bounding the norm by $M^{1/p}$ times the sum of weighted densities. Set $s=\inf_w F(w)$, $g=\min_{v\in G_N}F(v)$ and $c=N/(N-M)$. The grid is a subset of the original simplex. For each $w$ the floor witness gives $g/c\le F(w)$, hence $s\le g\le cs$. Since $s=1-T\le1$, this yields $0\le g-s\le M/(N-M)$. The argument does not require an attaining weight for $F$.

### T7-C. Use and cost

The exact proposition concerns discretizing the optimization. One can evaluate $F$ by the [T3 moment transform](T3_construct_02.md), or its finite truncation with the separate errors from [T6](T6_coord_03.md). The grid requires no new sampling-law integrals by itself. At absolute budget $\rho>0$ for the grid, $N=M+\lceil M/\rho\rceil$ suffices. If each candidate score has absolute error at most $\eta$, the minimum of the approximations differs from the exact grid minimum by at most $\eta$. Thus $\rho+\eta$ bounds absolute deviation from $s$.

Enumeration can stream all $(N+1)^M$ count vectors and keep a running minimum, without duplicate elimination or equality testing of arbitrary real weights. Individual integer counts take $O(\log(N+1))$ bits. A common denominator at most $MN$ suffices for each candidate when $N>M$, with the uniform fallback using $M$. The coordinate ratios can remain pairs of integers. Computing the sum takes $O(M\log(MN))$ bit operations per vector. Weights require $O(M\log(MN))$ bits of workspace in addition to score arithmetic. Arbitrary exact score comparisons do not have a unit-cost implementation in this analysis. Minimizing fixed-length dyadic enclosures requires a linear number of comparisons of the chosen bit length. For candidate score work $C_F$ and $b$ bits per endpoint, an upper bound is $(N+1)^M O(M\log(MN)+C_F+b)$ bit operations, with any common per-law preparation cost added once.

## Tightness and cost

| Test | Full mixture compared with $E$ | Power expression and grid | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite guarantee | $1-\sqrt S\le B\le E$ | The continuous power score has additional slack $\sqrt S E/4$. T7 bounds the grid loss by $\rho$. | Choosing $\rho\le E/(8M)$ retains the guarantee. A fixed additive bound cannot certify this uniformly. |
| Error exponent | Both limits agree with $E$ along both growth laws. | Exact power score agrees with $E$ on both paths. The grid requires a relative argument or sufficiently small absolute tolerance. | [T8](T8_construct_06.md) studies relative discretization. |
| Success exponent | Can lose a factor two on exponential paths. Both linear limits are zero. | For $N\ge2M$, $s\le g\le2s\le4S$ suffices for equal lower and upper limits on both paths. | Multiplicative inequality used in T7-B. |
| Both endpoint sets | Both sets coincide for exponential and linear paths, including boundaries. | The exact power result transfers if the additive grid loss tends to zero on each path. | T7-B. Additional relative comparison in T8. |

For $0<\rho\le1$ choose $N=M+\lceil M/\rho\rceil$.

| Quantity | General $n,M$ | Exponential growth | Linear growth |
| --- | --- | --- | --- |
| New grid inputs | No additional law integrals. At most $(N+1)^M$ candidate scores. | $\exp(O_\gamma(e^{n\gamma}(n+\log(1/\rho))))$ scores | $\exp(O_\gamma(n\log(n/\rho)))$ scores |
| Optimization | $M$ integer counts, each from 0 to $N$ | $O(e^{n\gamma})$ counts | $O_\gamma(n)$ counts |
| Work and memory overhead | $O(M\log(MN)+b)$ per score and in streaming workspace outside evaluation | $O_\gamma(e^{n\gamma}(n+\log(1/\rho))+b)$ per score and workspace | $O_\gamma(n\log(n/\rho)+b)$ per score and workspace |

## Impossibility and recovery

No lower bound for other optimization methods follows. Candidate enumeration alone is expensive in $M$ and does not produce a polynomial-time algorithm.

## Independent audit

Pending. This elementary argument uses the frozen simplex and [T1-B](T1_construct_01.md#t1-b-norm-interpolation-and-the-four-tests). A reviewer should check that the nonempty image, floor normalization and infimum inequalities are at the stated scope, and distinguish candidate evaluation from grid construction.

## Formal verification

Revision `a1a0456e7acd021d08064f4db56e2f952c9d2cbc1409637e644d208f407dcfc1`, module `Statement.WeightGrid` in namespace `MinimaxTesting.Experiment`. Lean 4.37.0-rc1, aarch64-unknown-linux-gnu, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| T7-A | [Nonempty](../../Statement/WeightGrid.lean#L38-L40) | `a1a0456`, `powerGrid_nonempty` | Below | Compiler exit 0 | Pending |
| T7-A | [Cardinality](../../Statement/WeightGrid.lean#L42-L45) | `a1a0456`, `powerGrid_card` | Below | Compiler exit 0 | Pending |
| T7-A | [Coordinate domination](../../Statement/WeightGrid.lean#L48-L50) | `a1a0456`, `powerGrid_round` | Below | Compiler exit 0 | Pending |
| T7-B | [Integrated scaling](../../Statement/WeightGrid.lean#L76-L79) | `a1a0456`, `powerIntegral_le_factor` | Below | Compiler exit 0 | Pending |
| T7-B | [Combined theorem](../../Statement/WeightGrid.lean#L123-L130) | `a1a0456`, `powerGrid_spec` | Below | Compiler exit 0 | Pending |

Local log, no compiler output and exit 0.

```sh
source .lake/env.sh
export LEAN_PATH=$(cat .lake/leanpath) LEAN_NUM_THREADS=1
flock .lake/lean.lock lean Statement/WeightGrid.lean -o .lake/build/lib/lean/Statement/WeightGrid.olean
```

Independent replication command for the combined declaration follows. Repeat for any other declarations cited separately. Kernel replay and axiom checks remain pending here.

```sh
bash scripts/verify.sh theorem Statement.WeightGrid MinimaxTesting.Experiment.powerGrid_spec
```

## Outcome

Open for independent audit and replay. The exact optimization error can be combined with the numerical errors in [T6](T6_coord_03.md). The next question is the relative version in [T8](T8_construct_06.md).

## Joint verification on 2026-12-21

**Proved** within the [exact type](../../Statement/Certified.lean#L13-L86) of `MinimaxTesting.Experiment.certified` at `18ee791` with source `119f6cb`. The joint target directly asserts cardinality and nonemptiness for $N\ge4M^2$ and the stronger relative estimates for $N>M$. It uses the grid construction and the additive error argument. The separate all-N intermediate specifications are not being reported as standalone replays.

`bash scripts/verify.sh theorem Statement.Certified MinimaxTesting.Experiment.certified` passed on the [pinned toolchain](../ENVIRONMENT.md). The [log](../logs/certified-18ee791.log) records only `propext`, `Classical.choice` and `Quot.sound`, acceptance by the Lean kernel, Lean4Lean replay of 53,564 declarations and exit 0. Review by [A5](A5_oracle_01.md) and for the cost discussion [A6](A6_exact_01.md). This supersedes the pending status above for this scope. The clean validation and manuscript are tracked on the board.
