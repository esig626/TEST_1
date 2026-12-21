# I5_construct_07 · Exact linear queries and quadratic cost

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I5_construct_07 / I5 |
| Agent and date claimed | construct, 2026-12-21 |
| Starting revision | `c522afa805acbbe3a961d775ff8fb33f22391729582780f7d0dcabc6e640593c`. Claim published in `7ecedc5`. |
| Exact question and method | For every finite query count $k$ and $c>0$, construct reliability levels and mixing weights whose quadratic cost is less than $c$ times another cost matching any $k$ linear queries. Preserve an additional scale coordinate during support reduction. |
| Dependencies and their verification status | [I1.3](I1_obstruction_01.md#i13-a-scalar-integral-lower-bound) supplied the idea. The algebraic proof uses the frozen simplex and Mathlib finite-dimensional linear algebra. Review and replay pending. |

This is the algebraic part of a finite-sample obstruction. [I6](I6_binary_01.md) connects the quadratic expression and scalar oracle to the frozen experiments and [I7](I7_coord_04.md) addresses the adaptive quantifiers and recovery. The claims below concern a finite vector of exact real scalar answers.

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I5-A | For all $d,k$ and all probability vectors $w$ of length $d$, any $k$ expectations of functions on the indices are preserved by a probability vector supported on at most $k+1$ indices. | proved | [Sparse reduction](../../Statement/ReliabilitySparse.lean) | Finite-dimensional linear dependence |
| I5-B | For $c>0$ and $2(k+2)<cd$, there are levels $r_i\in[0,1/2]$ and a probability $w$ on $d$ indices such that, for every set of $k$ real functions on the indices, a probability $v$ matches their expectations and $e(w)<c\,e(v)$ for the quadratic expression below. | proved | [Fixed cardinality separation](../../Statement/ReliabilitySeparation.lean#L90-L158) | I5-A, Cauchy–Schwarz and positive geometric scales |
| I5-C | For every $k$ and $c>0$ such a $d,r,w$ exists. | proved | [Unbounded cardinality](../../Statement/ReliabilitySeparation.lean#L160-L171) | I5-B and the Archimedean property |
| I5-D | On the explicit levels and weights below, $\log(1/e(w))=\Theta(d\log d)$ as $d\to\infty$. | sketch | Direct scale bounds below, informal | I5-B construction |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `7621da7` | Separate the definition of $e$ from the experiment realization. | Compiled, shared with I6. | No assertion about the frozen minimax risk in this definition. | Algebra can proceed independently. |
| 2026-12-21, `6bffc26` | Implement support reduction by eliminating one coefficient along a linear relation. | Compiled after correcting coercions of finite sets and sums of functions. | A vector with only $k$ observations omits the scale needed for the diagonal bound. | Add the scale before applying the sparse theorem. |
| 2026-12-21, `b64dd18` | Replace the fixed geometric ratio from I1.3 by $d+2$, bound every off-diagonal term and apply Cauchy–Schwarz. | Compiled after unfolding the reciprocal scale and closing a reflexive inequality. | This changes the lower bound constant and the relation to bit precision. | The ratio between indistinguishable costs is unbounded. |

### I5-A. Sparse reduction

For functions $q_j(i)$, append a coordinate equal to one to the column of answers at each index $i$. Call the resulting column $x_i\in\mathbb R^{k+1}$. The weighted sum $\sum_i w_ix_i$ now includes the total mass. If the current finite index set $s$ has cardinality exceeding $k+1$, take a nonzero relation $\sum_{i\in s}g_i x_i=0$. Change sign if necessary to ensure some $g_i>0$. Set $a=\min_{i\in s,\ g_i>0} w_i/g_i$. Replacing $w_i$ by $w_i-ag_i$ keeps all coefficients nonnegative, preserves the weighted sum and allows removal of at least one zero coefficient. Finite induction gives the required support. This is a direct finite-dimensional proof of the support bound in Carathéodory's theorem.

### I5-B and C. Cost separation

The hidden input is a probability vector on $d$ indices. A query is an arbitrary real vector $q$, with exact answer $\sum_i w_iq_i$. The quadratic target at levels $r$ is

$$e(w)=\sum_{i,j=0}^{d-1}w_iw_j\min(r_i,r_j).$$

Given $c>0$, choose any integer $d>2(k+2)/c$. Put $t_i=(d+2)^{i+1}$, $z_i=1/t_i$, $r_i=z_i^2$, $Z=\sum_i t_i$ and $w_i=t_i/Z$. Every level is positive and at most $1/2$. These choices precede the quantifier over all query vectors. Each diagonal summand at $w$ equals $1/Z^2$. For $i<j$, the corresponding summand equals $t_i/(t_jZ^2)\le1/((d+2)Z^2)$, and symmetry covers $i>j$. Thus

$$\frac{d}{Z^2}\le e(w)\le\frac{2d}{Z^2}.$$

Apply I5-A to the $k$ real vectors and the additional vector $z$. The result $v$ is supported on a set $s$ of at most $k+2$ indices, preserves all the answers and satisfies $\sum_i v_i z_i=d/Z$. The quadratic target includes all diagonal terms with nonnegative other terms. Hence

$$\frac{d^2}{Z^2}=\left(\sum_{i\in s} v_i z_i\right)^2
\le (k+2)\sum_{i\in s}(v_i z_i)^2\le (k+2)e(v).$$

Combining the two displays with $2(k+2)<cd$ gives the strict inequality $e(w)<c\,e(v)$. The proof allows repeated query vectors, zero query vectors and $k=0$. It preserves a scale in addition to the requested $k$ answers. Sparse alternatives may assign zero to some atoms, which is allowed in the frozen simplex.

## Tightness and cost

Use $c=1/2$. A common valid lower bound on $e(w)$ and $e(v)$ is at most $e(w)<e(v)/2$, whereas the finite guarantee at $v$ requires at least $e(v)/2$. In a realization with both costs equal to the corresponding frozen risks, this excludes any successful common answer. Applying this to observation queries requires the access model and proofs of I6 and I7.

| Test | Full mixture versus true risk | Scope of I5 | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite guarantee | $1-\sqrt{1-E}\le B\le E$ by [F1](F1_formal_01.md). | Fixed finite exact linear replies are incompatible with this guarantee for both quadratic costs. | I5-B and C. For a statement about frozen risks also use I6 and I7. |
| Error exponent | Lower and upper limits agree for exponential and linear growth by the finite comparison. | No lower or upper limit is excluded along either growth law. | The intended application uses only $n=M=2$. |
| Success exponent | The mixture may lose a factor two in exponential growth. Both linear limits vanish. | No lower or upper limit is excluded along either growth law. | See [I3](I3_formal_02.md) for the separate mixture obstruction. |
| Both endpoint sets | Both rate sets agree with the true sets under both growth laws, including boundaries. | No rate or boundary membership is excluded for exponential or linear growth. | No array-level claim follows from a fixed sample size. |

For the explicit weights, $(d+2)^d\le Z\le d(d+2)^d$. Together with the diagonal and upper bounds these imply I5-D. The number of bits in each of the rational levels and weights is $O(d\log(d+2))$. I1.3 uses a constant geometric ratio, so its sharper scale estimate would require another upper-bound proof. I5-B only asserts the threshold with $2(k+2)$.

| Quantity | Fixed application at $n=M=2$ | Exponential growth | Linear growth |
| --- | --- | --- | --- |
| Scalar query count | A finite guarantee would require $k+2\ge d/4$, with arbitrary $d$. | No asymptotic lower bound here | No asymptotic lower bound here |
| Formula, parameters and optimization | Allow any $k$ linear probes of $d$ hidden masses and arbitrary processing. $d$ and the levels can be public. | Unrestricted outside the selected cell | Unrestricted outside the selected cell |
| Work, precision and memory | Exact real replies, free arithmetic and unrestricted working memory. A complex reply can be expressed by two reals. | No implication for growing $n$ | No implication for growing $n$ |

## Impossibility and recovery

Only the expectations of the queried vectors and normalization are fixed. The unresolved mass distribution across reliability levels changes the quadratic cost even when the scale $\sum_i w_i z_i$ is retained. Any successful method must distinguish the incompatible inputs for its transcript. Knowing all $d$ singleton masses certainly suffices here by direct substitution, or use $d-1$ of them and normalization. This makes no assertion of minimality. The algebra also allows methods whose scalar budget grows with precision or input description, access to an entire parameterized graph, symbolic law evaluation or randomization with a probability of failure. If a procedure receives an explicit description of a dominating law that itself identifies the hidden weights, this model does not limit that procedure.

## Independent audit

Pending. The key checks are the order of quantifiers, the additional coordinate, support count, strict gap and distinction between this algebraic claim and a realized adaptive oracle. The proof uses the finite-dimensional linear independence bound and finite Cauchy–Schwarz inequality. No new convex hull theorem is claimed.

## Formal verification

The declarations lie in `MinimaxTesting.Reliability`. The definition module `Statement.ReliabilityCost` is at `7621da79d56db72fdee715a7fcc757deac48f6aeea8851ecedb60c3b0170a5b5`, `Statement.ReliabilitySparse` at `6bffc26b26a3440a3978f0d001bb935d9f0b5148c2f72a33e78b50aab42cf556` and `Statement.ReliabilitySeparation` at `b64dd1897aa0ea8b2b2a84455f38b511e97904565e98e9edfcda55333a3d1ff8`. Lean 4.37.0-rc1, aarch64-unknown-linux-gnu, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I5-B | [Quadratic cost](../../Statement/ReliabilityCost.lean#L5-L6) | `7621da7`, `cost` | Below | Compiler exit 0 | Pending |
| I5-A | [One removal](../../Statement/ReliabilitySparse.lean#L16-L19) | `6bffc26`, private `reduce_one` | Below | Compiler exit 0 | Pending |
| I5-A | [Conic reduction](../../Statement/ReliabilitySparse.lean#L52-L55) | `6bffc26`, private `reduce_support` | Below | Compiler exit 0 | Pending |
| I5-A | [Normalized sparse vector](../../Statement/ReliabilitySparse.lean#L65-L68) | `6bffc26`, `sparse` | Below | Compiler exit 0 | Pending |
| I5-B | [Diagonal bound](../../Statement/ReliabilitySeparation.lean#L18-L20) | `b64dd18`, private `sparse_lower` | Below | Compiler exit 0 | Pending |
| I5-B | [Separated coordinates](../../Statement/ReliabilitySeparation.lean#L41-L43) | `b64dd18`, private `cross_term` | Below | Compiler exit 0 | Pending |
| I5-B | [Dense cost](../../Statement/ReliabilitySeparation.lean#L49-L52) | `b64dd18`, private `dense_upper` | Below | Compiler exit 0 | Pending |
| I5-B | [Quantitative threshold](../../Statement/ReliabilitySeparation.lean#L90-L96) | `b64dd18`, `separation_at` | Below | Compiler exit 0 | Pending |
| I5-C | [Arbitrary finite budget](../../Statement/ReliabilitySeparation.lean#L162-L167) | `b64dd18`, `separation` | Below | Compiler exit 0 | Pending |

The final local commands `bash .lake/obj ReliabilityCost`, `bash .lake/obj ReliabilitySparse` and `bash .lake/obj ReliabilitySeparation` returned empty output with exit 0. The wrapper runs the following commands in order for the three modules.

```sh
source .lake/env.sh
export LEAN_PATH=$(cat .lake/leanpath) LEAN_NUM_THREADS=1
for name in ReliabilityCost ReliabilitySparse ReliabilitySeparation
do
  flock .lake/lean.lock lean -o ".lake/build/lib/lean/Statement/$name.olean" "Statement/$name.lean"
done
```

Independent checks should include the following declarations. The private helpers occur in their proof dependencies. The author has not performed the independent axiom and kernel checks.

```sh
bash scripts/verify.sh theorem Statement.ReliabilitySparse MinimaxTesting.Reliability.sparse
bash scripts/verify.sh theorem Statement.ReliabilitySeparation MinimaxTesting.Reliability.separation_at
bash scripts/verify.sh theorem Statement.ReliabilitySeparation MinimaxTesting.Reliability.separation
```

## Outcome

Independent audit and replay remain open. Integrate with [I6](I6_binary_01.md) and [I7](I7_coord_04.md). The lower bound targets a uniform finite number of exact linear answers. It leaves open access to parameterized families and algorithms with costs depending on precision or a positive risk scale.

## Joint verification on 2026-12-21

**Proved** for I5-A, I5-B, I5-C. [Joint type](../../Statement/RateAndOracle.lean) `MinimaxTesting.rateAndOracle` at `f2b5fa1`, target source `4a2bb88`. The intermediate lemmas cited above were checked transitively. The [log](../logs/rate-oracle-f2b5fa1.log) records the invocation `bash scripts/verify.sh theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` using [pinned versions](../ENVIRONMENT.md), the three permitted axioms, acceptance by the default kernel, independent replay of 33,114 declarations and exit 0. The separate mathematical reviews are [A6](A6_exact_01.md) and [A7](A7_scope_01.md). This supersedes pending checks within that exact scope. Other cost estimates remain informal. Clean validation is separate.
