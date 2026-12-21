# V4 — Fresh review of the Fourier manuscript

[Board](../BOARD.md) · [Manuscript](../manuscripts/fourier.md) · [Author record](W4_coord_04.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V4_referee_04, independent validation of W4 |
| Agent and date claimed | fourier_referee, 2026-12-21 |
| Starting revision | Board at `b8d20b3`, manuscript `754c56b`, proof source `01d1a31` |
| Exact question and method | Reconstruct and challenge every argument of W4, compare with the frozen formulation, formal statements, replay logs and primary sources. Recheck any revised claims. |
| Dependencies and their verification status | [Synthesis](../logs/synthesis-01d1a31.log) passed the axiom audit and both kernels. Independent review of scope completed at `c0917dd`. Coordinator handles clean rerun. |

## Claims

This is a referee report on [W4-F](W4_coord_04.md). The labels refer to previously verified results. Write $r=e_n^\star$, $S=1-r$, $B$ for the frozen mixture, $T$ for the explicit Fourier score, $p=M+2$ and $a=1-1/p$.

| Claim ID | Statement and scope | Label | Dependencies |
| --- | --- | --- | --- |
| W4-F, Theorem 1 | Every legal experiment and every dominating probability give $ar\le T\le r$, $1-\sqrt S+\sqrt S\,r/4\le T$, $S\le1-T\le\min(S^a,M^{1/p}S)\le2S$ and $1-\sqrt{1-B}\le T\le1-(1-B)^2$. | proved | F1, T4, T5, X2 |
| W4-F, Theorem 2 | For one fixed array, each positive rate and both ceiling laws, $r,T$ have the same convergence tests at every real limit, $B$ at both endpoints. Both extended exponent pairs match for $r,T$, the error pair also for $B$. | proved | X1, X2 |
| W4-F, Theorem 3 | Any unit-interval sequences on countably many distinct pairs of law and positive rate are simultaneously realizable on $\mathbb N$, eventually along each path after multiplication by $1-1/M$. | proved | R1 |
| W4-F, Theorem 4 | For every $\varepsilon\in[0,1]$, the two [displayed tests](../manuscripts/fourier.md#theorem-4-finite-sample-tests) bracket the actual sample sets and their permanent versions. | proved | X2 |
| W4-F, Theorem 5 | Every certified lower endpoint $y=\max(0,z-\delta)$ with $\lvert z-T\rvert\le\delta$ and $8M\delta\le y$ has $1-\sqrt S\le y\le r$ and $S\le1-y\le3S$. Eventual compliance transfers both exponent pairs and both endpoint limits. | proved | P1 |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `b8d20b3` | Submitted claim | Published at `18ee791` | Review pending | No verdict yet |
| 2026-12-21, `754c56b` | Reconstructed the arguments and traced the formal statements | Requested changes to the abstract, Fubini bound and declaration names | The abstract omitted growth when claiming preservation of every limiting error. It also suggested uncountably many queries were necessary. | The five precise theorem statements survived review. |
| 2026-12-21, `c0917dd` | Reviewed the diff and reread the manuscript against the proof source | Accepted | All objections resolved | Proof modules unchanged |

## Independent audit

**Experiment and input.** The [frozen definitions](../../Statement.lean#L28-L129) allow arbitrary measurable observation spaces, a common rule normalized at every sample, zero mixture weights, and divergent Rényi integrals. [Cell](../../Statement/FourierTests.lean#L39-L42) existentially packages the space, measurable structure, experiment and dominating probability at each legal cell. The array quantifiers allow all these to vary. A finite uniform mixture of the observation laws always dominates them. The transform uses the joint likelihood vector at one argument. Separate marginal distributions of the likelihoods would lose dependence. No modified order, direction or weight constraint is used in $B$.

**Theorem 1.** With $c=(1+|d|)^{-1}$, the vector of logarithms is finite even on zero-density sets. The change on infinite-density sets agrees with the frozen real conversion. For $u\le0$ the cutoff vanishes identically. Otherwise it has support in the closed ball of radius $\sqrt u$. Even at a simplex vertex, one positive weight ensures that the power root is smooth at every finite vector. A compactly supported smooth kernel has an integrable Fourier transform. Its **modulus** dominates the integrand with the random phase. This permits Fubini without any density or decay assumption on the law of the logarithms. Independence produces $\Phi_d(t)^n$ with the positive phase, paired with the negative phase in $\widehat h$. I checked both signs and the $2\pi$ factor in the pinned Mathlib [transform conventions](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Fourier/FourierTransform.lean#L437-L456) and [inversion theorem](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Fourier/Inversion.lean#L166-L170).

For fixed $w,d$, the sum of the weighted perturbed products has expectation $(1+c)^n$. Replacing $c$ by one gives an integrable majorant with expectation $2^n$ even for unbounded densities. The cutoff is at most one and becomes one pointwise along integers tending to infinity. This computes the supremum over all real $u$. The remaining integrand increases with the perturbation. Sending $d$ through positive integers to infinity gives the unperturbed lower bound as the infimum. This order avoids interchanging two optimizations or requiring convergence uniform in $w$ or $n$.

For a nonnegative vector of maximum $m$ and sum $q$, the sum of its $p$th powers is bounded by both $m^{p-1}q$ and $M m^p$, including $m=0$. Integrating the resulting norm bounds uses $\int q=1$. Lean uses weighted arithmetic and geometric means on $m/\int m$ and $q$ for the same estimate as Hölder. Each weight gives $\int m\ge S$, and using the dual minimizer suffices for both upper bounds. The tangents to $s^a$ and $s^{1/4}$ at one yield the relative comparison and the margin since $a\ge3/4$. The full F1 comparison implies $1-\sqrt{1-B}\le1-\sqrt S\le T\le r\le1-(1-B)^2$. Disjoint supports make the maximum and norm equal, giving $r=T=0$. The argument never assumes mutual absolute continuity.

**Theorems 2 and 3.** The unqualified abstract in the first draft would allow two identical laws and fixed $M=2$. Then $r=1/2$ and the minimum of the fourth norm of a probability vector is $2^{-3/4}$, so the score differs from $r$ even as $n$ grows. The revision specifies the two growing regimes. On each path $0\le r-T\le1/(M+2)\to0$. At the endpoints F1 also gives the squeezes for $B$. For the exponents, ratios bounded by two give scaled logarithms differing by at most $\log(2)/n$ when positive. Zeros coincide within each comparison. [Transfer.decay](../../Statement/Exponents.lean#L16-L22) uses extended values at zero, so arbitrarily many zero rows and oscillating rates are covered.

For prescribed paths, a gap exceeding one in the unrounded counts eventually separates any pair, even across the two growth laws. For each index only finitely many earlier indices compete. Later paths have no priority even if they encounter the same cell. Choosing a common blank of probability $u^{1/n}$ per observation and otherwise revealing the label gives exact risk $u(1-1/M)$ by uniform guessing on the all-blank sample and the pigeonhole bound for any common rule there. This is the cellwise proof in [Realization](../../Statement/Realization.lean#L75-L131). Alternating the two target endpoints over four increasing rates tests simultaneous failure of interval structure. A common starting index across an infinite list is unnecessary.

**Theorems 4 and 5.** Dividing $ar\le T\le r$ by the positive factor where needed gives both reliability implications. For near-certain error, $r\ge1-\varepsilon$ imposes both $T\ge a(1-\varepsilon)$ and $T\ge1-2\varepsilon$. Subtracting the thresholds gives $\varepsilon/p$ and $\min((1-\varepsilon)/p,\varepsilon)$, including both endpoints. Inclusion is preserved by requiring membership for every valid index from the start onward, including the start itself. No monotonicity or bound on the distance between indices follows. The set inclusions are formal. Threshold subtraction and the interpretation of nonempty minima are immediate consequences.

Clipping the lower endpoint preserves $y\le T$ since $T\ge0$. Then $T-y\le2\delta\le y/(4M)\le r/(4M)$. Blind guessing gives $1/M\le S\le\sqrt S$, so the margin absorbs the entire loss and $1-y\le2S+r/(4M)\le3S$. The factor three suffices for success exponents, while $y\ge r/2$ handles errors. At $r=0$ the stopping condition forces $\delta=0$. This is a conditional certificate. No production of the enclosure or empirical computation is claimed.

### Primary sources and differences

* [Eberlein, Glau and Papapantoleon, Remark 3.1 and Theorem 3.2, equation (3.3)](https://arxiv.org/pdf/0809.3405#page=11) give the analogous multidimensional expectation integral in a pricing model. Setting damping and shift to zero and substituting frequency $2\pi t$ matches the normalization. Their alternative (A1′) puts integrability on the Fourier transform of the test function. Imposing (A3) on the law would cause problems with atoms. W4 derives the identity from inversion and independence directly.
* [Sason and Verdú, equations (15) and (21)](https://arxiv.org/pdf/1701.01974#page=5) identify the posterior power norm and maximum for fixed prior weights. Multiplication by the mixture density cancels the posterior normalization wherever it is positive. At zero density the weighted terms all vanish. Their [Theorem 7, equation (135)](https://arxiv.org/pdf/1701.01974#page=17) assumes posterior positivity in (129). Their [equation (165)](https://arxiv.org/pdf/1701.01974#page=21) gives the fixed-weight upper bound on the mean norm by the mean maximum raised to $a$. The manuscript's direct inequalities cover zero coordinates. The optimization for the deterministic-label problem uses F1 separately.

The basic expectation identity and fixed-weight comparisons have precedents. The cutoff and perturbation construction for this minimax score, its simultaneous comparison with the full mixture and the path assignment are separate steps. I found no exact statement of this combination in these references. I make no priority claim.

## Tightness and cost

| Test | Full mixture | Explicit transform |
| --- | --- | --- |
| Every legal cell | $1-\sqrt S\le B\le r$ | Theorem 1 gives the same guarantee with margin and the direct two-sided comparison. |
| Error exponent | Both lower and upper limits agree with $r$ under exponential and linear growth. | The same holds for $T$ in each regime. |
| Success exponent | Under exponential growth the [equal-table result](../manuscripts/mixture-gap.md) allows a factor of two loss. Under linear growth both limits are zero. | Both limits agree with those of $S$ in each regime, including zero under linear growth. |
| Rate sets | Under either law, both endpoint tests agree at every positive rate. | Under either law, the same holds for every real limit, including at boundaries. No single transition is assumed. |

| Quantity | General $n,M$ | Exponential, fixed positive $\gamma$ | Linear, fixed positive $\gamma$ |
| --- | --- | --- | --- |
| Formula | One parameterized single-observation integral with $M$ likelihoods, two $M$-dimensional Euclidean integrals and $O(M)$ summands counting powers as operations | Dimensions grow as $\Theta(e^{n\gamma})$ | Dimensions grow as $\Theta(n)$ |
| Optimization | $M$ sign constraints, one normalization, $M-1$ free weights and two real parameters | $\Theta(e^{n\gamma})$ parameters and constraints | $\Theta(n)$ parameters and constraints |
| Enclosure | $\delta\le y/(8M)$ suffices | $y/(8\lceil e^{n\gamma}\rceil)$ | $y/(8\lceil n\gamma\rceil)$ |

Work and memory for preparing densities, evaluating the joint transform, quadrature, precision and optimization are unbounded by the displayed count in both regimes. The score may vanish. Even though the displayed integration covers all frequencies, continuity of the characteristic function means its values on a countable dense set determine it. The revised abstract avoids inferring any query lower bound.

## Impossibility and recovery

The [scalar-table obstruction](../../Statement/GapRecovery.lean#L27-L48) concerns predictors seeing only the optimized mixture values under exponential growth. The joint single-observation transform retains enough information to match both exponents analytically. No general computational impossibility result follows.

## Formal verification

I compared source `01d1a31912cdc900ff6f8273a8f94041d87ea8f5db9fff3035515855ced43e8c` with the frozen base `0110369` and found no change to the frozen inputs, checksum list, verification scripts or integrity workflow. All existing supporting Lean modules were unchanged through `c0917dd`. I traced the [explicit formula](../../Statement/PowerExplicit.lean#L106-L135) through the [perturbed density definition](../../Statement/PowerFourierTransform.lean#L19-L43), the [power identity](../../Statement/PowerFourierTransform.lean#L138-L178) and the [row comparisons](../../Statement/Exponents.lean#L60-L100). In particular, the formal cell uses the abstract cutoff. Equality to the displayed cutoff is explicit in the proof of the joint declaration.

The following exact types use the prefix `MinimaxTesting.` at `01d1a31`. The joint replay covers the cited dependencies. The full minimum bound in Theorem 1 uses the two inequalities in `Experiment.powerConverse_bounds` inside the dependency closure.

| Result | Module and exact type |
| --- | --- |
| W4-F | [Statement.Synthesis, FourierTests.synthesis](../../Statement/Synthesis.lean#L17-L55) |
| 1 | [Statement.PowerFourier, Power.fourierValue_eq](../../Statement/PowerFourier.lean#L28-L32) |
| 1 | [Statement.PowerExplicit, Power.explicitCutoff_formula](../../Statement/PowerExplicit.lean#L27-L30) |
| 1 | [Statement.PowerExplicit, Experiment.explicitFourierConverse_power](../../Statement/PowerExplicit.lean#L133-L135) |
| 1 | [Statement.PowerFinite, Experiment.powerConverse_bounds](../../Statement/PowerFinite.lean#L65-L68) |
| 1 | [Statement.PowerFinite, Experiment.powerConverse_finite](../../Statement/PowerFinite.lean#L88-L94) |
| 1 | [Statement.PowerScalar, Power.dimension_factor](../../Statement/PowerScalar.lean#L77-L78) |
| 1 | [Statement.PowerScalar, Power.success_margin](../../Statement/PowerScalar.lean#L88-L89) |
| 1 | [Statement.FourierTests, FourierTests.cell_tests](../../Statement/FourierTests.lean#L54-L55) |
| 1 | [Statement.Formal, mixtureProof](../../Statement/Formal.lean#L13-L15) |
| 2 | [Statement.FourierTests, FourierTests.all_limits](../../Statement/FourierTests.lean#L76-L83) |
| 2 | [Statement.FourierTests, FourierTests.fourier_tests](../../Statement/FourierTests.lean#L138-L150) |
| 3 | [Statement.RatePaths, Realization.prescribe](../../Statement/RatePaths.lean#L70-L76) |
| 4 | [Statement.FourierTests, FourierTests.sample_sets](../../Statement/FourierTests.lean#L122-L131) |
| 5 | [Statement.ScorePrecision, FourierTests.enclosure_stop](../../Statement/ScorePrecision.lean#L32-L34) |
| 5 | [Statement.ScorePrecision, FourierTests.margin](../../Statement/ScorePrecision.lean#L15-L16) |
| 5 | [Statement.ScorePrecision, FourierTests.precision_limits](../../Statement/ScorePrecision.lean#L48-L52) |

I inspected the following logs on Lean 4.37.0-rc1, AArch64, with [pinned dependencies](../ENVIRONMENT.md). Each reports only `propext`, `Classical.choice` and `Quot.sound`, acceptance by the default kernel and Lean4Lean, and exit 0.

| Revision | Replication command | Log and declarations checked |
| --- | --- | --- |
| `01d1a31` | `bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis` | [53,521](../logs/synthesis-01d1a31.log) |
| `9b2858b` | `bash scripts/verify.sh f1 Statement.Formal MinimaxTesting.mixtureProof` | [34,981, exact frozen type](../logs/clean-f1-9b2858b.log) |
| `722fa9d` | `bash scripts/verify.sh theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [34,401, separate scalar result](../logs/gap-722fa9d.log) |
| `c815492` | `bash scripts/verify.sh theorem Statement.Realization MinimaxTesting.Realization.realize_rates` | [27,196, related realization result](../logs/rates-c815492.log) |

The initial synthesis log lists a modified A4 record and an untracked `Statement/Precision.lean`. Neither appears in the imports. I performed source and evidence review, with the clean replay assigned to the coordinator.

## Outcome

**Accepted at `c0917dd`.** No outstanding referee objection. The coordinator still needs the clean rerun at `01d1a31` before marking W4 validated. The [broader research question](../BOARD.md#research-avenues) remains open on computation.
