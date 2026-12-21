# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T13_coord_10 / T13 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 416f96dc62ab083501d3bb1b099b8a9272f231b09778ba308dec6bf61e96b56d |
| Exact question and method | Construct nonnegative consistent dyadic bin probabilities from finite precision cumulative queries and bound tensor and proposal perturbation. |
| Dependencies and their verification status | T2 per-pair order, T9 proposal, T12 rounded integral control. |

## Claims and attempt history

**T13-L, sketch.** For a distribution $w$ on $C$ ordered letters let $F(j)=\sum_{i<j} w_i$. Fix a reply function $a$ on all prefixes with $a(0)=0$, $a(C)=1$ and $|a(j)-F(j)|\le\delta$ everywhere, $\delta\ge0$. The replies must be fixed independently of the sampling coins. Set
$$G(j)=\frac{a(j)+2j\delta}{1+2C\delta},\qquad v_i=G(i+1)-G(i).$$
The endpoint increment before normalization lies between $w_i$ and $w_i+4\delta$. Thus $v$ is a probability law and $\sum_i |v_i-w_i|\le6C\delta$. Prefix lookups for $v$ take a single lookup for $a$, even if the raw replies decrease. A telescoping comparison, replacing one coordinate at a time, gives
$$\left|\mathbb E_{v^n}f-\mathbb E_{w^n}f\right|\le 6nC\delta B$$
for every $|f|\le B$. Different pair orders may give unrelated approximate laws. [T16](T16_coord_11.md) compares each separately to its true law.

**T13-R, sketch outside the real-valued replay.** Initial target corrected after [A12](A12_sampling_01.md). If $\delta=2^{-s}$ and $a(j)$ is an integer multiple of $\delta$, the corrected masses have common denominator $2^s+2C$. They can be non-dyadic. Exact integer sampling accommodates this. If dyadic outputs are desired, choose $D=2^s-2C>0$, request absolute error at most $1/(2D)$, round to the nearest multiple of $1/D$ and use $\delta=1/D$. The resulting denominator is $2^s$. The error bounds use the actual $\delta$. Impossible slots can get positive mass, so the true overlap must be tested for zero separately.

## Accuracy and cost

For the T12 grid $C=(d+2)^M$, $B=M^n$ and the sum over ordered pairs, take $Q=1/\eta$ a positive integer. If a positive one-letter overlap is at least $2^{-b}$, $L=2^{-bn}\le A$ as in [C1](C1_cert_01.md). With dyadic replies the choice
$$s=bn+\left\lceil\log_2(6nCM^{n+2}Q)\right\rceil$$
makes $6nCM^{n+2}\delta\le\eta L$. This suffices for the prefix term only. A prefix query is the probability of a single measurable one-draw event in [T15](T15_pushforward_01.md). Each correction uses a constant number of operations on $O(s+\log C)$ bits, at most quadratic work in this bit count by schoolbook arithmetic. No extra optimization variables. Enumeration would require $C$ values. [T14](T14_convolution_01.md) gives preparation and repeated query counts for lazy access. The cost of producing a certified oracle answer is external. With $Q=440M^3$, precision grows as $O(bn+n^2+e^{n\gamma}\log(d+2))$ on the exponential grid and $O(bn+n\log n+n\log(d+2))$ on the linear grid at fixed $\gamma>0$. The level bounds are in [T12](T12_coord_09.md).

This does not prove a risk comparison by itself. Test 1, upper and lower limits of both exponents, and both rate sets including their boundaries on both grids still require the successful output comparison of T16 and P1. See [I3](I3_formal_02.md) for the original mixture's separate success exponent gap. No impossibility claim.

## Verification and outcome

Exact statements under `MinimaxTesting.Prefix` are [mass_bounds, law and law_error](../../Statement/PrefixLaw.lean) at `e9fa8d9` with import-only update `e6d5475`, and [perturb and prefix_error](../../Statement/PrefixProduct.lean) at `807b689`. Compiled on the [pinned toolchain](../ENVIRONMENT.md). [A12](A12_sampling_01.md) independently checked errors including decreasing replies, with exact diagnostic code. Await joint verification of T13–16 via `bash scripts/verify.sh theorem Statement.Sampling MinimaxTesting.sampling`. No axiom or replay verdict yet.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
