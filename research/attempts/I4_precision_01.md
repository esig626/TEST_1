# Finite precision and singular experiments

[Shared board](../BOARD.md) · [I1.4](I1_obstruction_01.md#i14-precision-and-recovery-on-the-binary-witness)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I4_precision_01, I4 |
| Agent and date claimed | precision, 2026-12-21 |
| Starting revision | `65ebc5a` |
| Exact question and method | Can any deterministic adaptive procedure terminating after finitely many scalar queries with positive additive tolerances always meet test 1? Study indistinguishability of zero and small common mass with actual frozen risks and single-observation integrals of locations and normalised likelihoods. Quantify necessary precision and sufficient recovery on this family. |
| Dependencies and their verification status | Frozen Statement, F1 (verified), risk construction in Statement.Realization (joint realization verified, individual dependencies to be checked in replay). I1.4 motivates this attempt only. The Lean obstruction uses Realization and the elementary square-root inequality in FormalRules. It has no F1 premise. |

## Claims

All statements fix arbitrary integers $n\ge1$ and $M\ge2$. The observation space is the discrete naturals. Let $E_t$ give label $i$ the single-observation law $t\delta_0+(1-t)\delta_{i+1}$, for every $0\le t\le1$. The original minimax risk is $r(t)=(1-1/M)t^n$ by [reveal_risk](../../Statement/Realization.lean). The six finite claims passed independent audit and replay. Their stated access restrictions are essential.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I4.1 | For every real scalar query defined below the exact value on $E_t$ is affine in $t$. There are no regularity or boundedness assumptions on the integrand. | proved | [reveal_eval](../../Statement/Precision.lean#L110) | Radon–Nikodym integral over each singleton of positive mass |
| I4.2 | Every deterministic procedure with finite dependence at the exact $E_0$ oracle fails test 1 on some $E_t$ and admissible real oracle. With any answer alphabet admitting strictly interior replies, finite dependence at one such $E_0$ oracle precludes even deciding positivity of risk for every $t$ and every admissible oracle. | proved | [no_separation and obstruction](../../Statement/Precision.lean#L231) | I4.1, frozen risk |
| I4.3 | Fix any probability space of seeds, drawn independently of the input and reply table. Suppose finite dependence holds almost surely at one strictly interior $E_0$ oracle and the positive-output event is measurable for every admissible oracle. For every fixed $p>1/2$ the chance of correct positivity classification cannot be at least $p$ on all $E_t$ and admissible oracles. | proved | [randomized](../../Statement/Precision.lean#L442) | I4.1, dominated convergence |
| I4.4 | Fix $t>0$ in the family. A finite determining set at the exact zero oracle of any procedure that separates risk positivity there and on every admissible real oracle at $t$ contains a query with tolerance smaller than its displacement. For probes bounded by one the displacement is at most $2t$, attained by a sign query. | proved | [needed and maximal](../../Statement/Precision.lean#L295) | I4.1, frozen risk |
| I4.5 | On this family, with an exact flag for $t=0$, a bounded scalar query at successively halved tolerances gives a terminating rule for every real admissible oracle. It meets test 1 and $1-z\le2(1-r(t))$. | proved | [recovery](../../Statement/Precision.lean#L407) | Frozen risk, Bernoulli inequality |
| I4.6 | At any $0<t<1$, even restricting all inputs to $0<u<1$, no deterministic predicate with finite dependence at the exact oracle at $t$ decides $r(u)\le r(t)$ on every real admissible oracle. The same holds for $r(t)\le r(u)$. | proved | [boundary](../../Statement/Precision.lean#L498) | I4.1 and strict increase of frozen risk |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `176e94b` | Claim published. Replace the binary perturbation of I1.4 by the existing reveal experiments. | The formula extends to all $n,M$ and every real-valued integrand. | A fixed, externally supplied reference can expose extra information about individual atom masses. | The claim uses the uniform one-observation mixture determined by each experiment. |
| 2026-12-21, `f9dc391` | Formalise stability, sharp displacement, recovery and threshold decisions. | Local Lean pass. | A finite set chosen for one seed cannot directly exclude randomized methods. | Use one family of patched oracles for all seeds and dominated convergence, also checked locally. |

## Impossibility and recovery

**I4.1.** The procedure knows $n,M$ and may know the family. Its only access to the particular laws consists of scalar approximate integrals. With $\mu=M^{-1}\sum_iR_i$, the query $q=(f,\delta)$ for any $\delta>0$ has exact value

$$v_t(q)=\int f\big(x,(dR_i/d\mu(x))_i\big)\,d\mu(x)=t C_q+(1-t)D_q,$$
$$C_q=f(0,\mathbf1),\qquad D_q=M^{-1}\sum_i f(i+1,M e_i).$$

The vector $e_i$ is the $i$th coordinate vector. The likelihood values at atoms of mass zero are irrelevant. Integrability follows from finite support even for integrands with no common bound. Expectations under individual labels are included through multiplication by the corresponding likelihood coordinate. A complex integral can be split into real and imaginary parts.

**I4.2.** A total table $o$ supplies one answer per query, satisfying $|\operatorname{read}_q(o(q))-v_t(q)|\le\delta_q$. A fixed table is already a possible adversary for a procedure accepting arbitrary legal replies. A deterministic run has finite dependence at $o$ if some finite set of entries fixes its output under all changes elsewhere. Any halting adaptive run has this property, by following the transcript step by step. No bound on arithmetic, memory, stopping time or postprocessing is needed. For general alphabets `Enough` requires some entry strictly inside each requested tolerance for every real target. This allows dyadic answers with sufficiently many fractional bits. For real answers take the exact table at zero.

Given an interior table at $t$, keep its answer at $u$ whenever still strictly legal and supply an interior value otherwise. Every finite set of entries eventually agrees with the original as $u\to t$. This proves [patch](../../Statement/Precision.lean#L163). Test 1 requires output zero at $t=0$ and positive output for every $t>0$ since the lower endpoint is at least $r(t)/2$. Agreement near zero contradicts that requirement.

**I4.3.** The patch is chosen before seeing the seed. Almost surely the indicator of positive output on the patched tables is eventually equal to its value at zero as $u\downarrow0$. Dominated convergence forces the probabilities to converge. Uniform correctness with probability at least $p$ would make the limit both at least $p$ and at most $1-p$. This also excludes the stronger guarantee of test 1 with that confidence. The argument concerns additive integral access. It does not give a lower bound for an independent sampling oracle.

**I4.4.** If all queried tolerances on the exact zero transcript are at least $t|C_q-D_q|$, the same answers can occur on $E_t$. The witness $f(0,d)=1$, $f(x,d)=-1$ elsewhere attains displacement $2t$. This sharp displacement refers to the exact zero transcript. It does not assert that every tolerance below $2t$ guarantees separation against two noisy tables. For normalized queries a dyadic tolerance $2^{-k}$ must have $k>\log_2(1/(2t))$ somewhere. With unbounded rescaling the first inequality still applies but there is no absolute $2t$ bound.

**I4.5.** The missing distinction is exact zero versus positive overlap. An exact zero flag is one sufficient enrichment on this family. Return zero if flagged. Otherwise estimate the mass of the blank by querying its indicator with $\delta=2^{-k}$ for $k=0,1,\ldots$. Put $a=o(q)-\delta$. Stop when $4nM\delta\le a$ and return $z=(1-1/M)a^n$. Since $a\le t\le a+2\delta$, the test succeeds by $\delta\le t/(4nM+2)$. At a stop, Bernoulli's inequality gives $(a/t)^n\ge1-1/(2M)$. The [relative recovery inequality](../../Statement/Precision.lean#L345) converts this to the required guarantee. Neither necessity of this particular flag nor sufficiency for arbitrary experiments is claimed.

**I4.6.** At an interior $t$, stability preserves the same Boolean decision on some admissible tables on both sides. Strict increase of $r$ excludes either closed threshold test, even if the zero flag is known. The attainable interior thresholds range over $(0,1-1/M)$. This concerns a single exact decision at a boundary. It leaves separate necessary and sufficient inequalities intact.

## Tightness and cost

| Test | Full mixture compared with the frozen risk | Proposed bound compared with the mixture and risk | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample | F1 gives test 1. | I4.2–3 exclude this guarantee in the stated oracle model. With a flag I4.5 gives the same interval on the family. | The negative result applies also to exact evaluation of the scalar mixture under this access. No ordering of the recovered score and the mixture is asserted. |
| Error exponent | F1 gives matching lower and upper limits in both laws. | I4.5 gives the same on the family in both laws, including simultaneous exact zeros. | The two error scales differ by a factor at most two. No asymptotic failure follows from I4.2 alone. |
| Success exponent | F1 allows a factor of two for exponential growth. Both linear exponents vanish by the guessing floor. | I4.5 gives matching lower and upper limits on the family in exponential and linear growth. | For the recovered score the absolute discrepancy after dividing log success by $n$ is at most $\log(2)/n$. General mixture success is a separate investigation. |
| Both rate sets | F1 preserves both limits, including boundaries, for each growth law. | I4.5 likewise on the family for each growth law, with the same array $t_{n,M}$ held fixed for all rates. | The two factor bounds transfer both limits directly. No universal classification obstruction for these sets is inferred. |

The asymptotic consequences here are elementary deductions from finite inequalities. The I4 replay target covers the finite assertions. No sample measurements or simulations enter any argument.

For I4.5 at $t>0$ let $K=1+\lceil\log_2((4nM+2)/t)\rceil$ and $L=1+\lceil\log_2(nM)\rceil$. The following arithmetic estimates are sketches for dyadic replies to the indicator query with $O(k+1)$ bits at step $k$. Oracle implementation and flag costs are separate. There is no uniform bound on $K$ in $n,M$ when $t$ is unrestricted.

| Quantity | General $n,M$ | Exponential growth at fixed $\gamma>0$ | Linear growth at fixed $\gamma>0$ |
| --- | --- | --- | --- |
| Individual integrals | One indicator at most $K$ times and one flag. Only the flag at zero. | $K=O(n+\log(1/t))$ | $K=O(\log n+\log(1/t))$ |
| Parameters, constraints, optimization | One current precision index and one stopping inequality. No optimization. | Same | Same |
| Bit work and memory outside calls | $O(K(K+L)^2+(nK+L)^2)$ schoolbook bit work and $O(nK+L)$ bits of memory. | $L=O(n)$, hence $O(K^3+n^2K^2)$ work and $O(nK)$ bits. | $L=O(\log n)$, hence $O(K^3+n^2K^2)$ work and $O(nK)$ bits. |

The endpoint requires subtraction and comparison at each step. The dyadic power can be evaluated with $n$ successive multiplications by an $O(K)$-bit numerator followed by the rational factor $(M-1)/M$. The negative claims allow even unrestricted computation between calls. They do not exclude polynomial work in an additional supplied precision or scale parameter, exact or relative access near zero, a trusted rounding rule outside the adversarial model, symbolic representations, nonlocal functionals or directly supplied density versions under a different reference.

## Independent audit

[A5](A5_oracle_01.md) accepted the stated claims. The Enough hypothesis requires interior answers for every real target. It allows unbounded integer parts. It excludes a fixed finite reply alphabet. The displacement 2t is relative to the exact zero transcript. No novelty claim.

## Formal verification

All claims are bundled in the conjunction [results](../../Statement/Precision.lean#L544) at `f9dc391`, in order I4.1, two I4.2 versions, I4.3, I4.4 necessity and attainment, I4.5, I4.6. The exact type spans lines 544–592. The formalized finite dependence model is defined at lines 149–159. [Environment](../ENVIRONMENT.md) records the pinned versions.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I4.1–6 | [Full conjunction](../../Statement/Precision.lean#L544) for each $n,M$ with proofs of $0<n$ and $2\le M$ | `f9dc391`, `Statement.Precision`, `MinimaxTesting.Precision.results` | `bash scripts/verify.sh theorem Statement.Precision MinimaxTesting.Precision.results`, Lean 4.37.0-rc1 | [Exit 0 at `2c59026`](../logs/precision-2c59026.log), permitted axioms only, Lean and Lean4Lean accepted 28,011 declarations. | A5 |

Development check on the source committed as `f9dc391`, using the pinned local dependency path, returned exit 0 and no output.

```bash
source .lake/env.sh
export LEAN_PATH=$(cat .lake/leanpath) LEAN_NUM_THREADS=1
flock .lake/lean.lock lean Statement/Precision.lean
```

## Outcome

The finite obstruction is specific to the stated additive oracle. The stronger resource models and independent asymptotic problems remain open. The [replay](../logs/precision-2c59026.log) includes the original source at `f9dc391`. A6 reviews exact scalar queries separately. Continue the [research avenues](../BOARD.md#research-avenues) on certified evaluation with separately supplied scale information and alternative access models.
