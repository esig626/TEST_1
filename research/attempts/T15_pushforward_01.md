# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T15_pushforward_01 / T15 |
| Agent and date claimed | pushforward, 2026-12-21 |
| Starting revision | 4059be8ae0528db44e7a6448db0699abaf59b3b1793758cfaf35c10543ab16ea |
| Exact question and method | Realize rounded product-vector expectations exactly as finite path means over a one-draw alphabet with arbitrary ordering and a measurable index on individual observations. |
| Dependencies and their verification status | T12 grid and rounded definitions at d4a08cd. T13 pathMean and prefix_error at 807b689. T12 and T13 remain sketches pending replay. No use of the T12 integral comparison or an optimizer premise. |

## Claims

Fix any frozen experiment, depth $d$, real $β$, $C=(d+2)^M$ and bijection $e$ from the $C$ slots onto the length-$M$ vectors of scalar codes. Write $μ$ for the mean law. All claims are **sketch** pending independent audit and replay.

| ID | Assertion | Evidence |
| --- | --- | --- |
| T15-G | Code 0 decodes to 0 and code $k+1$ to $Mβ^k$ for $0≤k≤d$. The measurable encoder on a single observation decodes pointwise to the T12 grid. For $0≤β≤1$ every slot gives values in $[0,M]$ and every path gives products in $[0,M^n]$. | [Scalar code and radix ordering](../../Statement/PushforwardGrid.lean), [encoder](../../Statement/Pushforward.lean#L61), [products](../../Statement/Pushforward.lean#L89) |
| T15-P | The pushforward of $μ$ under the encoder gives a probability vector $w$. Its prefix at $k$ has mass $μ\{z:\mathrm{encode}(z)<k\}$. For every real function on real $M$-vectors the exact path mean equals its integral on the T12 rounded product vector. | [Finite map](../../Statement/Pushforward.lean#L15), [cdf and identity](../../Statement/Pushforward.lean#L75) |
| T15-E | For $0≤β≤1$, if the prefix replies have exact endpoints and absolute error at most $δ≥0$ throughout, and $\lvert f\rvert≤B$ on $[0,M^n]^M$, the T13 law changes the integral by at most $6nCδB$ in absolute value. | [Error](../../Statement/Pushforward.lean#L98) via [T13](../../Statement/PrefixProduct.lean) |

## Attempt history

2026-12-21. Claimed at `a7fd04a`, source at `35ffa88`. The scalar recursion takes the first threshold met, including ties. Missing a threshold shifts each remaining positive code up one and leaves zero fixed. This works also for $d=0$, duplicate levels and $β=0$ or $1$. Ordering the vector by an arbitrary bijection preserves measurability because the vector takes values in a finite discrete space. The explicit base-$d+2$ ordering witnesses existence.

Sum singleton masses in the pushed law for the prefix formula. For the sample, apply Mathlib’s `Measure.pi_map_pi` to the encoder on each coordinate. Each singleton path mass is a product by `Measure.pi_singleton`. The induced score on finite paths is automatically measurable and integrable. Apply `integral_map_of_stronglyMeasurable` to this finite score and decode pointwise. This avoids any measurability or integrability premise on the original function. The first elaboration needed `Measurable.of_eval` and definitional reduction of the partially applied rounded vector. Both changes compiled. For T15-E, multiply the coordinate bounds and apply T13 before any conditioning.

## Tightness and cost

T15-P contributes zero additional loss after T12, even when a different ordering is chosen for each pair. T15-E applies separately to each approximate law. Comparing the sum requires summing these errors. There is no claim that different approximate laws coincide.

| Test | Scope |
| --- | --- |
| Finite accuracy | [F1](F1_formal_01.md) gives the original square-root comparison. A bounded score after quantization still needs the grid, sampling and optimization errors controlled before [T9](T9_coord_05.md) applies. |
| Error exponents | F1 preserves both limits on the exponential and linear grids. T15-P preserves the rounded quantity exactly on each grid. Recovering both limits for an approximate output requires a relative comparison including zeros. |
| Success exponents | [I3](I3_formal_02.md) separates the mixture on the exponential grid. Linear success has zero exponent for both lower and upper limits. T15 alone provides no risk comparison on either grid. |
| Rate sets | F1 preserves both endpoint sets including boundary membership on both grids. T15 gives the same rounded expectations for every experiment at every rate. The two limits for the algorithm remain conditional on downstream accuracy. |

**T15-C, sketch outside Lean.** The input for each prefix is one scalar integral under $μ$ of a joint one-observation predicate. It requires access to all local densities for threshold comparisons. The theorem allows any ordering. A table for a general permutation can cost $O(C\log C)$ bits. For a radix ordering with a coordinate permutation, indexing needs $O(M\log(d+2))$ bits for the digits, plus the permutation. A sequential scan takes at most $M(d+1)$ comparisons. Monotone thresholds permit binary search with the level table and precision assumptions of [T12-C](T12_coord_09.md). Integrating a predicate has a separate, unspecified cost for arbitrary measures.

Materializing all $C$ bins takes $C-1$ internal prefix queries with endpoints fixed. Direct path summation takes $C^n$ scores, $O(nM C^n)$ arithmetic operations besides score and index costs, and $O(C+nM)$ stored scalars with streamed summation and a precomputed level table of $d+1$ additional scalars. This step adds no optimization variables. On the exponential grid $C=(d+2)^{\lceil e^{nγ}\rceil}$ and on the linear grid $C=(d+2)^{\lceil nγ\rceil}$, with $d$ itself allowed to vary. Direct evaluation misses both size and work targets. For tolerance $τ>0$ and $B>0$, dyadic prefix error $2^{-p}$ suffices when $p≥\max(0,\lceil\log_2(6nB/τ)+M\log_2(d+2)\rceil)$. The term linear in $M$ scales as $\lceil e^{nγ}\rceil\log_2(d+2)$ or $\lceil nγ\rceil\log_2(d+2)$ respectively. This budget concerns prefix replies only. Arbitrary score evaluation, arithmetic rounding, the positive scale and exact zero detection remain separate.

## Independent audit and verification

Source revision `35ffa8866d780a415dc618308c33c264e54c426c020dbdfe63aa68bf7ffeccea`. Both direct development checks `bash .lake/obj PushforwardGrid` and `bash .lake/obj Pushforward` returned exit 0 with empty output using [the pinned environment](../ENVIRONMENT.md). These used cached dependencies. Independent derivation, axiom audit, both kernel results and the final log remain pending. No numerical evidence is used.

The exact joint target for T15-G/P/E is [MinimaxTesting.Prefix.pushforward](../../Statement/Pushforward.lean#L109) in `Statement.Pushforward`. Run `bash scripts/verify.sh theorem Statement.Pushforward MinimaxTesting.Prefix.pushforward`.

```lean
theorem pushforward {X : Type u} [MeasurableSpace X] {n M : ℕ}
    (E : Experiment X n M) (β : ℝ) (d : ℕ) :
    Nonempty (Code M d) ∧ ∀ e : Code M d,
    Measurable (encode E β e) ∧
    (∀ z i, decode β e (encode E β e z) i =
      Power.grid β d M (E.letterDensity E.meanLaw i z)) ∧
    (∀ k, cdf (bins E β e) k = (E.meanLaw : Measure X).real {z | (encode E β e z).val < k}) ∧
    (∀ f : (Fin M → ℝ) → ℝ,
      pathMean (bins E β e) n (fun x => f (fun i => ∏ j, decode β e (x j) i)) =
        ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))) ∧
    (β ∈ Set.Icc (0:ℝ) 1 →
      (∀ x i, decode β e x i ∈ Set.Icc (0:ℝ) M) ∧
      (∀ (x : Fin n → Fin ((d+2)^M)) i,
        (∏ j, decode β e (x j) i) ∈ Set.Icc (0:ℝ) ((M:ℝ)^n)) ∧
      ∀ {δ : ℝ} (hd : 0 ≤ δ) {a : ℕ → ℝ} (ha : close (bins E β e) δ a)
        {B : ℝ}, 0 ≤ B → ∀ f : (Fin M → ℝ) → ℝ,
        (∀ v : Fin M → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) ((M:ℝ)^n)) → |f v| ≤ B) →
        |pathMean (law (bins E β e) hd ha) n (fun x => f (fun i => ∏ j, decode β e (x j) i)) -
          ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))| ≤
          n * (6 * ((d+2)^M : ℕ) * δ * B))
```

## Outcome

The finite realization and its prefix perturbation are ready for independent review at `35ffa88`. [T14](T14_convolution_01.md) addresses pair sampling without full path enumeration. [T16](T16_coord_11.md) can use T15-E for each pair before applying the optimizer guarantee. No impossibility conclusion follows from the size of the direct sum.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
