# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T16_coord_11 / T16 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | a7fd04a3c1f308b508eac12b58fff8eba722ac559b98c75a263d9bca93281b5a |
| Exact question and method | Connect approximate per-pair projected objectives to the Fourier score and transfer the online optimizer guarantee to approved outputs. |
| Dependencies and their verification status | T9–12 compiled in Streaming, T13 finite probability perturbation, pending T14/T15. |

## Claims and attempt history

All new claims are **sketch** until the audit and both kernel replays are complete. Fix any frozen experiment on any measurable space, with the mean dominating law. Use the notation $A,H,G_w,h_w$ from [T9](T9_coord_05.md) and $Y,Z_w,F_w$ from [T12](T12_coord_09.md). For each ordered pair $p=(i,j)$ take any [ordering](T15_pushforward_01.md) of the $C=(d+2)^M$ alphabet, and any fixed [prefix replies](T13_coord_10.md) within $\delta$ with exact endpoints. The corrected law can differ by pair. The diagonal contributes zero, so its replies can be extended by the true ones without queries.

**T16-E.** For a vector $z$ of decoded products put $t_p(z)=\min(z_i,z_j)/2$ off the diagonal and zero on it. For each $p$ take the expectation of $t_pf$ under its own corrected path law, then sum over pairs to obtain $P(f)$. Write $A'=P(1)$, $V_w=P(h_w)$. For all weights simultaneously,
$$|A'-Y|,\ |V_w-Z_w|\le R=6nCM^{n+2}\delta.$$
Indeed $0\le h_w\le1$ and each tilted summand is bounded by $M^n$. Compare with the exact rounded law **before** summing, using the finite path identity under each ordering. Then $\sum_p t_p=H$ and $Hh_w=G_w$, including at $H=0$.

**T16-B.** Assume $A>0$, $0<\eta\le1$, $440M^3\eta\le1$, $0\le\beta\le1$, $1-\eta\le\beta^n$, and $R,M^{n+2}\beta^d\le\eta A$. The T12 inequalities and $F_w\le r\le A$ give $A/2\le A'\le 2A$ and $|V_w-F_w|\le10\eta A$ with slack. For $F(w)=V_w/A'$ the suprema therefore satisfy $|A'\sup F-T|\le10\eta A$ for the Fourier score $T$. If $\sup F-6\eta\le z\le\sup F+2\eta$, then $|A'z-T|\le22\eta A$. Apply T9 to $y=\max(0,A'z-44\eta A')$.

**T16-S.** The [T14](T14_convolution_01.md) sampler draws decoded vectors with test expectation $P(f)/A'$. It has the same expectations as the auxiliary finite distribution on pairs and full words, which is used only for proof. Use [T11](T11_coord_07.md) with updates depending only on current weights and the decoded vector, nonnegative gains everywhere, gains at most $M/\eta$ and within $\eta$ of the pulled gains on nonnegative inputs. Use $N>0$ steps, $\log M\le N\eta^3/M$, step size $\eta^2/M$, and let $z$ be the average observed cost. With fresh independent draws the probability that $y$ fails any of approval, Test 1 or $1-y\le3(1-r)$ is at most $2/(N\eta^2)$. This is a probability of failure for a fixed cell. The recursively defined expectations are used to prove the probability bound, not for evaluating the realized answer. If $A=0$ then $r=0$ and the exact answer zero is approved. Never use positive corrected mass as evidence of $A>0$.

## Tests and computational scope

On every successful outcome the estimate satisfies Test 1 and a uniform comparison for success. Consequently for arrays of successful estimates P1 applies to both lower and upper error and success exponents, both rate sets and all boundaries for every positive rate on either grid. This does not imply simultaneous control from a fixed per-cell failure probability. The underlying Fourier score already has the unconditional comparisons. [I3](I3_formal_02.md) gives the separate loss for the scalar optimized mixture.

The displayed expectations describe the law of the estimator. Enumerating the auxiliary distribution would cost $M^2 C^n$ slots. The implementation uses T14's tables and $N$ draws instead. It adds one optimization state of M weights and a running sum. The state, gain and sum precision are addressed by [T17](T17_gain_01.md). With the [T19](T19_coord_13.md) budget, $N=O(M^{11}+KM^6)$, or $O(e^{11n\gamma}+Ke^{6n\gamma})$ and $O(n^{11}+Kn^6)$ respectively. Substitute these multipliers into the per-word costs of T14. Corrected rational sampling via bounded fair bits needs separate accounting through [T18](T18_random_01.md). The ideal probability theorem does not assert a deterministic polynomial algorithm or charge the cost of evaluating arbitrary probability oracles.

## Verification and handover

Use the [pinned environment](../ENVIRONMENT.md). All named declarations in the following files compiled locally. The [joint type](../../Statement/Sampling.lean) at `4553e73` includes the exact T13–15 conclusions and T16 zero and positive-mass cases. Command `bash scripts/verify.sh theorem Statement.Sampling MinimaxTesting.sampling` queued. No joint axiom audit or replay verdict yet.

| Claim | Exact source in MinimaxTesting | Revision |
| --- | --- | --- |
| E | [Prefix.Proposal.evaluate_error](../../Statement/PairEstimate.lean), [Prefix.pair_control](../../Statement/RoundedProposal.lean) | `b298541`, `c6f644a` |
| B | [Prefix.proposal_error](../../Statement/ProposalError.lean), [optimized_difference and Experiment.online_approved](../../Statement/OnlineTransfer.lean) | `06d080c`, `3cad975` |
| S | [Prefix.Proposal.expectation, normalized_value](../../Statement/ProposalLaw.lean), [Prefix.run_bound, drawPair_law](../../Statement/RepeatedSampling.lean), [Prefix.online_risk](../../Statement/SamplingRisk.lean) | `c6f644a`, `a514034` |
| S | [Prefix.zero_mass, sampler](../../Statement/PairSampler.lean) | `4c73fef` |

2026-12-21. Direct rewriting of an integral under an arbitrary composed test failed and one under-specified application exceeded Lean's elaboration budget. A named common path functional and explicit distribution and tolerances resolved both without changing hypotheses. [A12](A12_sampling_01.md) reconstructed components through `a514034`. It identified the need for a vector-based gain function, which is explicit in the final type. [A13](A13_arithmetic_01.md) reviews the final composition and arithmetic. Follow T19 for the one-observation parameters and T18 for bounded random bits.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
