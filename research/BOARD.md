# Shared research board

[Research brief](BRIEF.md) · [Frozen proposition](../Statement.lean#L120-L129) · [Attempt record](attempts/TEMPLATE.md)

**Research active, question open.** [Pi setup and reproduction](ENVIRONMENT.md). [Statement replay](logs/statement-ede2b48.log). Working branch `research/strong-converse`, frozen base `0110369`. F1, joint realization, the scalar success obstruction, the mixed-moment comparisons and the Fourier theorem passed both kernels. The Fourier theorem covers all four mathematical tests, both grids and the sample sets. W1–5 validated. The normalized objective, online optimizer and common density grid also passed both kernels. The full computation, its cost and further validation remain open.

## Work available

T1 and I1 started in parallel in separate contexts. I2 examines what information would resolve each obstruction. Each claim goes to an auditor independent of its authors.

| ID | Question or deliverable | State | Agent | Attempt records |
| --- | --- | --- | --- | --- |
| F1 | Verify the attained dual minimum, full mixture converse and both accuracy inequalities in `MinimaxTesting.MixtureTheorem`. | Proved | formal | [F1_formal_01](attempts/F1_formal_01.md) |
| T1 | Construct a tensorisation of the full mixture. Apply the [four tests](BRIEF.md#four-tests-of-tightness) and report [analytical size and evaluation cost](BRIEF.md#computational-usefulness) under both growth laws. | Active | construct | [T1_construct_01](attempts/T1_construct_01.md) |
| I1 | Independently investigate [impossibility](BRIEF.md#independent-investigation-of-impossibility) for each test and for all four jointly. Separate information loss from computational lower bounds. | Active | obstruction | [I1_obstruction_01](attempts/I1_obstruction_01.md) |
| I2 | For each established obstruction, identify the missing information. Prove what every successful method needs and investigate whether supplying that information suffices. | Active | obstruction | [I2_obstruction_02](attempts/I2_obstruction_02.md) |
| E1 | Establish necessary and sufficient conditions separately for $e_n^\star\to0$ and $e_n^\star\to1$ when $M_n=\lceil\exp(n\gamma)\rceil$. Analyse any remaining rates. | Active | coord | [E1_coord_01](attempts/E1_coord_01.md) |
| L1 | Establish necessary and sufficient conditions separately for $e_n^\star\to0$ and $e_n^\star\to1$ when $M_n=\lceil n\gamma\rceil$. Analyse any remaining rates. | Active | coord | [L1_coord_01](attempts/L1_coord_01.md) |
| N1 | Derive finite necessary and sufficient sample size conditions for both error targets, first for $n,M$ and then for each growth law. | Active | coord | [N1_coord_01](attempts/N1_coord_01.md) |
| T2 | Investigate polynomial relative evaluation via pairwise importance sampling with discretized log ratios and stochastic optimization. | Active | coord | [T2_coord_01](attempts/T2_coord_01.md) |
| A1 | Review T1, I1, I2, realization and finite transfer at their recorded revisions. | Review recorded | audit | [A1_audit_01](attempts/A1_audit_01.md) |
| T3 | Build and cost the exact power norm transform from individual moments. | Active | construct | [T3_construct_02](attempts/T3_construct_02.md) |
| X1 | Transfer lower and upper limits under pointwise multiplicative constants including zero probabilities. Connect the finite and asymptotic tests directly to the frozen risk. | Proved | coord | [X1_coord_01](attempts/X1_coord_01.md) |
| A2 | Check F1, T1 finite comparison and X1. | Review recorded | refcheck | [A2_refcheck_01](attempts/A2_refcheck_01.md) |
| I3 | For every n and M show 1/k ≤ 1−B ≤ √(2/M) versus minimax success between 1/M and 2/M with k=ceil√M using a common atom and binary tests. Investigate equality. | Proved | formal | [I3_formal_02](attempts/I3_formal_02.md) |
| T4 | Obtain a bounded analytical formula for integrated power via single-draw characteristic functions. | Proved, cost separate | construct | [T4_construct_03](attempts/T4_construct_03.md) |
| R1 | Prove in Lean that arbitrary limiting behaviour can be prescribed along countably many distinct rates in both regimes simultaneously. Relate finite and permanent sample tests to admissible sets. | Proved, cost separate | coord | [R1_coord_02](attempts/R1_coord_02.md) |
| A3 | Audit T2 sampling, A2-G/R and I3. | Review recorded | cost | [A3_cost_01](attempts/A3_cost_01.md) |
| W1 | Write the verified F1 proof with exact declaration and source map. Arrange fresh refereeing and clean validation. | Validated | coord | [W1_coord_01](attempts/W1_coord_01.md) |
| X2 | Formalize the law-based Fourier score on both growth grids, all four tests and inclusion of sample-size sets. | Proved, cost separate | coord | [X2_coord_02](attempts/X2_coord_02.md) |
| V1 | Independently referee mixture.md at e18b6d5 against mathematical requirements, Lean scope and primary sources. | Accepted | referee | [V1_referee_01](attempts/V1_referee_01.md) |
| A4 | Independently reconstruct Fourier identity, costs, X2 tests and I3-O/L at e176667. | Review recorded | fourier_audit | [A4_fourier_01](attempts/A4_fourier_01.md) |
| I4 | Finite-query obstruction and recovery with joint normalized likelihood access. | Proved | precision | [I4_precision_01](attempts/I4_precision_01.md) |
| W2 | Write and independently validate the verified moment and simultaneous grid results only. | Validated | coord | [W2_coord_02](attempts/W2_coord_02.md) |
| P1 | Quantify certified numerical error sufficient for all four tests at finite n,M, with a scale-free stopping rule in terms of a lower endpoint. | Proved, cost separate | coord | [P1_coord_01](attempts/P1_coord_01.md) |
| T5 | Substitute an elementary smooth transition for the abstract bump in T4, prove exact equality for every input. | Proved, cost separate | construct | [T5_construct_04](attempts/T5_construct_04.md) |
| V2 | Review the two verified results in moments.md at 9c33f75. | Accepted | referee | [V2_referee_02](attempts/V2_referee_02.md) |
| C1 | Use pairwise overlaps to certify zero risk or a positive scale for numerical precision. | Proved in joint scope | cert | [C1_cert_01](attempts/C1_cert_01.md) |
| T6 | Obtain a priori uniform error and exact call count for truncating the single-observation moment formula. Specify grid and precision losses. | Proved in joint scope | coord | [T6_coord_03](attempts/T6_coord_03.md) |
| T7 | Quantify the approximation loss of the finite grid obtained by flooring N times each weight and normalizing, with explicit cardinality. | Proved in joint scope | construct | [T7_construct_05](attempts/T7_construct_05.md) |
| A5 | Independently review precision obstruction I4 at f9dc391, overlap certificate C1, truncation T6 and grids T7 and T8 at their recorded revisions. | Review recorded | oracle | [A5_oracle_01](attempts/A5_oracle_01.md) |
| T8 | Prove simultaneous relative comparisons for risk and success from the normalized grid, retaining the guarantee for N ≥ 4M². | Proved in joint scope | construct | [T8_construct_06](attempts/T8_construct_06.md) |
| W3 | Write and validate a manuscript covering I3-F,R,O,L only. | Validated | coord | [W3_coord_03](attempts/W3_coord_03.md) |
| V3 | Review I3-F,R,O,L in mixture-gap.md d3c1dae against frozen formulation, Lean 722fa9d and primary sources. | Accepted | referee | [V3_referee_03](attempts/V3_referee_03.md) |
| I5 | For every k, c>0, construct binary reliability levels and weights whose quadratic risk is smaller than c times a risk matching any k linear queries. | Proved in joint scope | construct | [I5_construct_07](attempts/I5_construct_07.md) |
| I6 | Prove the frozen risk equals Reliability.cost for n=M=2 and finite reliability levels. Show normalized one-observation scalar queries are linear in the hidden weights. | Proved in joint scope | binary | [I6_binary_01](attempts/I6_binary_01.md) |
| I7 | Combine I5 and I6 for arbitrary adaptive finite scalar query procedures with exact real answers, and establish a sufficient recovery input. | Proved in joint scope | coord | [I7_coord_04](attempts/I7_coord_04.md) |
| L2 | Investigate deterministic polynomial evaluation of the optimized power deficit with an explicit precision scale. Review counting, approximation and oracle complexity. | Active | lit | [L2_lit_01](attempts/L2_lit_01.md) |
| A6 | Independently audit I5–7 exact scalar access and T6 bit cost estimates. | Review recorded | exact | [A6_exact_01](attempts/A6_exact_01.md) |
| R2 | Realize separated or coincident thresholds for both growth laws simultaneously, with arbitrary endpoint sequences. | Proved in joint scope | boundary | [R2_boundary_01](attempts/R2_boundary_01.md) |
| T9 | Formalize a bounded integrand for the T2 importance proposal, unconditional normalization and uniform output error sufficient for all four tests. | Proved in joint scope | coord | [T9_coord_05](attempts/T9_coord_05.md) |
| W4 | Write and validate the single-draw Fourier criterion and its finite and asymptotic implications. | Validated | coord | [W4_coord_04](attempts/W4_coord_04.md) |
| V4 | Fresh context review of W4 at 754c56b against frozen problem, Lean 01d1a31 and primary sources. | Accepted | referee | [V4_referee_04](attempts/V4_referee_04.md) |
| A7 | Audit L2 deterministic cost lower bound, R2 thresholds, RateAndOracle and T9 normalization. | Review recorded | scope | [A7_scope_01](attempts/A7_scope_01.md) |
| I8 | On finite alphabets obtain a TV-controlled positive probability matching every test in a finite-dimensional space from truncated discrepancy bounds. Extend to second moments if possible. | Proved within joint scope | correct | [I8_correct_01](attempts/I8_correct_01.md) |
| I9 | Formalize agreement count separation in L2-C using binomial moments, alternating sums and an explicit finite gap bound. | Proved within joint scope | agree | [I9_agree_01](attempts/I9_agree_01.md) |
| W5 | Write and validate a manuscript on finite additive precision, exact boundary decisions and family-specific recovery. | Validated | coord | [W5_coord_05](attempts/W5_coord_05.md) |
| T10 | Prove a finite regret inequality and an explicit optimization guarantee for normalized scores with nonnegative supporting vectors. Track gradient precision and work. | Proved in joint scope | coord | [T10_coord_06](attempts/T10_coord_06.md) |
| V5 | Fresh review of precision.md at cce7e0a against 2c59026 and primary literature. | Accepted | referee | [V5_referee_05](attempts/V5_referee_05.md) |
| I10 | Bound the second moment of linear queries on permuted polynomial words via centered coordinate projections and subset probabilities. | Proved within joint scope | agree | [I10_agree_02](attempts/I10_agree_02.md) |
| A8 | Audit I9 field realization and T10 multiplicative weights, followed by I10 variance and T10 supporting vectors. | Review recorded | methods | [A8_methods_01](attempts/A8_methods_01.md) |
| I11 | Prove the finite transitive mask part of L2-S for the unrestricted risk and optimized score, including uniform optimality. | Proved within joint scope | mask | [I11_mask_01](attempts/I11_mask_01.md) |
| T11 | Bound the error probability for one proposal vector per iteration by pathwise regret and elementary finite martingale moments. | Proved in joint scope | coord | [T11_coord_07](attempts/T11_coord_07.md) |
| I12 | Seek incompatible coarse finite answers under deterministic exact unary queries with a shared positive scale by altering low-order agreement moments. | Active | coord | [I12_coord_08](attempts/I12_coord_08.md) |
| I13 | Quantify indistinguishability under deterministic adaptive scalar probes on words, with optional exact two-position marginal matching. | Proved within joint scope | agree | [I13_agree_03](attempts/I13_agree_03.md) |
| A9 | Reconstruct and challenge I10 projection, permutation, variance and correction, then I11 and I13 as available. | Review recorded | discrepancy | [A9_discrepancy_01](attempts/A9_discrepancy_01.md) |
| I14 | Use masks to realize the finite adaptive query lower bound for high absolute accuracy on the actual unrestricted risk at n=2. | Proved within joint scope | agree | [I14_agree_04](attempts/I14_agree_04.md) |
| T12 | Replace pair-dependent truncation by a common relative grid of capped densities. Control the score and proposal mass before the two-coordinate convolution. | Proved in joint scope | coord | [T12_coord_09](attempts/T12_coord_09.md) |
| W6 | Present the single-draw overlap tests, finite moment enclosure and relative grid guarantees of the certified target. | Validated | coord | [W6_coord_06](attempts/W6_coord_06.md) |
| I15 | Prove the high-order gap bound under uniform two-coordinate marginals and derive a finite tail bound for the L2-R regime. | Proved within joint scope | mask | [I15_mask_02](attempts/I15_mask_02.md) |
| V6 | Review certificates.md at b5db924 against Lean 119f6cb, the frozen problem and primary literature. | Accepted | referee | [V6_referee_06](attempts/V6_referee_06.md) |
| I16 | Extend the exact scalar query lower bound to every n at least two and arbitrary sufficiently large M with shared overlap scale, then both growth paths. | Proved within joint scope | agree | [I16_agree_05](attempts/I16_agree_05.md) |
| A10 | Reconstruct and challenge T11 one-sample optimizer, T12 discretization, and their links to T9 and T10. | Review recorded | online | [A10_online_01](attempts/A10_online_01.md) |
| W7 | Write the verified R2 rate set and threshold realization theorems with the simultaneous quantifiers explicit. | Repeat queued | coord | [W7_coord_07](attempts/W7_coord_07.md) |
| W8 | Present I5–7 exact scalar query obstruction and finite family recovery with exact access restrictions. | Repeat queued | coord | [W8_coord_08](attempts/W8_coord_08.md) |
| I17 | Combine the I15 bounds and matched mask queries to exclude relative accuracy 1/(128 t!) for the two targets within an explicit budget. | Proved within joint scope | mask | [I17_mask_03](attempts/I17_mask_03.md) |
| T13 | Construct consistent bin probabilities from dyadic cumulative replies and bound tensor and proposal perturbation. Corrected masses can be non-dyadic rationals. | Joint check running | coord | [T13_coord_10](attempts/T13_coord_10.md) |
| V7 | Review boundaries.md at 5752cc9 against RateAndOracle and primary sources. | Accepted | referee | [V7_referee_07](attempts/V7_referee_07.md) |
| V8 | Review exact-queries.md at 5752cc9 against RateAndOracle and primary sources. | Accepted | referee | [V8_referee_08](attempts/V8_referee_08.md) |
| A11 | Check all finite and path quantifiers for I14 budget, I15 tail, I16 absolute precision, I17 relative precision and their common replay type. | Review recorded | cost | [A11_cost_02](attempts/A11_cost_02.md) |
| T14 | Prove efficient forward and backward sampling identities for finite exponent bins tilted by a pair minimum using polynomial two-coordinate sum states. | Joint check running | convolution | [T14_convolution_01](attempts/T14_convolution_01.md) |
| T15 | Realize rounded product-vector expectations exactly as finite path means over a one-draw alphabet with arbitrary ordering and a measurable index on individual observations. | Joint check running | pushforward | [T15_pushforward_01](attempts/T15_pushforward_01.md) |
| T16 | Connect approximate per-pair projected objectives to the Fourier score and transfer the online optimizer guarantee to approved outputs. | Joint check running | coord | [T16_coord_11](attempts/T16_coord_11.md) |
| H1 | Prevent repeated Lake module-system warnings from consuming memory during deep proof builds, without changing pins, statements or either verification kernel. | Build recovered | coord | [H1_coord_12](attempts/H1_coord_12.md) |
| A12 | Audit the finite probability oracle, repeat perturbation, pushforward and convolution T13–15, then T16 assembly. | Review recorded | sampling | [A12_sampling_01](attempts/A12_sampling_01.md) |
| I18 | Independently seek an incompatibility for coarse square-root comparison or success exponents with a shared positive scale. Review high-degree or geometrically correlated laws. | Active | correlated | [I18_correlated_01](attempts/I18_correlated_01.md) |
| T17 | Derive polynomially sized rational gains for the sequential optimizer using powered comparisons to avoid root evaluation. Formalize the comparison and accuracy guarantees. | Joint check running | gain | [T17_gain_01](attempts/T17_gain_01.md) |
| T18 | Prove a bounded-cost uniform integer sampler with a failure flag and an inverse cumulative lookup with a logarithmic comparison budget for arbitrary finite rational masses. | Joint check running | random | [T18_random_01](attempts/T18_random_01.md) |
| T19 | Give polynomial integer choices of the grid, prefix precision, rational gain resolution and optimizer horizon for a stated positive scale. Combine T13–17 and one-letter overlap. | Joint check running | coord | [T19_coord_13](attempts/T19_coord_13.md) |
| A13 | Check the conjunction at 4553e73, final sampling bound at bcc3188, T17 gains and T18 exact bits. Independently reproduce proofs and diagnostic examples and identify remaining cost gaps. | Review recorded | arithmetic | [A13_arithmetic_01](attempts/A13_arithmetic_01.md) |
| T20 | Show that the corrected dyadic replies and rational grid give a common integer denominator and finite numerator bounds for every choice in the two-coordinate sampler. | Joint check running | counts | [T20_counts_01](attempts/T20_counts_01.md) |
| T21 | Compose bounded rejection primitives with the actual tilted proposal and the optimizer, explicitly controlling the probability of rejected draws and bad outputs. | Joint check running | coord | [T21_coord_14](attempts/T21_coord_14.md) |
| A14 | Independently test the I18 geometric construction, threshold, exponent and grid claims, challenge the relabeling obstruction and compare to primary sources. | Review recorded | geometric | [A14_geometric_01](attempts/A14_geometric_01.md) |
| T22 | Turn per-cell failure at most 2/K into one simultaneous event for every sample size and label count, including both growth laws and every positive real rate. Prove the measure bound without cross-cell independence. | Joint check running | allcells | [T22_allcells_01](attempts/T22_allcells_01.md) |
| A15 | Challenge T20–22 exact draws, integer costs and simultaneous confidence conclusions. Check the joint computation scope against the frozen tests. | Review recorded | coupling | [A15_coupling_01](attempts/A15_coupling_01.md) |
| T23 | Construct a joint probability space for finite output laws at all pairs n,M, suitable for simultaneous confidence with arbitrary dependence. | Joint check running | allcells | [T23_allcells_02](attempts/T23_allcells_02.md) |
| T24 | Construct explicit finite laws for the capped estimator including a failure atom. Connect each complete terminal law to a joint confidence theorem. | Joint check running | coord | [T24_coord_15](attempts/T24_coord_15.md) |
| T25 | Realize a depth-H adaptive tree of exact integer sampling calls by independent finite fair bits, and prove that its unconditional test probability is the recursive sum with local tape subweights. | Joint check running | tapes | [T25_tapes_01](attempts/T25_tapes_01.md) |
| W9 | Write a manuscript from the verified Streaming theorem including exact hypotheses, proof maps and the mathematical distinction between conditional concentration and unconditional estimation. | Repeat queued | optimizer | [W9_optimizer_01](attempts/W9_optimizer_01.md) |
| T26 | Construct a bounded decision tree for every positive-scale cell whose output law is exactly the capped recursion. Prove a fixed upper bound on the fair bit budget. | Joint check running | coord | [T26_coord_16](attempts/T26_coord_16.md) |
| A16 | Challenge the finite-bit tree, terminal measure, coupling and confidence link T23–26 and independently reproduce operational diagnostics. | Accepted | execution | [A16_execution_01](attempts/A16_execution_01.md) |
| V9 | Independently referee optimizer.md at 92cd58b against the verified scope of Streaming at e6d5475 and the complete brief. | Accepted | referee | [V9_referee_09](attempts/V9_referee_09.md) |
| T27 | Strengthen the successful output event to compare with the actual Fourier score of the supplied experiment and derive a tunable relative precision bound. | Compiled, pending replay | coord | [T27_coord_17](attempts/T27_coord_17.md) |
| T28 | Exhibit and verify a full-code prefix lookup using only two cached endpoints plus logarithmically many CDF calls for each retained letter row, with exactly the desired law. | Compiled, pending replay | interval | [T28_interval_01](attempts/T28_interval_01.md) |
| T29 | Verify the size, arithmetic operations and integer values of an explicit shared table schedule for pair forward states without enumerating full codes. | Compiled, pending replay | table | [T29_table_01](attempts/T29_table_01.md) |
| A17 | Compare the verified and in-progress results with the full brief, independently test for missing mathematical implications and computational gaps, and recommend concrete next work. | Review recorded | scope | [A17_scope_01](attempts/A17_scope_01.md) |
| T30 | Prove equality-sensitive necessary and sufficient tests for each sample size by varying the order of the one-letter Fourier kernel and proving uniform convergence with a finite order gap. | Compiled, pending replay | coord | [T30_coord_18](attempts/T30_coord_18.md) |
| W10 | Write a preprint on the verified deterministic query lower bounds, including absolute and relative accuracy on both paths and the surviving coarse comparison. | In review | cost | [W10_cost_01](attempts/W10_cost_01.md) |
| T31 | Verify a polynomial precision screening method preserving tests 2–4 even when an unbounded one-draw scale precludes uniform finite relative accuracy. | Compiled, pending replay | coord | [T31_coord_19](attempts/T31_coord_19.md) |
| T32 | Derive an integer schedule with explicit work for terminal reweighting, per-pair totals and the proposal mass using the shared forward tables. | Compiled, pending replay | table | [T32_table_02](attempts/T32_table_02.md) |
| T33 | Drive pooled pair, terminal and backward draws on explicit finite tapes with counted prefix calls, then iterate through the optimizer and prove the exact terminal law and work per path. | Active | coord | [T33_coord_20](attempts/T33_coord_20.md) |
| A18 | Independently reconstruct and challenge the concrete estimator accuracy, all-orders finite sample tests and scale-free limits. Check the formal scope, literature and exact diagnostics. | Review recorded | order | [A18_order_01](attempts/A18_order_01.md) |
| A19 | Independently audit counted queries and integer table execution in T28–29, T32 and T33. Test pathwise costs against the numerical precision and access assumptions. | Active | runtime | [A19_runtime_01](attempts/A19_runtime_01.md) |
| V10 | Review query-cost.md at 84431f9 against the six scopes of CostObstruction, the mathematical brief and primary sources. | Active | referee | [V10_referee_10](attempts/V10_referee_10.md) |
| T34 | Bound all intermediate integer registers of Work.advance and count the gain evaluation operations or calls on the actual finite path. | Active | register | [T34_register_01](attempts/T34_register_01.md) |
| A20 | Extend A19 to the T34 reachable-state invariants, arithmetic and operation counts, including all completed prefixes before rejection. | Active | runtime | [A20_runtime_02](attempts/A20_runtime_02.md) |
| T35 | Verify the cost and explicit digit formula of an efficient ordered decoder for each pair and the integer data passed to Work.advance. | Active | radix | [T35_radix_01](attempts/T35_radix_01.md) |

## Research avenues

During research, add each distinct approach as it is identified, including those suggested by auditors or the literature. Link each attempted route to its record. Preserve failed routes and explain what evidence would justify revisiting them.

| Approach and work item | Requirement addressed | Agent and attempt | Evidence or first obstruction | Next action or reason resolved |
| --- | --- | --- | --- | --- |
| Decision rules, minimax, Hölder and order two | F1 | [F1_formal_01](attempts/F1_formal_01.md) | [Both kernels](logs/f1-a0bfb55.log) | Clean repeat and V1 complete. |
| Power means and characteristic functions | T1 | [T1_construct_01](attempts/T1_construct_01.md) | Power bound proved via X1 | Assess all tests and costs of single-observation transforms. |
| Success exponent and oracle obstructions | I1 | [I1_obstruction_01](attempts/I1_obstruction_01.md) | Pending | Challenge all tests under both laws and specify access and recovery. |
| Finite inversion and limits | N1 | [N1_coord_01](attempts/N1_coord_01.md) | Pending | Formalise sharp finite implications of the two-sided guarantee and limit equivalences for arbitrary arrays. Investigate sample sets. |
| Realizability and exponential grids | E1 | [E1_coord_01](attempts/E1_coord_01.md) | Grid realization proved | Determine rate sets via the grid of ceiling cells and realize unrestricted risks. |
| Linear grids and uniform success floor | L1 | [L1_coord_01](attempts/L1_coord_01.md) | Grid realization and success floor proved | Determine rate sets for the linear grid and the subexponential squeeze. |
| Adaptive integration and sampling | T2 | [T2_coord_01](attempts/T2_coord_01.md) | Pending | Investigate polynomial relative evaluation via pairwise importance sampling with discretized log ratios and stochastic optimization. |
| Clipped Chernoff tilt | I2 | [I2_obstruction_02](attempts/I2_obstruction_02.md) | Pending | Recover linear error exponents and compare exponential rates. |
| Identical scalar mixture with different success exponents | I1.1 | [obstruction](attempts/I1_obstruction_01.md) | Sketch | Audit optimization and matching |
| Survival counts and moment matching | I1.2 | [obstruction](attempts/I1_obstruction_01.md) | Sketch | Check both triangular arrays |
| Adaptive scalar queries and precision | I1.3–4 | [obstruction](attempts/I1_obstruction_01.md) | Sketch | Compare the oracle with T1 and T2 |
| Independent attack and literature review | A1 | [A1_audit_01](attempts/A1_audit_01.md) | Reviewed | Review T1, I1, I2, realization and finite transfer at their recorded revisions. |
| Mixed moments and polynomial approximation | T3 | [T3_construct_02](attempts/T3_construct_02.md) | Proved via X1, infinite formula | Build and cost the exact power norm transform from individual moments. |
| Extended logarithmic rates | X1 | [X1_coord_01](attempts/X1_coord_01.md) | Proved | Transfer lower and upper limits under pointwise multiplicative constants including zero probabilities. Connect the finite and asymptotic tests directly to the frozen risk. |
| Independent formal scope and literature review | A2 | [A2_refcheck_01](attempts/A2_refcheck_01.md) | Reviewed | Check F1, T1 finite comparison and X1. |
| Grouped partial reveals | I3 | [I3_formal_02](attempts/I3_formal_02.md) | Proved | For every n and M show 1/k ≤ 1−B ≤ √(2/M) versus minimax success between 1/M and 2/M with k=ceil√M using a common atom and binary tests. Investigate equality. |
| Finite-dimensional Fourier inversion | T4 | [T4_construct_03](attempts/T4_construct_03.md) | Synthesis proved, cost separate | Obtain a bounded analytical formula for integrated power via single-draw characteristic functions. |
| Countably many prescribed rates | R1 | [R1_coord_02](attempts/R1_coord_02.md) | Synthesis proved, cost separate | Prove in Lean that arbitrary limiting behaviour can be prescribed along countably many distinct rates in both regimes simultaneously. Relate finite and permanent sample tests to admissible sets. |
| Algorithmic and adversarial review | A3 | [A3_cost_01](attempts/A3_cost_01.md) | Reviewed | Audit T2 sampling, A2-G/R and I3. |
| Verified starting theorem manuscript | W1 | [W1_coord_01](attempts/W1_coord_01.md) | Validated | Write the verified F1 proof with exact declaration and source map. Arrange fresh refereeing and clean validation. |
| Fourier criterion and sample sets | X2 | [X2_coord_02](attempts/X2_coord_02.md) | Synthesis proved, cost separate | Formalize the law-based Fourier score on both growth grids, all four tests and inclusion of sample-size sets. |
| Fresh manuscript review | V1 | [V1_referee_01](attempts/V1_referee_01.md) | Accepted | Independently referee mixture.md at e18b6d5 against mathematical requirements, Lean scope and primary sources. |
| Independent Fourier proof and cost audit | A4 | [A4_fourier_01](attempts/A4_fourier_01.md) | Includes T5 and P1 | Independently reconstruct Fourier identity, costs, X2 tests and I3-O/L at e176667. |
| Absolute precision lower bound | I4 | [I4_precision_01](attempts/I4_precision_01.md) | Compiled | Finite-query obstruction and recovery with joint normalized likelihood access. |
| Single-observation moment manuscript | W2 | [W2_coord_02](attempts/W2_coord_02.md) | Validated | Write and independently validate the verified moment and simultaneous grid results only. |
| Accuracy for approximate scores | P1 | [P1_coord_01](attempts/P1_coord_01.md) | Synthesis proved, cost separate | Quantify certified numerical error sufficient for all four tests at finite n,M, with a scale-free stopping rule in terms of a lower endpoint. |
| Explicit radial cutoff | T5 | [T5_construct_04](attempts/T5_construct_04.md) | Synthesis proved, cost separate | Substitute an elementary smooth transition for the abstract bump in T4, prove exact equality for every input. |
| Fresh referee for moment theorem | V2 | [V2_referee_02](attempts/V2_referee_02.md) | Accepted | Review the two verified results in moments.md at 9c33f75. |
| Single-observation zero and scale tests | C1 | [C1_cert_01](attempts/C1_cert_01.md) | Joint result proved | Use pairwise overlaps to certify zero risk or a positive scale for numerical precision. |
| Finite moment certificate | T6 | [T6_coord_03](attempts/T6_coord_03.md) | Joint result proved | Obtain a priori uniform error and exact call count for truncating the single-observation moment formula. Specify grid and precision losses. |
| Renormalized simplex grid | T7 | [T7_construct_05](attempts/T7_construct_05.md) | Joint result proved | Quantify the approximation loss of the finite grid obtained by flooring N times each weight and normalizing, with explicit cardinality. |
| Oracle and truncation audit | A5 | [A5_oracle_01](attempts/A5_oracle_01.md) | Reviewed | Independently review precision obstruction I4 at f9dc391, overlap certificate C1, truncation T6 and grids T7 and T8 at their recorded revisions. |
| Relative precision from rounding both ways | T8 | [T8_construct_06](attempts/T8_construct_06.md) | Joint result proved | Prove simultaneous relative comparisons for risk and success from the normalized grid, retaining the guarantee for N ≥ 4M². |
| Identical table manuscript | W3 | [W3_coord_03](attempts/W3_coord_03.md) | V3 accepted, repeat queued | Write and validate a manuscript covering I3-F,R,O,L only. |
| Referee for matched tables | V3 | [V3_referee_03](attempts/V3_referee_03.md) | Accepted | Review I3-F,R,O,L in mixture-gap.md d3c1dae against frozen formulation, Lean 722fa9d and primary sources. |
| Quadratic obstruction for exact finite traces | I5 | [I5_construct_07](attempts/I5_construct_07.md) | Joint result proved | For every k, c>0, construct binary reliability levels and weights whose quadratic risk is smaller than c times a risk matching any k linear queries. |
| Realization of hidden reliability levels | I6 | [I6_binary_01](attempts/I6_binary_01.md) | Joint result proved | Prove the frozen risk equals Reliability.cost for n=M=2 and finite reliability levels. Show normalized one-observation scalar queries are linear in the hidden weights. |
| Adaptive scalar access with exact replies | I7 | [I7_coord_04](attempts/I7_coord_04.md) | Joint result proved | Combine I5 and I6 for arbitrary adaptive finite scalar query procedures with exact real answers, and establish a sufficient recovery input. |
| Independent review of deterministic computation | L2 | [L2_lit_01](attempts/L2_lit_01.md) | Pending | Investigate deterministic polynomial evaluation of the optimized power deficit with an explicit precision scale. Review counting, approximation and oracle complexity. |
| Audit exact scalar oracle obstruction | A6 | [A6_exact_01](attempts/A6_exact_01.md) | Pending | Independently audit I5–7 exact scalar access and T6 bit cost estimates. |
| Continuum of rates with prescribed boundaries | R2 | [R2_boundary_01](attempts/R2_boundary_01.md) | Joint result proved | Realize separated or coincident thresholds for both growth laws simultaneously, with arbitrary endpoint sequences. |
| Normalize the power deficit using pairwise overlap | T9 | [T9_coord_05](attempts/T9_coord_05.md) | Proved in joint scope | Formalize a bounded integrand for the T2 importance proposal, unconditional normalization and uniform output error sufficient for all four tests. |
| Fourier theorem and sample-size manuscript | W4 | [W4_coord_04](attempts/W4_coord_04.md) | Validated | Write and validate the single-draw Fourier criterion and its finite and asymptotic implications. |
| Referee for Fourier theorem | V4 | [V4_referee_04](attempts/V4_referee_04.md) | Accepted | Fresh context review of W4 at 754c56b against frozen problem, Lean 01d1a31 and primary sources. |
| Scope and cost audit | A7 | [A7_scope_01](attempts/A7_scope_01.md) | Review recorded | Audit L2 deterministic cost lower bound, R2 thresholds, RateAndOracle and T9 normalization. |
| Correction preserving exact query replies | I8 | [I8_correct_01](attempts/I8_correct_01.md) | Verified | On finite alphabets obtain a TV-controlled positive probability matching every test in a finite-dimensional space from truncated discrepancy bounds. Extend to second moments if possible. |
| Separation from agreement counts | I9 | [I9_agree_01](attempts/I9_agree_01.md) | Verified | Formalize agreement count separation in L2-C using binomial moments, alternating sums and an explicit finite gap bound. |
| Scope of finite precision | W5 | [W5_coord_05](attempts/W5_coord_05.md) | Validated | Write and validate a manuscript on finite additive precision, exact boundary decisions and family-specific recovery. |
| Simplex optimization by multiplicative weights | T10 | [T10_coord_06](attempts/T10_coord_06.md) | Proved in joint scope | Prove a finite regret inequality and an explicit optimization guarantee for normalized scores with nonnegative supporting vectors. Track gradient precision and work. |
| Fresh referee for precision limits | V5 | [V5_referee_05](attempts/V5_referee_05.md) | Accepted | Fresh review of precision.md at cce7e0a against 2c59026 and primary literature. |
| Variance under coordinate permutations | I10 | [I10_agree_02](attempts/I10_agree_02.md) | Verified | Bound the second moment of linear queries on permuted polynomial words via centered coordinate projections and subset probabilities. |
| Independent verification of word and optimization methods | A8 | [A8_methods_01](attempts/A8_methods_01.md) | Review recorded | Audit I9 field realization and T10 multiplicative weights, followed by I10 variance and T10 supporting vectors. |
| Cyclic mask realization | I11 | [I11_mask_01](attempts/I11_mask_01.md) | Verified | Prove the finite transitive mask part of L2-S for the unrestricted risk and optimized score, including uniform optimality. |
| Online optimization from fresh samples | T11 | [T11_coord_07](attempts/T11_coord_07.md) | Proved in joint scope | Bound the error probability for one proposal vector per iteration by pathwise regret and elementary finite martingale moments. |
| Correlated intersections and two-sided hidden word laws | I12 | [I12_coord_08](attempts/I12_coord_08.md) | Pending | Seek incompatible coarse finite answers under deterministic exact unary queries with a shared positive scale by altering low-order agreement moments. |
| Adaptive probes and agreement | I13 | [I13_agree_03](attempts/I13_agree_03.md) | Verified | Quantify indistinguishability under deterministic adaptive scalar probes on words, with optional exact two-position marginal matching. |
| Independent review of word and mask constructions | A9 | [A9_discrepancy_01](attempts/A9_discrepancy_01.md) | Review recorded | Reconstruct and challenge I10 projection, permutation, variance and correction, then I11 and I13 as available. |
| Two-observation application of matched agreement probes | I14 | [I14_agree_04](attempts/I14_agree_04.md) | Verified | Use masks to realize the finite adaptive query lower bound for high absolute accuracy on the actual unrestricted risk at n=2. |
| Common density quantization | T12 | [T12_coord_09](attempts/T12_coord_09.md) | Proved in joint scope | Replace pair-dependent truncation by a common relative grid of capped densities. Control the score and proposal mass before the two-coordinate convolution. |
| Finite certificates manuscript | W6 | [W6_coord_06](attempts/W6_coord_06.md) | Validated | Present the single-draw overlap tests, finite moment enclosure and relative grid guarantees of the certified target. |
| Tail of multiple word intersections | I15 | [I15_mask_02](attempts/I15_mask_02.md) | Verified | Prove the high-order gap bound under uniform two-coordinate marginals and derive a finite tail bound for the L2-R regime. |
| Fresh referee for certificates | V6 | [V6_referee_06](attempts/V6_referee_06.md) | Accepted | Review certificates.md at b5db924 against Lean 119f6cb, the frozen problem and primary literature. |
| Precision failure along both growth paths | I16 | [I16_agree_05](attempts/I16_agree_05.md) | Verified | Extend the exact scalar query lower bound to every n at least two and arbitrary sufficiently large M with shared overlap scale, then both growth paths. |
| Independent online and quantization review | A10 | [A10_online_01](attempts/A10_online_01.md) | Pending | Reconstruct and challenge T11 one-sample optimizer, T12 discretization, and their links to T9 and T10. |
| Threshold and boundary manuscript | W7 | [W7_coord_07](attempts/W7_coord_07.md) | Repeat queued | Write the verified R2 rate set and threshold realization theorems with the simultaneous quantifiers explicit. |
| Exact query manuscript | W8 | [W8_coord_08](attempts/W8_coord_08.md) | Repeat queued | Present I5–7 exact scalar query obstruction and finite family recovery with exact access restrictions. |
| Relative precision with a shared scale | I17 | [I17_mask_03](attempts/I17_mask_03.md) | Verified | Combine the I15 bounds and matched mask queries to exclude relative accuracy 1/(128 t!) for the two targets within an explicit budget. |
| Prefix distribution approximation | T13 | [T13_coord_10](attempts/T13_coord_10.md) | Joint check running | Construct consistent bin probabilities from dyadic cumulative replies and bound tensor and proposal perturbation. Corrected masses can be non-dyadic rationals. |
| Boundary realization referee | V7 | [V7_referee_07](attempts/V7_referee_07.md) | Accepted | Review boundaries.md at 5752cc9 against RateAndOracle and primary sources. |
| Exact-query referee | V8 | [V8_referee_08](attempts/V8_referee_08.md) | Accepted | Review exact-queries.md at 5752cc9 against RateAndOracle and primary sources. |
| Exact scalar cost review | A11 | [A11_cost_02](attempts/A11_cost_02.md) | Review recorded | Check all finite and path quantifiers for I14 budget, I15 tail, I16 absolute precision, I17 relative precision and their common replay type. |
| Convolution for the tilted pair sampler | T14 | [T14_convolution_01](attempts/T14_convolution_01.md) | Joint check running | Prove efficient forward and backward sampling identities for finite exponent bins tilted by a pair minimum using polynomial two-coordinate sum states. |
| Finite pushforward of the density grid | T15 | [T15_pushforward_01](attempts/T15_pushforward_01.md) | Joint check running | Realize rounded product-vector expectations exactly as finite path means over a one-draw alphabet with arbitrary ordering and a measurable index on individual observations. |
| Assembling the sample error bound | T16 | [T16_coord_11](attempts/T16_coord_11.md) | Joint check running | Connect approximate per-pair projected objectives to the Fourier score and transfer the online optimizer guarantee to approved outputs. |
| Pi build and replay memory | H1 | [H1_coord_12](attempts/H1_coord_12.md) | Build recovered | Prevent repeated Lake module-system warnings from consuming memory during deep proof builds, without changing pins, statements or either verification kernel. |
| Independent sampling review | A12 | [A12_sampling_01](attempts/A12_sampling_01.md) | Review recorded | Audit the finite probability oracle, repeat perturbation, pushforward and convolution T13–15, then T16 assembly. |
| Overlooked coarse lower bounds | I18 | [I18_correlated_01](attempts/I18_correlated_01.md) | Pending | Independently seek an incompatibility for coarse square-root comparison or success exponents with a shared positive scale. Review high-degree or geometrically correlated laws. |
| Rational optimization steps | T17 | [T17_gain_01](attempts/T17_gain_01.md) | Joint check running | Derive polynomially sized rational gains for the sequential optimizer using powered comparisons to avoid root evaluation. Formalize the comparison and accuracy guarantees. |
| Exact sampling and random bits | T18 | [T18_random_01](attempts/T18_random_01.md) | Joint check running | Prove a bounded-cost uniform integer sampler with a failure flag and an inverse cumulative lookup with a logarithmic comparison budget for arbitrary finite rational masses. |
| Explicit sampling budgets | T19 | [T19_coord_13](attempts/T19_coord_13.md) | Joint check running | Give polynomial integer choices of the grid, prefix precision, rational gain resolution and optimizer horizon for a stated positive scale. Combine T13–17 and one-letter overlap. |
| Independent estimator and arithmetic audit | A13 | [A13_arithmetic_01](attempts/A13_arithmetic_01.md) | Review recorded | Check the conjunction at 4553e73, final sampling bound at bcc3188, T17 gains and T18 exact bits. Independently reproduce proofs and diagnostic examples and identify remaining cost gaps. |
| Integer weights for tilted sampling | T20 | [T20_counts_01](attempts/T20_counts_01.md) | Joint check running | Show that the corrected dyadic replies and rational grid give a common integer denominator and finite numerator bounds for every choice in the two-coordinate sampler. |
| Finite random-bit probability of error | T21 | [T21_coord_14](attempts/T21_coord_14.md) | Joint check running | Compose bounded rejection primitives with the actual tilted proposal and the optimizer, explicitly controlling the probability of rejected draws and bad outputs. |
| Audit high-order label projections | A14 | [A14_geometric_01](attempts/A14_geometric_01.md) | Review recorded | Independently test the I18 geometric construction, threshold, exponent and grid claims, challenge the relabeling obstruction and compare to primary sources. |
| Simultaneous confidence for both growth laws | T22 | [T22_allcells_01](attempts/T22_allcells_01.md) | Joint check running | Turn per-cell failure at most 2/K into one simultaneous event for every sample size and label count, including both growth laws and every positive real rate. Prove the measure bound without cross-cell independence. |
| Independent review of finite bits and simultaneous validity | A15 | [A15_coupling_01](attempts/A15_coupling_01.md) | Review recorded | Challenge T20–22 exact draws, integer costs and simultaneous confidence conclusions. Check the joint computation scope against the frozen tests. |
| Coupling finite laws | T23 | [T23_allcells_02](attempts/T23_allcells_02.md) | Joint check running | Construct a joint probability space for finite output laws at all pairs n,M, suitable for simultaneous confidence with arbitrary dependence. |
| Output laws of bounded computations | T24 | [T24_coord_15](attempts/T24_coord_15.md) | Joint check running | Construct explicit finite laws for the capped estimator including a failure atom. Connect each complete terminal law to a joint confidence theorem. |
| Operational meaning of adaptive finite random tapes | T25 | [T25_tapes_01](attempts/T25_tapes_01.md) | Joint check running | Realize a depth-H adaptive tree of exact integer sampling calls by independent finite fair bits, and prove that its unconditional test probability is the recursive sum with local tape subweights. |
| Verified normalized proposal, finite optimization and quantization | W9 | [W9_optimizer_01](attempts/W9_optimizer_01.md) | Repeat queued | Write a manuscript from the verified Streaming theorem including exact hypotheses, proof maps and the mathematical distinction between conditional concentration and unconditional estimation. |
| Realization of the complete sampler on finite tapes | T26 | [T26_coord_16](attempts/T26_coord_16.md) | Joint check running | Construct a bounded decision tree for every positive-scale cell whose output law is exactly the capped recursion. Prove a fixed upper bound on the fair bit budget. |
| Audit realization of probability and output laws | A16 | [A16_execution_01](attempts/A16_execution_01.md) | Accepted | Challenge the finite-bit tree, terminal measure, coupling and confidence link T23–26 and independently reproduce operational diagnostics. |
| Fresh referee for optimizer manuscript | V9 | [V9_referee_09](attempts/V9_referee_09.md) | Accepted | Independently referee optimizer.md at 92cd58b against the verified scope of Streaming at e6d5475 and the complete brief. |
| Accuracy relative to the original Fourier score | T27 | [T27_coord_17](attempts/T27_coord_17.md) | Compiled, pending replay | Strengthen the successful output event to compare with the actual Fourier score of the supplied experiment and derive a tunable relative precision bound. |
| Implicit integer lookup for large rows | T28 | [T28_interval_01](attempts/T28_interval_01.md) | Compiled, pending replay | Exhibit and verify a full-code prefix lookup using only two cached endpoints plus logarithmically many CDF calls for each retained letter row, with exactly the desired law. |
| Finite work for the pair convolution | T29 | [T29_table_01](attempts/T29_table_01.md) | Compiled, pending replay | Verify the size, arithmetic operations and integer values of an explicit shared table schedule for pair forward states without enumerating full codes. |
| Interim requirements review | A17 | [A17_scope_01](attempts/A17_scope_01.md) | Review recorded | Compare the verified and in-progress results with the full brief, independently test for missing mathematical implications and computational gaps, and recommend concrete next work. |
| Exact finite sample membership through all orders | T30 | [T30_coord_18](attempts/T30_coord_18.md) | Compiled, pending replay | Prove equality-sensitive necessary and sufficient tests for each sample size by varying the order of the one-letter Fourier kernel and proving uniform convergence with a finite order gap. |
| Deterministic scalar precision paper | W10 | [W10_cost_01](attempts/W10_cost_01.md) | In review | Write a preprint on the verified deterministic query lower bounds, including absolute and relative accuracy on both paths and the surviving coarse comparison. |
| Pilot overlap calls without a scale promise | T31 | [T31_coord_19](attempts/T31_coord_19.md) | Compiled, pending replay | Verify a polynomial precision screening method preserving tests 2–4 even when an unbounded one-draw scale precludes uniform finite relative accuracy. |
| Shared powers and terminal masses | T32 | [T32_table_02](attempts/T32_table_02.md) | Compiled, pending replay | Derive an integer schedule with explicit work for terminal reweighting, per-pair totals and the proposal mass using the shared forward tables. |
| Counted pooled sampling and optimization | T33 | [T33_coord_20](attempts/T33_coord_20.md) | Pending | Drive pooled pair, terminal and backward draws on explicit finite tapes with counted prefix calls, then iterate through the optimizer and prove the exact terminal law and work per path. |
| Direct accuracy and order audit | A18 | [A18_order_01](attempts/A18_order_01.md) | Review recorded | Independently reconstruct and challenge the concrete estimator accuracy, all-orders finite sample tests and scale-free limits. Check the formal scope, literature and exact diagnostics. |
| Operational cost audit | A19 | [A19_runtime_01](attempts/A19_runtime_01.md) | Pending | Independently audit counted queries and integer table execution in T28–29, T32 and T33. Test pathwise costs against the numerical precision and access assumptions. |
| Fresh referee for the deterministic query preprint | V10 | [V10_referee_10](attempts/V10_referee_10.md) | Pending | Review query-cost.md at 84431f9 against the six scopes of CostObstruction, the mathematical brief and primary sources. |
| Registers and stage arithmetic | T34 | [T34_register_01](attempts/T34_register_01.md) | Pending | Bound all intermediate integer registers of Work.advance and count the gain evaluation operations or calls on the actual finite path. |
| Register and full path audit | A20 | [A20_runtime_02](attempts/A20_runtime_02.md) | Pending | Extend A19 to the T34 reachable-state invariants, arithmetic and operation counts, including all completed prefixes before rejection. |
| Effective radix decoding | T35 | [T35_radix_01](attempts/T35_radix_01.md) | Pending | Verify the cost and explicit digit formula of an efficient ordered decoder for each pair and the integer data passed to Work.advance. |

Before proposing completion, have an independent reviewer check for missed approaches and compare the evidence with the [completion criteria](BRIEF.md#persistence-and-completion). Record the review below. Any outstanding requirement stays open unless a verified theorem settles it or proves it impossible.

| Requirement and scope | Verified claim and proof reference | Unresolved cases or routes | Independent reviewer and verdict |
| --- | --- | --- | --- |

## Comparing results

For each construction and claimed obstruction, complete the corresponding sections in the [attempt record](attempts/TEMPLATE.md). Link the evidence for finite accuracy, the error exponent, the success exponent and both critical growth rates. Keep the exponential and linear regimes separate. Compare the original mixture with the true error before assessing any further loss.

## How to claim work

1. Read the [coordination instructions](../AGENTS.md#when-a-research-run-is-authorised) and the latest board. Choose a specific question or a distinct approach. Copy [the record](attempts/TEMPLATE.md) to `research/attempts/<ID>_<agent>_<number>.md`. Enter the agent, scope, starting revision and dependencies.
2. Have the coordinator publish the record and its link in the same board update before starting. Set the row to `Active`. Concurrent approaches use distinct rows and records. If another agent updated the board first, reread it and reconcile the changes. Never overwrite another claim.
3. Keep the history of every attempt, including dead ends. Give each mathematical claim its own identifier and one of `proved`, `sketch`, `heuristic` or `conjectural`. A failed attempt is an outcome. A disproof is a separate claim subject to the same verification standard.
4. Add a row below for each claim requiring review. A different agent claims the audit before beginning. Link all evidence to the precise revision. Mark unresolved objections and any affected downstream claims in the attempt record.

## Independent audit and verification

| Claim and record | Claim label | Independent auditor | Derivation, challenge and sources | Independent computation, if applicable | Lean declaration, axiom audit and independent replay | Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| T1-A–F at `6918624` | sketch | [audit](attempts/A1_audit_01.md) | Reviewed | See audit | Pending | Open |
| I1.1–4 at `6918624` | sketch | [audit](attempts/A1_audit_01.md) | Reviewed | See audit | Pending | Open |
| I2.1–3 at `6f558f6` | sketch | [audit](attempts/A1_audit_01.md) | Reviewed | See audit | Pending | Open |
| E1-R, L1-R at `c815492` | proved | [audit](attempts/A1_audit_01.md) | Scope checked | Analytic | [Both kernels](logs/rates-c815492.log) | Only the simultaneous path realization theorem |
| N1 transfer at `c815492` | sketch | [audit](attempts/A1_audit_01.md) | Scope checked | Analytic | Pending | Open |
| F1 at `39492f2` | proved | [refcheck](attempts/A2_refcheck_01.md) | No unresolved objection | Analytic | [F1 replay](logs/f1-a0bfb55.log) | Exact frozen type accepted |
| X1 with T3 score at `9d3fb37` | proved | [refcheck](attempts/A2_refcheck_01.md) | No unresolved objection to inequalities | Analytic | [Both kernels](logs/comparison-9b2858b.log) | Infinite analytic size |
| T2 at `790ef46`, A2-G/R and I3 | sketch | [cost_review](attempts/A3_cost_01.md) | Independent derivation complete | See A3 | Pending | Open |
| T4-A/B/D, T5 identity, P1, X2 and R1 through `a9c60fd` | proved | [fourier_audit](attempts/A4_fourier_01.md) | Scope checked | See A4 | [Both kernels](logs/synthesis-01d1a31.log) | No cost theorem |
| I3 at `8e22b0a` | proved | [A3](attempts/A3_cost_01.md), [A4](attempts/A4_fourier_01.md) | No open objection | Analytic | [Both kernels](logs/gap-722fa9d.log) | Scalar information only |
| C1, T6, T7 and T8 within joint scope | proved | [A5](attempts/A5_oracle_01.md) and [A6](attempts/A6_exact_01.md) | Cost claims separate | Exact rational diagnostics | [Both kernels](logs/certified-18ee791.log) | No polynomial bound |
| I4 at `f9dc391` | proved | [A5](attempts/A5_oracle_01.md) | No objection in stated model | See A5 | [Both kernels](logs/precision-2c59026.log) | Finite additive tolerances only |
| I5–7 through `1d50900` | proved | [A6](attempts/A6_exact_01.md) | Clarifications accepted | See A6 | [Replay](logs/rate-oracle-f2b5fa1.log) | Exact adaptive queries |
| L2, T9, I8 | sketch | [A7](attempts/A7_scope_01.md) | Scope reviewed | See audit | Pending | Open |
| R2 | proved | [A7](attempts/A7_scope_01.md) | Scope accepted | Analytic | [Both kernels](logs/rate-oracle-f2b5fa1.log) | Includes every positive rate |
| I9, T10 | sketch | [A8](attempts/A8_methods_01.md) | No open objection to the stated scope | Exact rational checks | Pending | I10 and T11 require separate audits |
| I10, I11, I13 and I14 through `3c4d557` | sketch | [A9](attempts/A9_discrepancy_01.md) | Mask cardinality clarified | Three exact diagnostics | Pending | Limited to fine accuracy |
| T11 and T12 at `b7dd371`, joint replay `e6d5475` | proved in joint scope | [A10](attempts/A10_online_01.md) | No open objection | Exact diagnostics | [Both kernels](logs/streaming-e6d5475.log) | Finite input assumed |
| T9–12 at `e6d5475` | proved | [A7](attempts/A7_scope_01.md), [A8](attempts/A8_methods_01.md), [A10](attempts/A10_online_01.md) | Conditional finite scope | See audits | [Streaming](logs/streaming-e6d5475.log) | W9 with V9 |
| I8–11 and I13–17 | proved | [A11](attempts/A11_cost_02.md) | Six scopes accepted | Exact diagnostics | [Both kernels](logs/cost-obstruction-e6d5475.log) | Coarser output still possible |
| T13–19 | sketch | [A12](attempts/A12_sampling_01.md), [A13](attempts/A13_arithmetic_01.md) | Dyadic input, rational masses, fixed replies | Exact diagnostics | Pending | No independence of adaptive choices assumed |
| I18 | sketch | [A14](attempts/A14_geometric_01.md) | Realizations for raw queries depend on procedure | Exact diagnostics | Open | Restricted label arity |
| T20–22 | sketch | [A15](attempts/A15_coupling_01.md) | Scope accepted | Exact diagnostics | Pending | Count rejection as failure |
| T23–26 | sketch | [A16](attempts/A16_execution_01.md) | Scope accepted | Exact tape counts | Pending | Explicit tree size can exceed time budget |

## Handover

| Attempt ID | Latest revision and record | Open objections or missing checks | Next action and owner |
| --- | --- | --- | --- |
| F1, W1 | [F1](attempts/F1_formal_01.md) at `39492f2` | Referee accepted `1ea29c1` | [V1](attempts/V1_referee_01.md) complete and clean repeat passed |
| E1/L1 and R1 | [realization](attempts/E1_coord_01.md) at `c815492`, [countable assignment](attempts/R1_coord_02.md) at `dbf0692` | R1 proved by joint replay | R2 proved by joint replay, V7 accepted W7, repeat pending |
| T3 and X1 | [X1](attempts/X1_coord_01.md) at `9d3fb37` | Unbounded moment expansion | W2 validated at `64169cb`, T4 verified by synthesis |
| I3 | [Gap](attempts/I3_formal_02.md) at `8e22b0a` | Scalar obstruction cannot exclude richer methods | V3 accepted W3, clean repeat at `722fa9d` passed |
| T4 and X2 | [Fourier](attempts/T4_construct_03.md) at `e176667` | Numerical integration and formal cost | Synthesis passed at `01d1a31`. V4 accepted `c0917dd`, clean repeat passed. |
| T2 and I4 | [pair sampling](attempts/T2_coord_01.md) and [precision](attempts/I4_precision_01.md) | No verified polynomial cost proof | I4 proved at `2c59026`. See I5–7 for exact scalar access. |
| C1, T6, T7, T8 | [A5](attempts/A5_oracle_01.md) and [combined type](../Statement/Certified.lean) at `119f6cb` | Finite estimates require an integral oracle plus exact zero detection, superpolynomial cost | Verified `MinimaxTesting.Experiment.certified` at `18ee791`. V6 accepted W6 and the clean repeat at `119f6cb` passed. |
| I5–7 | [Algebra](attempts/I5_construct_07.md), [realization](attempts/I6_binary_01.md), [adaptive queries](attempts/I7_coord_04.md) | Exact scalar cost model narrower than parameterized transforms | A6 accepted. Both kernels accepted with R2 using `MinimaxTesting.rateAndOracle` at `f2b5fa1` using source `4a2bb88`. |
| L2, I8, I9 | [L2](attempts/L2_lit_01.md) at `9ce2a7c` | Coarse guarantees survive the proposed deterministic lower bound | See the verified CostObstruction scope below. |
| T9 | [Pair proposal](attempts/T9_coord_05.md) at `c4a92e0` | Output accuracy conditional on error hypotheses | [Both kernels](logs/streaming-e6d5475.log) at `e6d5475`. V9 accepted the revision at `07789c2`. |
| I11 and I13–17 | [CostObstruction](../Statement/CostObstruction.lean) at `e6d5475` | Relative tolerance depends on degree. No obstruction for a common coarse output. | A11 accepted the scope. [Both kernels accepted](logs/cost-obstruction-e6d5475.log). W10 revised at `5c9de2f`. V10 review and clean repeat. |
| T13–16 | [Prefix law and expectations](../Statement/PrefixProduct.lean) at `807b689` | Joint target at `4553e73` pending both replays | T14 at `2908eb5`, T15 at `35ffa88`, T16 at `4c73fef`. A12 reviewed through `a514034`. A13 accepted T16 final steps, T17, T18 and T19. |
| T17–19 | [Scale and sampler](../Statement/SamplingBudget.lean) at `bcc3188` | No verified bit or time complexity of the entire implementation | Joint arithmetic at `19a2407`, included in Computation. |
| I18 | [Geometric pairs](attempts/I18_correlated_01.md) at `3907994` | Sketch only, limited label access | A14 recorded scope and further sketches. No general query obstruction. |
| T20–26 | [Computation](../Statement/Computation.lean) at `4639118` | A16 accepted the stated scope. Formal replay and full implementation cost pending | [T20](attempts/T20_counts_01.md) integer rows, [T21](attempts/T21_coord_14.md) capped probabilities, [T22](attempts/T22_allcells_01.md) simultaneous tests, [T23](attempts/T23_allcells_02.md) coupling, [T24](attempts/T24_coord_15.md) output laws, [T25](attempts/T25_tapes_01.md) fair tapes, [T26](attempts/T26_coord_16.md) tree. |
| T27 | [Score of the given experiment](attempts/T27_coord_17.md) | Compiled at `da0f660`. Direct tunable error | A18 accepted the scope, joint replay pending. |
| T30 | [Order tests](attempts/T30_coord_18.md) | Compiled at `b81fd23`. Exact sample membership | A18 accepted the scope, joint replay pending. |
| T31 | [Pilot](attempts/T31_coord_19.md) at `abf7ed4` | Deliberately loses finite accuracy on quiet cells | A18 accepted the scope after clarifying label growth. Export screen and screened_grids. |
| A17 | [Interim review](attempts/A17_scope_01.md) | Computational account incomplete | T30 addresses equality. T31 addresses unbounded overlap scales for asymptotics. A fresh scope review remains necessary at the end. |
| T28, T29, T32 | [Interval](attempts/T28_interval_01.md), [forward](attempts/T29_table_01.md) and [assembly](attempts/T32_table_02.md) at `dd40e7f` | A19 in progress | Include Interval.pair_law and Table.assembly in the next joint target. |
| T33–34 | [Loop](attempts/T33_coord_20.md), [state](attempts/T34_register_01.md) | Work modules through `4d845d3`. Full check and A19 pending. | Finish WorkDeliver and integer size bounds. Explicit sharing fix in WorkRow, rerun development checks. |

### Active verification queue

The command in each log header is the reproduction command. Use the [pinned environment](ENVIRONMENT.md) and examine processes before restarting. Check all frozen hashes before and after builds. Preserve the exact log including exit status. Large logs can be compressed losslessly with an audit excerpt. The failed Streaming build and successful recovery are recorded in [H1](attempts/H1_coord_12.md).

* W1–6 clean repeats passed. W6 has a [compact log](logs/clean-certified-119f6cb.log) and a [lossless copy](logs/clean-certified-119f6cb.log.gz).
* In the detached checkout `.lake/fresh` at `4639118`, `.lake/after-joint` runs `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` into `.lake/computation.log`. Its printed type includes the Sampling and Arithmetic conjunctions. Archive the log after exit status is available.
* After the Computation export, `.lake/repeats` launches `.lake/clean-second` for four repeat checks. The independent detached checkout `.lake/validation` runs RateAndOracle at `4a2bb88` and Computation at `4639118`. The independent checkout `.lake/recheck` runs Streaming and CostObstruction at `e6d5475`. Inspect `.lake/clean-{rate-oracle,streaming,cost-obstruction,computation}.log`. These use the unchanged verification script and pinned packages. The local launcher `.lake/replay-one` uses a shared lock from build through export. There is no swap. Avoid concurrent large exports. Do not count partial logs or individual .olean files as evidence of a replay.

## Manuscripts and final review

| Preprint and revision | Theorem to Lean mapping | Certified computations, if any | Fresh referee and report | Coordinator and repeat checks | Outstanding objections | Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| [Mixture](manuscripts/mixture.md) revised after `e18b6d5` | [F1](attempts/F1_formal_01.md), validation source `9b2858b` | None | [referee](attempts/V1_referee_01.md) | [Clean repeat](logs/clean-f1-9b2858b.log) | Both abstract issues resolved at `1ea29c1` | Validated |
| [Moments](manuscripts/moments.md) revised at `64169cb` | [X1](attempts/X1_coord_01.md), [E1](attempts/E1_coord_01.md) | None | [referee](attempts/V2_referee_02.md) | [Realization accepted](logs/clean-rates-9b2858b.log), [comparison accepted](logs/clean-comparison-9b2858b.log) | V2 accepted corrections | Validated |
| [Equal mixture tables](manuscripts/mixture-gap.md) revised at `7621da7` | [I3](attempts/I3_formal_02.md) | None | [referee](attempts/V3_referee_03.md) | [Clean repeat](logs/clean-gap-722fa9d.log) | V3 accepted corrections | Validated |
| [Fourier bounds](manuscripts/fourier.md) revised at `c0917dd` | [X2](attempts/X2_coord_02.md), [P1](attempts/P1_coord_01.md), [R1](attempts/R1_coord_02.md) | None | [V4](attempts/V4_referee_04.md) | [Clean repeat](logs/clean-synthesis-01d1a31.log) | Corrections accepted | Validated |
| [Finite precision](manuscripts/precision.md) revised at `8bd6b0e` | [I4](attempts/I4_precision_01.md) | None | [V5](attempts/V5_referee_05.md) | [Clean repeat](logs/clean-precision-2c59026.log) | Corrections accepted | Validated |
| [Finite certificates](manuscripts/certificates.md) revised at `84f8552` | [Joint declaration](../Statement/Certified.lean) | None | [V6](attempts/V6_referee_06.md) | [Clean repeat](logs/clean-certified-119f6cb.log) | V6 accepted corrections | Validated |
| [Rate boundaries](manuscripts/boundaries.md) revised at `89c35fb` | [R2](attempts/R2_boundary_01.md) | None | [V7](attempts/V7_referee_07.md) | Queued at `4a2bb88` | V7 accepted corrections | Pending repeat |
| [Exact queries](manuscripts/exact-queries.md) revised at `b30b89c` | [I7](attempts/I7_coord_04.md) | None | [V8](attempts/V8_referee_08.md) | Queued at `4a2bb88` | V8 accepted corrections | Pending repeat |
| [Optimizer](manuscripts/optimizer.md) at `07789c2` | [W9](attempts/W9_optimizer_01.md), [joint scope](../Statement/Streaming.lean) | None | [V9](attempts/V9_referee_09.md) | Queued at `e6d5475` | V9 accepted corrections | Pending repeat |
| [Query cost](manuscripts/query-cost.md) revised at `5c9de2f` | [W10](attempts/W10_cost_01.md), [joint type](../Statement/CostObstruction.lean) | None | [V10](attempts/V10_referee_10.md) | Queued at `e6d5475` | Review in progress | Pending |

Apply the [verification requirements](BRIEF.md#research-procedure) to each result before drafting. Record validation only after the referee and coordinator have completed their independent checks.
