# W12 · Finite tapes and simultaneous minimax bounds

[Board](../BOARD.md#work-available) · [Manuscript](../manuscripts/tapes.md) · [Source map](../manuscripts/tapes.md#formal-record) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | W12_tapepaper_01 / W12 |
| Agent and date claimed | tapepaper, 2026-12-21 |
| Starting revision | `a2e1b67741928584a8cf9ebd82c3acf0c90ad9165a8c748c533aa6c2ddad4254` |
| Published claim | `19c51b19196061e61d328e2e78367b2ced188019d578726618c46c3c4e67c794` on `research/strong-converse` |
| Exact question and method | Write from the verified integer row, capped tape and simultaneous probability claims including the silent branch and exact probability spaces. |
| Dependencies and their verification status | [Computation](../../Statement/Computation.lean#L87-L98) at `4639118` passed both kernels, covering the stated portions of T13–26 and the analytical comparisons. The separate [scalar comparison](../manuscripts/mixture-gap.md) uses the verified Gap.recovery at `722fa9d`. |

## Claims

The following labels refer to the mathematical results in the linked Lean scopes. Manuscript validation is separate. Write $r$ for the frozen risk and $B_{\rm mix}$ for the full mixture converse. Positive cells and all symbols for the budgets use [§1](../manuscripts/tapes.md#inputs-and-parameters). In particular the prefix replies are fixed before sampling, exact at the endpoints and within $2^{-s}$ on every prefix of every pair. Only distinct pairs require dyadic replies in $[0,1]$. The [ideal sampling result](../manuscripts/sampling.md) is used at the same $K$.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument and dependencies |
| --- | --- | --- | --- |
| W12-I, Theorem 1 | Every positive cell, any allowed orders and replies. The four integer rows at scales $2W,W,D^{m+1},D$ give the stated normalized choices when positive and have totals at most $2^B$. Every word has coordinate numerators bounded by $E_0M^n$ over $E_0$. Raw interior error at most $2^{-(s+1)}$ suffices after clipping and rounding. | proved | [Counts.Guarantees](../../Statement/CountsResult.lean#L13-L67), [Counts.Rounding](../../Statement/CountsRounding.lean#L84-L91), [Cap.BudgetClaims](../../Statement/ComputationBase.lean#L156-L184). [T20](T20_counts_01.md) and [T21](T21_coord_14.md). |
| W12-R, Theorem 2 | Every positive integer row, enumeration, prefix and natural cap $R$ at width $\lceil\log_2T\rceil$. Unconditional branch mass is $\rho_R(T)$ times the normalized count. On a positive cell the capped recursion for any final event retains between $(1-2^{-R})^H$ and one times its ideal mass. Every integer $K>0$ with the prescribed $N,R$ gives missing good mass at most $2/K$. | proved | [Cap.TapeClaims and BudgetClaims](../../Statement/ComputationBase.lean#L145-L184), [Cap.run_bound and failure](../../Statement/CapRun.lean#L18), [ArithmeticClaims](../../Statement/ComputationBase.lean#L118-L140). [T18](T18_random_01.md), [T19](T19_coord_13.md) and [T21](T21_coord_14.md). |
| W12-T, Theorem 3 | Every tree of the specified type, cap and real payoff has the exact tape expectation identity. Every positive cell with $K=2Ln(n+1)M(M+1)$, integer $L>0$, admits a tree for all terminal tests at that cap. At most $HBR$ bits on every tape. The uniform law gives bad probability at most $2/K$, counting every abort and every completed report failing the stated test. The all-zero overlap cell has risk zero and an approved singleton zero law with empty bad set. | proved | [Tapes.Guarantees](../../Statement/Tapes.lean#L132-L156), [Cap.LawClaims, ExecutionClaims and silent branch](../../Statement/Computation.lean#L19-L98). [T24](T24_coord_15.md), [T25](T25_tapes_01.md), [T26](T26_coord_16.md). |
| W12-C, Theorem 4 | Any array of finite probability vectors admits measurable maps of one common uniform variable with those marginals. For each fixed set of data satisfying ValidLaw on all valid cells, a measurable event of probability at least $1-1/(2L)$ excludes all bad indices. Any supplied coupling with outer failure probabilities bounded by $2/K$ has upper tail bound $1/(Ld_0 e_0)$ and almost sure eventual avoidance uniform in $M\ge2$. | proved | [AllCells.Coupling](../../Statement/AllCellsCouplingTests.lean#L20-L40), [AllCells.Guarantees](../../Statement/AllCellsTests.lean#L130-L150). [T22](T22_allcells_01.md) and [T23](T23_allcells_02.md). |
| W12-S, Theorem 5 | Under Theorem 4 with approval off bad indices, its confidence event gives Bounds at every admissible pair and Samples for every label path and every $0<\varepsilon<1$. BothGrids holds on that event and almost surely for both grids and all $\gamma>0$ simultaneously. | proved | [AllCells.Bounds, Samples, BothGrids and guarantees](../../Statement/AllCellsTests.lean#L33-L150) with [FourierTests.Tests](../../Statement/FourierTests.lean#L76) and [Approved](../../Statement/ScorePrecision.lean#L12). [T22](T22_allcells_01.md), [T23](T23_allcells_02.md). |
| W12-G, scalar comparison | One array exhibits exponents $\gamma$ for success and $\gamma/2$ for the mixture complement at every exponential rate $\gamma>0$. Every eventually valid lower bound in $[0,r]$ has complementary exponent zero at each linear rate. | proved | [Gap.recovery](../../Statement/GapRecovery.lean#L84), [I3](I3_formal_02.md). |

## Attempt history

On 2026-12-21 after the publication at `19c51b1`, I checked the combined declaration, the source definitions and component proofs at `4639118` against the audits. I traced the positive row totals through the tilted endpoint and backward recursion and separated the ideal event, retained subprobability, complete law and uniform tape law. The manuscript uses the per-cell laws as inputs to the separate array implication. The export contains both conjuncts. It does not quantify a family of experiment-specific programs followed by a single joint event in one assertion.

Two scope limits matter. Approval needs a Fourier witness with matching scalar values and gives no numerical guarantee here for the exact Fourier score of the supplied experiment. The existential tree matches the capped accumulator law for every payoff at the chosen cap. It provides no cost estimate for evaluating an arbitrary cumulative row or constructing the tree. No subsequent execution or screening claims enter W12.

## Tightness and cost

Use one array indexed by $(n,M)$ for every rate. The exponential path uses $m_E=\lceil\exp(n\gamma)\rceil$ and the linear path $m_D=\lceil n\gamma\rceil$ on admissible indices. Both exponent limits mean the lower and upper limits separately, with $-\log0=+\infty$. W12-S gives the finite results on the simultaneous event and the asymptotic results also almost surely.

| Test | Full mixture versus $r$ | Score $y$ from W12-S |
| --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B_{\rm mix}\le r$ | Same inequalities, $1-\sqrt{1-B_{\rm mix}}\le y\le1-(1-B_{\rm mix})^2$ and the sample and permanent-set inclusions in §6. |
| Error exponent | Both limits match $r$ on the exponential path and on the linear path. | Both limits match $r$ and $B_{\rm mix}$ separately on both paths. |
| Success exponent | W12-G permits a factor-two loss on exponential paths. Both linear limits vanish. | Both limits match $1-r$ on exponential paths by the $9/4$ comparison. Both vanish on linear paths. |
| Rates with error tending to zero or one | Both sets match $r$, including boundaries, on each path. | Each set and all boundary memberships agree on the exponential path and on the linear path. All real limits of $r$ and $y$ agree. |

The [budget table](../manuscripts/tapes.md#7-what-the-budget-measures) substitutes both paths into the same formulas. For $m=M,m_E,m_D$ write $b_m$ for the input scale and evaluate $d_m,s_m,N_m,H_m,B_m,R_m$ at $(n,m,b_m,L)$. Put $C_m=(d_m+2)^m$. These counts concern parameter sizes and the tape law only.

| Quantity | General cell | Exponential | Linear |
| --- | --- | --- | --- |
| Prefix input | Slots $C_M$ in each ordered pair, $2^{-s_M}$ error | $C_{m_E}$ and $2^{-s_{m_E}}$ | $C_{m_D}$ and $2^{-s_{m_D}}$ |
| Optimization | $M$ nonnegative weights, one sum constraint, $N_M$ stages | $m_E$ weights and $N_{m_E}$ stages | $m_D$ weights and $N_{m_D}$ stages |
| Fair bit bound | $H_M B_M R_M$ | $H_{m_E}B_{m_E}R_{m_E}$ | $H_{m_D}B_{m_D}R_{m_D}$ |

The silent branch needs the input that every off-diagonal overlap vanishes. The positive branch takes the scale witness and fixed cumulative probability functions on the joint vector of one-observation densities. The accuracy of raw queries, if used, is $2^{-(s_m+1)}$. No bound is proved here on the cost of obtaining these inputs, the number of distinct oracle calls along an efficient implementation, its total work or working memory. A tree with a tape of length $HBR$ has a tape space of cardinality $2^{HBR}$. The probability proof does not require interpreting that cardinality as an execution cost. W12 makes no impossibility claim.

## Independent review

[A15](A15_coupling_01.md) checked T20–22, including the integer scales, local rejection counts, conditional bias, tail argument and both paths. [A16](A16_execution_01.md) checked the full law, padding, realization, silent cell and quantifier order for T23–26. Their exact diagnostics are separate from the proof. [A12](A12_sampling_01.md) and [A13](A13_arithmetic_01.md) cover the ideal sampler used by W12-R. The primary comparisons in §§3 and 5 were checked against [Saad et al., Algorithm 3](https://arxiv.org/pdf/2003.03830#page=5), [Vákár and Ong, §10, Lemmas 5–6](https://arxiv.org/pdf/1810.01837v2#page=29) and [Howard et al., Appendix A.1, equation (46)](https://arxiv.org/pdf/1810.08240#page=26). No priority claim or numerical evidence is used.

## Formal verification

The [pinned environment](../ENVIRONMENT.md) uses Lean 4.37.0-rc1, its bundled Lean4Lean and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Each row below records the verification already performed. Both logs show successful frozen checks, transitive axioms `propext`, `Classical.choice` and `Quot.sound` only, Lean acceptance, independent kernel replay and exit 0.

| Claims and exact type | Revision, module and declaration | Reproduction command | Evidence |
| --- | --- | --- | --- |
| W12-I/R/T/C/S [joint type](../../Statement/Computation.lean#L87-L98) and [base](../../Statement/ComputationBase.lean#L17-L192) | `46391183f3f36a29d6eaf2aac7d5a4d5a622d1634e93b7ec46aabc2cf3bf55a0`, `Statement.Computation`, `MinimaxTesting.computation` | `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` | [Replay of 54,626 declarations](../logs/computation-4639118.log) |
| W12-G [joint type](../../Statement/GapRecovery.lean#L84) | `722fa9d6189265c2eae6b7b4b1d065931afb326a613cb598daa33fc8139383af`, `Statement.GapRecovery`, `MinimaxTesting.Gap.recovery` | `bash scripts/verify.sh theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [Replay of 34,401 declarations](../logs/gap-722fa9d.log), [clean repeat](../logs/clean-gap-722fa9d.log) |

## Outcome

The [manuscript](../manuscripts/tapes.md) awaits a fresh referee and the coordinator's clean repeat of Computation at `4639118`. The [board](../BOARD.md#research-avenues) tracks the separate computational requirements. This writing attempt ran no Lean jobs.

## Referee decision

[Fresh review](V12_tapecheck_01.md) of `e5922e0` led to corrections at `d930a05`. The revised paper uses empirical tape frequencies for general tree nodes and the closed count formula only at the specified widths. The referee accepted the changes. Independent validation is running in a separate checkout of `4639118`.

## Final validation

**Validated 2026-12-21.** The [fresh referee](V12_tapecheck_01.md) accepted the manuscript at `d930a05`. The coordinator independently ran `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` in the [pinned environment](../ENVIRONMENT.md) at detached revision `4639118`. All frozen checks passed. The transitive axiom list was `[propext, Classical.choice, Quot.sound]`. Lean accepted and Lean4Lean replayed 54,626 declarations with exit 0. See the [log](../logs/clean-computation-4639118.log). No open referee objection remains in this scope.
