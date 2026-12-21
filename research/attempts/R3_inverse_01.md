# R3. Independent prescriptions on the two growth grids

[Board](../BOARD.md) · [Verification environment](../ENVIRONMENT.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | R3_inverse_01 / R3 |
| Agent and date claimed | inverse, 2026-12-21 |
| Starting revision | b7130851b8915aac605d1e33a2231212704728a305af1a0b4d11716ef308c405 |
| Exact question and method | Show any two arrays of bounded scalar values on the integer grids prescribe all real path limits simultaneously using one array of admissible experiments, with the exact finite factor eventually. |
| Dependencies and their verification status | [Realization](../../Statement/Realization.lean) and [RatePaths](../../Statement/RatePaths.lean) passed in the [rates](../logs/rates-c815492.log) and [synthesis](../logs/synthesis-01d1a31.log) checks. The proof adapts the private selector from [R2](R2_boundary_01.md). |

## Claims

**R3-I, sketch.** Let $u_e(n,M)$ be any two tables with entries in $[0,1]$. There is a single family of experiments on the natural numbers, indexed by $n\ge1$ and $M\ge2$. For every fixed $\gamma>0$, take either $m_n=\lceil n\gamma\rceil$ for $e=0$ or $m_n=\lceil\exp(n\gamma)\rceil$ for $e=1$. Eventually along that path,

$$e_n^\star=u_e(n,m_n)(1-1/m_n).$$

For every real $a$, the risk tends to $a$ exactly when $u_e(n,m_n)$ does. The index beyond which the identity holds may vary with the regime and the rate. This quantifies over tables on integer cells. An assignment indexed directly by uncountably many real rates would require a separate compatibility argument.

## Attempt history

2026-12-21. The [reservation](../BOARD.md#work-available) was published at `c01a691`. At each cell select $e$ by the test $n^2<M$ and write $t=u_e(n,M)$. The two prescriptions may differ even at a cell that both regimes visit at some rates. For a fixed linear rate, $n\ge\gamma$ implies $\lceil n\gamma\rceil\le n^2$. For a fixed exponential rate, $n^2/\exp(n\gamma)$ tends to zero. This proves eventual selection on both grids using exact ceiling sizes.

The family is explicit. In label $c$ give the common blank $0$ probability $q=t^{1/n}$, and give $c+1$ probability $1-q$. By [reveal_risk](../../Statement/Realization.lean), the minimax error is exactly $q^n(1-1/M)$ even when $t=0$ or $t=1$. Each fixed path eventually lies in the admissible cells and $m_n$ diverges. The factor $1-1/m_n$ tends to one and is eventually positive. Multiplication transfers the table limit to the risk and division transfers the risk limit back.

## Tightness and cost

R3-I constructs experiments for the frozen risk. The mixture comparisons come separately from [F1](F1_formal_01.md), [X1](X1_coord_01.md), [X2](X2_coord_02.md) and [I3](I3_formal_02.md). R3-I introduces no tensorised bound.

**R3-X, sketch.** Write $u_n=u_e(n,m_n)$ on the chosen path. For a sequence of probabilities $p_n$ take either the lower limit or the upper limit of $-\log(p_n)/n$, allowing $+\infty$ at zero. The following consequences are informal.

| Test | Full mixture compared to risk | R3-I consequences |
| --- | --- | --- |
| Finite accuracy | F1 gives the full guarantee at every admissible cell. | For the selected table, error is exactly $t(1-1/M)$ even before the selector stabilizes on a given path. |
| Error exponent | F1 and X1 give equality of both limits for both grids. | On both grids, the exponent of the risk equals that of $u_n$ for both limits. The multiplier lies in $[1/2,1]$ eventually, preserving zeros. |
| Success exponent | For exponential growth the mixture can lose a factor of two by I3. For linear growth both limits vanish for both probabilities. | For exponential growth take the smaller of $\gamma$ and the corresponding exponent of $1-u_n$. For linear growth both limits are zero. Indeed $1-e_n^\star=1-u_n+u_n/m_n$ lies between $\max(1-u_n,1/m_n)$ and twice that maximum eventually. Taking either limit commutes with clipping at the limit of $\log(m_n)/n$. |
| Reliable and strong converse rates | F1 and X2 preserve both sets, including boundary points, for exponential and linear growth. | Each grid uses its own table for both limits, including every positive boundary point, each interior limit and failure to converge. |

**R3-C, sketch.** Assume an exact lookup of the desired cell value and exact real operations including one $n$th root. For each admissible cell the selector uses one square and one comparison. It needs one table entry, one root and one subtraction for the probabilities. There are no individual observation integrals, free optimisation parameters or optimisation constraints. The implicit sampling formula takes constant storage apart from inputs. Enumerating the laws with two listed atoms per label costs $O(M)$ words and operations, exponential for fixed positive exponential rates and linear for fixed positive linear rates. Streaming the list uses constant auxiliary storage in this model. Arbitrary real tables may be noncomputable. No bit budget or algorithm for evaluating unknown laws follows.

## Independent audit and formal verification

[A25](A25_gridcheck_01.md) is assigned to check the ordering of the quantifiers, disagreements at shared cells, endpoints and the scope of [R4](R4_coord_26.md). There is no computational experiment. R3-X and R3-C have no separate Lean declarations.

R3-I is [Statement.GridInverse](../../Statement/GridInverse.lean#L32-L37), declaration `MinimaxTesting.Realization.grid_inverse`. The exact type in namespace `MinimaxTesting.Realization` is

```lean
theorem grid_inverse (u : Bool → ℕ → ℕ → ℝ)
    (hu : ∀ e n M, u e n M ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Family, ∀ e : Bool, ∀ γ : ℝ, 0 < γ →
      let m := size e γ
      (∀ᶠ n in atTop, risk A n (m n) = u e n (m n) * (1 - (m n : ℝ)⁻¹)) ∧
      ∀ a : ℝ, onPath (risk A) m a ↔ Tendsto (fun n => u e n (m n)) atTop (𝓝 a)
```

The source at `67756b515c67cf8c818fafd4dbc8d9ea27b84a0bfa3ff7034145925086db24e6` has SHA-256 `167e831668beb392324c355edab1ec4c325a19103a9fbc72a3fc0f34c42f8f51`. The first development check `bash .lake/obj GridInverse` ran from 21:54:01 to 21:54:11 JST on 2026-12-21 with [pinned Lean 4.37.0-rc1 and Mathlib 31ce06ea](../ENVIRONMENT.md). The compiler gave no diagnostics and exited 0. All frozen hashes passed before and after. To replicate the theorem check, axiom audit and both replays, run

```bash
bash scripts/verify.sh theorem Statement.GridInverse MinimaxTesting.Realization.grid_inverse
```

## Outcome

R3-I compiled. The independent review, transitive axiom audit, kernel replays and log remain pending. The next step is [R4](R4_coord_26.md), to describe which rate sets arise by countable operations on the prescribed cells and to prove necessity as well as sufficiency. No general impossibility claim is made here.

## Classification replay on 2026-12-21

**Proved within the scope of `Regions` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
