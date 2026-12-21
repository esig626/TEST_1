# Attempt record

[T17 board entry](../BOARD.md) published at `8f1e488`.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T17_gain_01 / T17 |
| Agent and date claimed | gain, 2026-12-21 |
| Starting revision | 2908eb5353e3589e4f0a3973918c81d9ab02ad14e96d67811a00fb01d52f16d5 |
| Exact question and method | Derive polynomially sized rational gains for the sequential optimizer using powered comparisons to avoid root evaluation. Formalize the comparison and accuracy guarantees. |
| Dependencies and their verification status | T10 T11 supporting coefficients and finite optimizer, T16 uses the gain bounds conditionally. |

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T17-T | For arbitrary weights $w$, nonnegative $z$, $i$ and real $t$, the threshold condition below is equivalent to $t\le \mathrm{gain}(w,z)_i$. At $w=u(v)=(1-\eta)v+\eta/M$, $M>0$, $0<\eta\le1$, every raw gain is in $[0,M/\eta]$. | sketch | [GainTest](../../Statement/GainTest.lean) | T10 |
| T17-R | At $\eta=1/Q$, $Q\ge1$ integral, take the largest tick $k_i\in[0,M Q^2]$ with $k_i/Q\le\mathrm{gain}(u(w),z)_i$. Pull $k/Q$ by T10. The resulting $G$ is nonnegative for all inputs (default tick zero if none pass). For nonnegative $z$ it lies below the true pulled gain with gap at most $1/Q$ and is at most $M Q$. | sketch | [GainRound](../../Statement/GainRound.lean) | T17-T |
| T17-I | Under T17-R let $w_i=a_i/d$, $z_i=b_i/e$ with natural $a_i,b_i$ and positive integers $d,e$. The integer algorithm below returns the exact numerator of $G_i$ on denominator $M Q^2$. | sketch | [GainInteger](../../Statement/GainInteger.lean) | T17-T, T17-R |
| T17-U | With T17-I, the update and score below equal T11's step and cost at $\alpha=1/(M Q^2)$. From integer weights initially one, at step $t$ the sum of integer weights is positive and at most $M(2M^2Q^4)^t$. | sketch | [GainTransition](../../Statement/GainTransition.lean) | T17-I |
| T17-S | If $V\ge\max(2,M,Q,d,\max_i b_i)$ and each $a_i\le d$, the two powered sides for each tested $k$ are bounded by $V^{4p^2}$. The traced search returns the same result, records one test per digit and only tests $k<2^{1+\lfloor\log_2(MQ^2)\rfloor}$. | sketch | [GainSize](../../Statement/GainSize.lean) | Integer definitions from T17-I |

Put $p=M+2$, $x_j=w_j z_j$, $S=\sum_j x_j^p$, $H=\sum_{i\ne j}\min(z_i,z_j)/2$ and $b=z_i-tH$. For $H=0$ accept exactly $t\le0$. For $H>0$ accept exactly
$$0\le b \quad\text{and}\quad z_i^p x_i^{p(p-1)}\le b^p S^{p-1}.$$
Indeed $t\le \mathrm{gain}(w,z)_i$ compares the nonnegative $z_i(x_i/\Vert x\Vert_p)^{p-1}$ with $b$. For nonzero norm, take powers and multiply by $S^{p-1}$. If the norm vanishes then $x_i=0$ and the two powered terms vanish, so the sign check alone suffices. The upper bound uses $u_i\ge\eta/M$ and $u\cdot\mathrm{gain}(u,z)\le1$ with nonnegative summands.

The raw gain times $Q$ never exceeds the cap $M Q^2$. Thus either the cap itself passes or the tick following the maximum fails. This bounds each rounding error by $1/Q$. The pull is order-preserving and commutes with constant shifts, so both one-sided estimates persist. For negative input coordinates only the output sign is claimed.

For rational inputs define integers
$$X_i=(M(Q-1)a_i+d)b_i,\qquad Y=\sum_{i\ne j}\min(b_i,b_j),\qquad S_X=\sum_j X_j^p.$$
Thus $X=M Q d e\,x$ with $x_j=u_j(w)z_j$ and $Y=2eH$. If $Y=0$ accept just the zero tick. Otherwise use $A_i=2Q b_i$, $B=kY$ and accept exactly
$$B\le A_i\quad\text{and}\quad A_i^p X_i^{p(p-1)}\le (A_i-B)^p S_X^{p-1}.$$
This multiplies the comparison before powering by $2Q e$ and uses homogeneity of the normal vector. The test therefore accepts precisely $k\le k_i$. Starting with 0, process the $1+\lfloor\log_2(MQ^2)\rfloor$ binary digits in decreasing order, setting each digit if the test passes. The output numerator is $C_i=M(Q-1)k_i+\sum_j k_j$. All integer definitions through `numerator` are executable. The real extension `MW.roundGain` permits the universal quantifier over simplex points in the regret proof.

Given $d=\sum_i a_i$, set $a_i'=a_i(M^2Q^4+C_i)$ and $d'=\sum_i a_i'$. This multiplies $w_i(1+\alpha G_i)$ by $d M^2Q^4$ before renormalization. The stage cost is $\sum_i a_i C_i/(d M Q^2)$. T17-R gives $0\le C_i\le M^2Q^3$, so $0<d'\le 2 d M^2Q^4$. Iterate along any sequence of represented samples, without a distributional hypothesis.

For T17-S, $M(Q-1)+1\le M Q$ implies $X_i\le V^4$. Also $Y\le V^3$, $A_i\le V^3$, $S_X\le V^{4p+1}$ and $kY\le V^7$ because every trial has $k<2 M Q^2$. The larger exponent bound after multiplication is $3p+(4p+1)(p-1)=4p^2-1$. Natural subtraction truncates when the sign check fails, which keeps the upper bound valid on those trials too.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21 from `8f1e488` | Derived a powered test before the pull in [T10](T10_coord_06.md). | `bash .lake/obj GainTest` exited 0 after removing an unnecessary final `rfl`. | Rounding and integer evaluation pending | Includes zero weighted norm and zero pair mass. |
| 2026-12-21 from `9eb03e5` | Rounded each raw gain down at spacing $1/Q$ and applied the pull. | `bash .lake/obj GainRound` exited 0 after specifying the predicate in `Nat.findGreatest` lemmas and replacing a missing division lemma. | An executable integer formula remains. | All three hypotheses of [online_risk](../../Statement/SamplingRisk.lean) on $G$ obtained. |
| 2026-12-21 from `4c73fef` | Cleared denominators, then replaced the maximum over real comparisons by a binary search using only natural arithmetic. | `bash .lake/obj GainInteger` exited 0 after specifying the rewrites on the right of the threshold equivalence. | Need bounds on integer sizes, including changing weights. | Exact rational evaluation and finite search hold even for one label. |
| 2026-12-21 from `284a23f` | Connected integer update and stage cost to the real recurrence on arbitrary sample paths. | `bash .lake/obj GainTransition` exited 0 after directing the power recurrence rewrite to the step count. | Test operand sizes and joint replay target pending. | Explicit denominator bound. |
| 2026-12-21 from `dfcd81b` | Bounded the test operands and instrumented the number and range of threshold trials. | `bash .lake/obj GainSize` exited 0 after resolving natural-power rewrites and lower-bound arithmetic. | Prepare joint replay. | Explicit search length and product bounds. |

## Tightness and cost

For a construction or an impossibility claim, use the [four tests](../BRIEF.md#four-tests-of-tightness). Cite claim IDs and distinguish an open question from a proved failure. For the last three rows record both growth laws separately. Include lower and upper limits for the exponents and boundary membership for both sets of rates.

| Test | Full mixture compared with $e_n^\star$ | Proposed bound compared with the mixture and $e_n^\star$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample guarantee for all $n,M$ | | | |
| Decay rate of $e_n^\star$ | | | |
| Decay rate of $1-e_n^\star$ | | | |
| Rates giving $e_n^\star\to0$ and rates giving $e_n^\star\to1$ | | | |

Record the [cost model](../BRIEF.md#computational-usefulness) and the accuracy required of the inputs. Include the costs hidden in auxiliary quantities.

| Quantity | General $n,M$ | $M_n=\lceil\exp(n\gamma)\rceil$ | $M_n=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| Formula size and number of individual observation integrals | | | |
| Free parameters, constraints and optimisation dimensions | | | |
| Total work, precision and memory | | | |

## Impossibility and recovery

For a negative claim, record the class of methods excluded, the retained inputs and permitted operations, the test that fails and the precise incompatibility. Identify what information is lost, what is necessary to recover it and what is known to suffice. For a computational obstruction, give the cost assumption and the lower bound. State exactly which alternatives remain open.

## Independent audit

Record the auditor, independent derivation, attempted disproof, primary references with exact locations, independent code and outputs where relevant, unresolved objections and affected claims.

## Formal verification

Use the [verification commands](../../README.md#verification). Record the exact assertion refuted for a disproof. Add one row per declaration. Include the axiom list, both kernel results and the exit status in the linked log.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |

## Outcome

Give the final disposition, any unresolved steps and links to subsequent attempts. If abandoned, explain precisely why. Preserve the record.

Identify which requirements remain open, what the evidence actually rules out and which approaches survive. Link the next distinct attempt or the verified result that settles this question in the [research avenues table](../BOARD.md#research-avenues). For an interrupted attempt, record the next concrete step and the revision from which to resume.
