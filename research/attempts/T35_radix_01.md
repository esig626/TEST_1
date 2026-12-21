# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T35_radix_01 / T35 |
| Agent and date claimed | radix, 2026-12-21 |
| Starting revision | 001f03c791a4505521597525f67ce26e4ff984c0bfb632c744d72b04971012e9 |
| Exact question and method | Verify the cost and explicit digit formula of an efficient ordered decoder for each pair and the integer data passed to Work.advance. |
| Dependencies and their verification status | T14 Convolution.order, T33 Work.vector and T34 Register.Count. Local checks only. |

## Claims

All claims remain **sketch** pending independent audit, transitive axiom checks and replay in both kernels. The [joint target](../../Statement/RadixCost.lean#L148-L164) uses the same family for all lengths and all grid parameters.

**T35-D, sketch.** For $M\ge 2$ and $d\ge 0$ let $B=d+2$. The family [codes](../../Statement/Radix.lean#L44-L59) gives one equivalence from $[0,B^M)$ to $M$ digits for every pair $p=(i,j)$. For $i\ne j$ it satisfies [Convolution.Ordered](../../Statement/ConvolutionPair.lean#L47-L50). Write $s_i(k)=k$ if $k<i$ and $s_i(k)=k-1$ otherwise, using truncated subtraction. For $i=j$, use $r=k$. For $i\ne j$, use $r=M-1$ at $k=i$, $r=M-2$ at $k=j$, and $r=s_{s_i(j)}(s_i(k))$ elsewhere. For every pair, index $x<B^M$ and coordinate $k<M$, $r<M$ and the digit is $\lfloor x/B^r\rfloor\bmod B$.

**T35-C, sketch.** On every such input, [readDigit](../../Statement/RadixCost.lean#L17-L50) produces this digit with charge $r+14$. For every $n,J\ge0$, pair and word of $n$ indices, [evaluate](../../Statement/RadixCost.lean#L52-L93) returns exactly [Work.vector](../../Statement/WorkData.lean#L11-L20) at this family, with charge at most $Mn(d+M+20)$. Thus the input to [Work.advance](../../Statement/WorkState.lean#L21-L31) is unchanged. This construction supplies the ordering premise in [Work.deliver](../../Statement/WorkDeliver.lean). Its closeness premise still requires cumulative replies for the supplied ordering. The dummy diagonal uses the ordinary order and has no prepared sampling table.

**T35-S, sketch.** For the same parameters and inputs, [Space](../../Statement/RadixCost.lean#L95-L110) bounds each intermediate power of $B$ by $B^M$ and each quotient by a strict upper bound $B^M$. The two powers forming a component, their partial powers and their product are bounded by $(J+1)^d$. Including the factor $M$ gives a bound $M(J+1)^d$ even before selection at a zero digit. Every partial product in each coordinate is at most $M^n(J+1)^{nd}$, for any subset of the word. This includes empty products, zero coordinates and a late zero factor.

## Attempt history and derivation

2026-12-21. For $M=m+2$, lift $s_i(j)$ back to $j$ by `Fin.succAbove`. This identifies the specification with the earlier [pair order](../../Statement/ConvolutionPair.lean#L54-L62). Inverting the two product equivalences gives the high pair by division by $B^m$, then quotient and remainder by $B$. The low tuple comes from the inverse of `finFunctionFinEquiv` on $x\bmod B^m$. For $r<m$, reducing modulo $B^m$ leaves digit $r$ unchanged since $B^{r+1}$ divides $B^m$. Removing the two pivot indices recovers the original position within the low tuple. The diagonal needs neither pivot. The relevant definitions are at `Mathlib/Logic/Equiv/Fin/Basic.lean` line 330 and `Mathlib/Algebra/BigOperators/Fin.lean` line 577 in the pinned checkout.

Initial elaboration found a missing project import for `Prefix.Pairs` and required explicit simplification of finite index coercions. A rewrite of `pow_succ` attempted to change the dependent input type. Specifying the exponent $m$ resolved it. A reflexivity proof of the operation count failed on the order of additions. Normalizing the counter separately from the value resolved it. The final local runs produced no diagnostics.

## Tightness and cost

| Test | Full mixture versus frozen risk | Effect of T35 |
| --- | --- | --- |
| Finite accuracy | F1 supplies the square-root comparison. | The same integer input enters each advance. No additional loss. The estimator still requires the T33 hypotheses. |
| Error exponent | F1 preserves lower and upper limits, including exact zeros, on both grids. | The decoding substitution changes neither limit on either grid. |
| Success exponent | I3 exhibits a possible exponential-grid gap. Both limits are zero on the linear grid. | The substitution preserves both limits on both grids without changing the benchmark gap. |
| Both rate sets | F1 preserves both sets including boundaries on each grid. | The substitution does not change the estimator on a fixed word, on either grid or at boundaries. Simultaneous confidence is separate. |

The cost model in [Register.Count](../../Statement/RegisterCost.lean) charges unit integer arithmetic and comparisons. The evaluator charges a quotient and a remainder separately. Each conditional charges its comparison, with control flow and routing free. A model charging conditional data moves separately can add seven moves per digit. Powers start at one and use one multiplication per exponent step. Position computation costs three comparisons of labels, two subtractions for the high positions and three deletions at two operations each. Forming the base, dividing and taking the remainder add three operations to the $r$ multiplications. For digit $t$, set $a=t-1$ by truncated subtraction. Computing $a,d-a,J+1$, the powers $J^a,(J+1)^{d-a}$, both multiplications and the zero test costs $d+6$, even when $t=0$. Accumulation adds one multiplication. Since $r\le M-1$, the total per factor is at most $d+M+20$. There is no precomputed array of size $B^M$. The equivalence specifies the target, while the integer evaluator computes the values and the counter describes this schedule. The counter excludes reads, writes, loop control, addresses, counter instrumentation and compiler behavior.

For $n\ge1$, let $P=1+\lceil\log_2(2+n+J+d+M+Mn(d+M+20)+B^M+M^n(J+1)^{nd})\rceil$. This covers the input bases, indices, arithmetic registers and counter, including the case $d=0$. With reusable integer scratch space, schoolbook multiplication and long division, the following bit estimates are sketches outside Lean. Include storage for the supplied word and the output. Put $x=\lceil e^{n\gamma}\rceil$ and $z=\lceil n\gamma\rceil$ with $z\ge2$. Subscripts substitute the indicated label count in all parameters.

| Per completed draw | General | Exponential | Linear |
| --- | --- | --- | --- |
| Added integral calls, free parameters, constraints and optimization dimensions | 0 | 0 | 0 |
| Number of digit accesses | $Mn$ | $xn$ | $zn$ |
| Integer operations | $\le Mn(d+M+20)$ | $\le xn(d_x+x+20)$ | $\le zn(d_z+z+20)$ |
| Bit work | $O(Mn(d+M)P^2)$ | $O(xn(d_x+x)P_x^2)$ | $O(zn(d_z+z)P_z^2)$ |
| Storage in bits | $O((M+n)P)$ | $O((x+n)P_x)$ | $O((z+n)P_z)$ |

For T33 substitute $J=nQ$, $d=nQ(\operatorname{width}(Q)+(n+2)\operatorname{width}(M)+bn)$ and multiply the work by at most $N=M^2Q^3+2KQ^2$ completed draws. Here $b$ is the overlap precision parameter, $K$ controls failure, $Q\ge440M^3$ and [width](../../Statement/SamplingBits.lean) denotes binary length. For polynomial $b,K,Q$ in $n,M$ this is polynomial in $n,M$, hence polynomial on the linear path and exponential in $n$ on the exponential path. The bound depends on $b$ and imposes no uniform upper bound on it. No extra accuracy or oracle access is required at this stage. The work of supplying the word, the cost of the one-observation oracle and the downstream gain computation are separate. This result adds no obstruction or general complexity lower bound.

## Independent audit and formal verification

Use the [pinned setup](../ENVIRONMENT.md), Lean 4.37.0-rc1 and Mathlib `31ce06e`. Source revision `bf2d1d0`. All declarations are in `MinimaxTesting.Work.Radix`. The type links give the exact checked statements.

| Claim | Module | Declaration and exact type | Local check and exit |
| --- | --- | --- | --- |
| T35-D | Statement.Radix | [ordered](../../Statement/Radix.lean#L50-L51) | `bash .lake/obj Radix`, 0 |
| T35-D | Statement.Radix | [position_lt](../../Statement/Radix.lean#L24) | Same run |
| T35-D | Statement.Radix | [digit_formula](../../Statement/Radix.lean#L98-L99) | Same run |
| T35-C | Statement.RadixCost | [readDigit_spec](../../Statement/RadixCost.lean#L44-L45) | `bash .lake/obj RadixCost`, 0 |
| T35-C | Statement.RadixCost | [scale_spec](../../Statement/RadixCost.lean#L60-L61) | Same run |
| T35-C | Statement.RadixCost | [factor_spec](../../Statement/RadixCost.lean#L72-L73) | Same run |
| T35-C | Statement.RadixCost | [evaluate_spec](../../Statement/RadixCost.lean#L82-L84) | Same run |
| T35-S | Statement.RadixCost | [space](../../Statement/RadixCost.lean#L98-L112) | Same run |
| T35-D,C,S | Statement.RadixCost | [guarantees](../../Statement/RadixCost.lean#L150-L161) | Same run |

Joint verification command `bash scripts/verify.sh theorem Statement.RadixCost MinimaxTesting.Work.Radix.guarantees`. Independent derivation, attempted disproof, source review, axiom list, both kernel logs, exit status and clean repeat are pending with the coordinator. Check especially $M=2$, reversed pairs, diagonal pairs, $d=0$, zero digits and all partial powers.

## Outcome

The two modules compile locally. Include `Radix.guarantees` in the joint resource target with [T33](T33_coord_20.md) and [T34](T34_register_01.md). Independent review and full verification remain open. The formal arithmetic counts do not establish a machine-level time bound for the sampler.

## Classification replay on 2026-12-21

**Proved within the scope of `Work.Radix.Guarantees` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
