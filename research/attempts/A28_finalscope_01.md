# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A28_finalscope_01 / A28 |
| Agent and date claimed | finalscope, 2026-12-21 |
| Starting revision | fc96154752e50072cbf8f3753e868561ff5a96d9540d8d521a2a8aa62edf2e68 |
| Exact question and method | Review every condition in the original brief against the complete claimed constructive resolution, its evidence and all route decisions. Identify overlooked requirements, unresolved objections and any remaining viable route needed for closure. |
| Dependencies and their verification status | W1–16 in research/BOARD.md. Check the archive and the completed review register before final verdict. |

## Provisional review on 2026-12-21

The coordinator published this assignment in `b21e5b5`. I used that revision for the archive inspection and followed the review register through `b7dadc6`. I read the original prompt, frozen definition, [brief](../BRIEF.md), [route decisions](../BOARD.md#decisions-on-partial-and-superseded-routes), [overview](../RESULTS.md), proofs, papers and reviews. I found no unresolved mathematical requirement in the claimed scope. Validation still needs the independent Classification repeat and V15. The final scope verdict is pending.

### Claims and history

| ID | Label | Scope and evidence |
| --- | --- | --- |
| A28-F | proved | Frozen target, success loss, finite comparison and all four tests from [W1](../manuscripts/mixture.md), [W3](../manuscripts/mixture-gap.md) and [W4](../manuscripts/fourier.md) in their replayed types. |
| A28-R | proved | Attainable cells, cuts, [all real limit sets and both exact thresholds](../manuscripts/rate-sets.md). The joint Classification export has its first replay. |
| A28-C | proved | Numerical accuracy, rejection, scheduled counters and [joint confidence](../manuscripts/screening.md) in the exported models only. The joint repeat remains pending. |
| A28-I | proved | The [oracle](../manuscripts/precision.md), [scalar](../manuscripts/exact-queries.md) and [query budget](../manuscripts/query-cost.md) obstructions with their respective access restrictions. |
| A28-D | sketch | Independent interpretation of the implementation, audit findings and diagnostics below. This review introduces no new theorem. |

I checked the premise that each path consults the same array, singular and coincident laws, zero weights, zero errors, a quiet positive cell, nonmonotone replies, bisection plateaus, the unit-width block when $M=2$, accumulated precision losses, comparisons at equality, and possible misuse of aggregate verification. V14 accepted the updated execution paper at `607bd36`. The later README edit adds an orientation section above the original prompt.

### Tightness

Take one arbitrary experiment at each valid $(n,M)$ before choosing a grid and rate. Put $r=e_n^\star$, $S=1-r$, $B$ the full mixture and $T$ the order $p=M+2$ Fourier score with $a=1-1/p$. The original common mixture is optimized over the closed simplex. Each summand optimizes the order and direction with the stipulated extended-real conventions. The comparison uses the optimized scalar as a whole.

| Test | Original $B$ | Bound $T$ |
| --- | --- | --- |
| All finite cells | $1-\sqrt S\le B\le r$ | $ar\le T\le r$ and $T\ge1-\sqrt S+r\sqrt S/4$. Directly $1-\sqrt{1-B}\le T\le1-(1-B)^2$. |
| Error exponents | On exponential and linear grids both extended lower and upper limits agree with those of $r$ | Same for both grids, including exact zeros |
| Success exponents | Exponential lower and upper limits may both lose half. Both linear limits are zero. | $S\le1-T\le2S$ gives equality of both limits on each grid |
| Reliable and strong-converse sets | Both agree with the corresponding sets for $r$ on both grids, including every boundary | Both agree on both grids, with every intermediate limit and nonconvergence also preserved |

For F1 the dual minimizes over weights, keeping the infimum over all randomized rules in the risk. At a minimizing weight let $z_i=w_i f_i^{(n)}$, $q=\sum_i z_i$ and $m=\max_i z_i$. For positive weights the order-two forward test uses $\int (f_i^{(n)})^2/q$. Weighting those integrals by $w_i^2$ and summing gives at most $\int m=S$, since $\sum_i z_i^2\le mq$. Cauchy–Schwarz then forces $(1-\varepsilon)^2\le S$ for every admissible candidate. This use of a single order proves an implication for the full benchmark. The other inequality follows by summing the two directional Hölder bounds for the actual common rule. If the risk vanishes, arbitrarily small positive candidate errors suffice.

Independently, the Fourier kernel is smooth even on a face of the simplex since the quantity under the root is positive. Its transform is absolutely integrable at every fixed cutoff. Inversion gives the expectation at a sum of regularized log vectors. Taking the cutoff supremum and then the perturbation infimum works at each weight separately by domination by the perturbation-one weighted sum, whose integral is $2^n$. Thus the proof may use the integrated norm. Evaluate the upper estimates $\|z\|_p\le m^a q^{1/p}$ and $\|z\|_p\le M^{1/p}m$ at the minimizing dual weight. Integrate the lower estimate $m\le\|z\|_p$ at every weight. This yields $S\le1-T\le\min(S^a,2S)$. The tangent estimates at one for powers $a$ and $1/4$ give the linear bound and margin. The mixture comparison follows by monotonicity and $(1-B)^2\le S$. The defining transform uses only $\Phi_d(t)^n$ from the observation laws. It requests no product integral, minimax optimizer or evaluation of the benchmark. The brief explicitly allows a tight comparison. No change to a single mixture term or intermediate restriction is assumed.

The estimates $r/2\le B,T\le r$ keep zero locations and change finite scaled logarithms by at most $\log(2)/n$. The same calculation applies to $S,1-T$. Blind guessing gives $S\ge1/M$, forcing linear success exponent zero. To test the exponential claim, W3 groups labels into blocks of size at most $k=\lceil\sqrt M\rceil$ with a full block. Concentrating the mixture on that block forces $1-B\le1/k$. A group reveal with sample probability $1/k$ provides separate tests whose total mixture mass is at most one, attaining the other inequality. Those tests can accept simultaneously. For a common rule the sum of diagonal successes is at most one on blank samples plus at most one from all reveals. Always revealing the group gives a second array with $S=1/k$ and the same table of $B$. Thus the two true exponential success exponents are $\gamma$ and $\gamma/2$. No function of the table can distinguish them. Joint one-observation information suffices. No minimal statistic is claimed.

### Limits and finite samples

For both grids, use the half-open ceiling intervals in [W13, Theorem 2](../manuscripts/rate-sets.md#theorem-2-every-limit-set-for-a-given-array). The linear path is valid exactly for $n>1/\gamma$. Membership at every reciprocal tolerance for all sufficiently late rows is necessary and sufficient by $0\le r-T\le1/(M+2)$. Once a fixed rate has been chosen, both label counts diverge. Joint realization of arbitrary **tables** uses a split at $n^2$ and the private-symbol construction with common letter probability $v^{1/n}$. Its risk is $v(1-1/M)$. The split is eventually correct for each fixed rate and can depend on that rate in its onset. The interval constraints still couple distinct rates within a row. Empty, full, disconnected and oscillating cases are allowed. For initial reliable and final strong regions take the respective supremum and infimum whenever there is a positive finite transition. They need not coincide. W7 permits arbitrary paths at the cuts subject to agreement when the cuts coincide.

For every $0<\varepsilon<1$, the sufficient and necessary reliability thresholds on $T$ are $a\varepsilon,\varepsilon$. The near-certain error thresholds are $1-\varepsilon,\max(a(1-\varepsilon),1-2\varepsilon)$. Subtraction gives gaps $\varepsilon/(M+2)$ and $\min(\varepsilon,(1-\varepsilon)/(M+2))$. At fixed $n,M$, the order $k+2$ obeys $a_k r\le T_k\le r$ with $a_k=1-1/(k+2)$. Taking the limit checks the two closed tests in OrderClaims, including equality. These are countable analytical conditions. Use them cellwise for fixed $M$ or either growth law. First attainment takes the least qualifying valid index. Permanent attainment takes the least valid index with every later valid index qualifying. Either predicate may have empty extension. The finite gap concerns the score only. There is no numerical termination claim at equality or finite algorithm for an arbitrary infinite table.

### Computation and precision

I checked [W14](../manuscripts/execution.md) against [ResourceSchedule](../../Statement/ResourceSchedule.lean), [Billed](../../Statement/PathCharge.lean), [Delivered](../../Statement/PathDelivery.lean), [DecisionClaims](../../Statement/Resolution.lean) and [JointGrid](../../Statement/JointGrid.lean). The oracle works with $\mu=M^{-1}\sum_iR_i$ and the vector of all its likelihoods at one observation. It supplies fixed dyadic replies, including exact prefix endpoints. It may need to decide density ties on atoms. Every experiment has reply witnesses. Costing one such query leaves the cost of constructing the densities and evaluating the requested integral external. The access assumptions do not follow from sample access alone.

| Quantity | General $n,M$ | Exponential | Linear |
| --- | --- | --- | --- |
| Analytical formula per order | $O(M)$ terms, one parameterized joint law integral and two Euclidean integrations of dimension $M$ | $O(e^{n\gamma})$ terms | $O_\gamma(n)$ terms |
| Optimization | $M$ weight coordinates with $M$ inequalities and one equality, two scalar optimizations | Replace $M$ by $\lceil e^{n\gamma}\rceil$ | Replace $M$ by $\lceil n\gamma\rceil$ |
| Single-observation queries | Up to $M(M-1)$ pilot calls, then $2M(M-1)(d+1)^2+Nn(M-2)\ell(d+2)$ cumulative calls | At most exponential for fixed auxiliaries | Polynomial for fixed auxiliaries |
| Active work, bits and storage | At most $2\,\mathrm{units}\,P^2$ weighted charges, $HBR$ fair bits, polynomial storage schedule. Pilot comparison reserve separate | Polynomial in $n,\lceil e^{n\gamma}\rceil$ and stated parameters | Polynomial in $n,\lceil n\gamma\rceil$ and stated parameters |

Here $\ell$ is positive bit length, $J=nQ$, $u=\ell(Q)+(n+2)\ell(M)+bn$, $d=Ju$ and $s=\ell(6n)+M\ell(d+2)+u$. The code count $C=(d+2)^M$ enters the prefix tolerance $2^{-s}$ through its bit length. Adding $2j$ to the $j$th numerator prevents a decrease even at opposite endpoint errors. For a pair, $U=(d+1)^2$ blocks require two endpoints each. The convolution on $V=(nd+1)^2$ states needs $nVU$ forward terms per pair. Two retained exponents determine the tilt, while the conditional code recovers all coordinates. The width of each block is $(d+2)^{M-2}$, giving the stated search count. The correction and sampling scheme avoid a dense table of code probabilities or a sum over simulated words. The $n$ simulated letters in one word are charged explicitly.

The schedule uses $N=M^2Q^3+2KQ^2$ stages, $H=(2n+2)N$, $R=\ell(KH)$, tape block width $B$ and operand reserve $P$ in W14 §§2 and 6. The latter includes the accumulator growing quadratically with $N$. The units include $P$ before the $P^2$ multiplication. Memory assumes shared indexed tables and reusable registers. The checked arithmetic schedule and its polynomial bound do not certify peak allocation or a particular compiled runtime. Polynomial dependence uses numerical $Q,K$ and the scale exponent $b$. The analytical count treats the power as an expression and the transform as a family. It is separate from any finite query count.

The one-letter overlap floor gives $2^{-bn}\le A\le M^2r$ for the sum of sample pair minima. On the good event $A/2\le A'\le2A$ and the scaled optimization error is at most $22A/Q$. Subtracting $44A'/Q$ covers the overshoot and leaves deficit at most $110A/Q$. Hence $Q\ge440M^3$ fits the $r/(4M)$ allowance. The [actual output comparison](../../Statement/JointLaw.lean) also targets the supplied experiment's score, avoiding reliance on an existential approval witness. Completion, a positive denominator and accuracy hold together with failure at most $2/K$, including rejection.

* With $b=b_0+2$ and the stated zero-or-positive floor at $2^{-b_0}$, a witness gives at least three units in the pilot reading. A zero pair gives at most one. The finite guarantee is available on the good event for both branches. Charge $b_0$, which can be arbitrarily large.
* Without a floor use $b=\ell(4M)+n^2+s_0$. Quiet readings permit positive risk, for example common mass $3\cdot2^{-b}$ and otherwise private symbols with the lower admissible reply. The quiet output zero can fail test 1. The proved $r<2^{-n^2-s_0}$ settles both finite targets there if $2^{-s_0}\le\min(\varepsilon,1-\varepsilon)$. Its scaled negative logarithm at positive risk is at least $n\log2$, so replacing it by infinity changes no sufficiently late exponent after any fixed finite truncation. The other cells use the active comparison. The analytical $T$ remains unconditional.
* Take $K=2Ln(n+1)M(M+1)$ with $L\ge1$. Summing $2/K$ first over label counts $M\ge2$ and then over $n\ge d_0$ gives $1/(2Ld_0)$. This controls all valid cells at $d_0=1$ and almost surely all sufficiently late rows. The experiment array and admissible answers are fixed before the random tapes. JointGrid supplies the common realization. The quantifier over real rates follows the countable event. A particular ratio alone does not certify that the event occurred.

### Challenges to the route decisions

I reviewed each group in the [decision register](../BOARD.md#decisions-on-partial-and-superseded-routes) against the original scope.

* T1-A through C2, I1.1 and A22-B need no further auxiliary-law identity or stronger binary lemma. W1, W3 and W4 already use the full benchmark and quantify the gap.
* T1-D through F, T2–8, P1 and C1 give alternative transforms, precision control and grid certificates. W4 regularizes zero densities. W6 counts $\sum_{j=0}^D M^j$ raw moment slots and at most $(N+1)^M$ grid points. [T6](T6_coord_03.md#precision-work-and-memory) records the large precision and implementation estimates for both grids as sketches. No polynomial claim relies on that route.
* E1, L1, N1, X1–2, R1–4, T30 and the A25 topological suggestion are covered by the cell classification, finite cuts, direct limit sets and order tests. The optional topological reformulation would add a description of those sets.
* I1.2, I2 and A22-I concern information discarded by smaller subexperiments or tilts. W4 and W11 retain the joint vector. The unrestricted transform is sufficient without a claim that each of its inputs is necessary.
* I1.3–4, I4–7, L2, I8–11 and I13–17 distinguish three access restrictions. W5 requires robustness over admissible positive-tolerance replies and almost sure finite dependence for the randomized positivity obstruction. W8 hides atom masses under exact finite-budget deterministic scalar access. W10 uses a different exact scalar model to exclude specified fine deterministic budgets, including absolute accuracy $1/(4M)$ on either grid. These do not preclude W14. I12, I18, A14 and A22-G leave the coarse deterministic question with a shared floor open. Determinism was never required by the brief.
* T9–29 and T31–40 cover the randomized computation through a charged execution. The earlier existence of an abstract tape tree alone would be insufficient. A27's operand reserve, external-cost distinction and shared-array assumptions apply. Continuous-only access in A22-C, exact-maximum valuation and sharper scalar envelopes in L3 and A26 are optional extensions. None supplies a missing premise.

### Primary comparisons

I checked [Polyanskiy and Verdú (34)–(35)](https://arxiv.org/pdf/1309.0141v1#page=5) on a common auxiliary test and [Bruno, Vandenbroucque and Esposito, Theorem 1 (5)](https://arxiv.org/pdf/2601.09550v2#page=3) on the two directions under mutual absolute continuity. W1 accommodates singular laws. [Routtenberg and Tabrikian (21), (27)–(28)](https://arxiv.org/pdf/1005.2880v1#page=7) give the fixed-prior norm bound and its limit. [Mazuelas, Shen and Pérez, Theorem 1 (6)](https://arxiv.org/pdf/2007.05447v3#page=5) give a finite classification minimax identity. [Eberlein, Glau and Papapantoleon, Theorem 3.2 (3.3)](https://arxiv.org/pdf/0809.3405v4#page=11) use multivariate transform valuation. The cutoff, minimax comparison and inverse grid construction require further arguments here.

[Owen, Maximov and Chertkov, Theorem 1](https://arxiv.org/pdf/1710.06965v4#page=8), [Cesa-Bianchi, Mansour and Stoltz, Lemma 2](https://arxiv.org/pdf/math/0602629v1#page=8), and [Heng, Jacob and Ju, Appendix A (11)](https://arxiv.org/pdf/2012.03103v1#page=10) treat event proposals, multiplicative updates and sampling conditioned on a scalar sum. [Bhattacharyya et al., Theorem 5](https://arxiv.org/pdf/2502.10527v3#page=4) assume access to component distributions for two product laws. I found no direct result there for the joint approximation and its access model. I make no priority claim.

### Independent diagnostic

For a deliberately nonmonotone prefix reply on an interior plateau of probability one half, I compared each strict inversion with its endpoint inequalities and the two-sum recurrence with direct enumeration in small integer alphabets. This is a diagnostic of the counting identities. It does not estimate an experiment or supply a premise. Python 3.14.10, exact arithmetic, exit 0, printed `6 22772 612 279/4160` for the count of schedules, words, tested thresholds and partial failure sum.

<details><summary>Independent reproduction code</summary>

```python
from fractions import Fraction as F
from itertools import product
from math import prod
rows = words = tests = 0
for M,d,n in [(2,2,3),(3,1,2),(4,1,2)]:
    R = d+2
    C = R**M
    for offset in (1,-1):
        A = [0]+[64 + offset*(-1)**j for j in range(1,C)]+[128]
        P = [a+2*j for j,a in enumerate(A)]
        c = [b-a for a,b in zip(P,P[1:])]
        assert min(c)==0 and sum(c)==128+2*C
        B = R**(M-2)
        m = {}
        for k in product(range(d+1),repeat=2):
            start = B*((k[0]+1)*R+k[1]+1)
            m[k] = P[start+B]-P[start]
            for x in range(m[k]):
                l,r = start,start+B
                calls = 0
                while r-l > 1:
                    mid = (l+r)//2
                    if P[mid] <= P[start]+x: l = mid
                    else: r = mid
                    calls += 1
                assert calls <= (M-2)*R.bit_length()
                assert P[l] <= P[start]+x < P[r]
                tests += 1
        f = {(0,0):1}
        for t in range(n):
            nxt = {}
            for (i,j),mass in f.items():
                for (a,b),v in m.items():
                    s = (i+a,j+b)
                    nxt[s] = nxt.get(s,0)+v*mass
            f = nxt
        J = 11
        value = lambda h: J**h*(J+1)**(n*d-h)
        total = sum(v*value(max(s)) for s,v in f.items())
        brute = 0
        for w in product(range(C), repeat=n):
            t = [(a//B//R-1,a//B%R-1) for a in w]
            if min(map(min,t))>=0:
                brute += prod(c[j] for j in w)*min(value(sum(x)) for x in zip(*t))
            words += 1
        assert brute==total
        rows += 1
L=7
loss = sum(F(2,2*L*n*(n+1)*M*(M+1)) for n in range(1,32) for M in range(2,65))
assert loss==F(31,32)*(F(1,2)-F(1,65))/L<F(1,2*L)
print(rows,words,tests,loss)
```

</details>

### Formal evidence and procedure

I independently parsed the [verification index](../VERIFICATION.md) at `b21e5b5` and the corresponding archived outputs. I obtained 24 successful runs comprising the definition, 12 first theorem runs and 11 clean theorem repeats. I checked full compressed logs against their digests, commands, commit identifiers, both frozen checks, Lean 4.37.0-rc1, the exact axiom list `propext`, `Classical.choice`, `Quot.sound`, Lean acceptance, Lean4Lean counts and exit codes. One informational Lean4Lean timing line between acceptance and the count in the F1 repeat required allowing such lines in my parser. No proof failure was involved. For distinct source and repeat commits the matching import closures contained 9, 3, 34 and 13 local modules respectively for Formal, Realization, Certified and RateAndOracle. I verified frozen inputs against `fa01819` and the integrity scripts and brief against `0110369`. All local file links in the 16 papers resolved. I launched no Lean jobs.

The linked sources give the exact statements under `MinimaxTesting`. Each command uses `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.<declaration>`, except Formal uses `f1`. The [index](../VERIFICATION.md) and [environment](../ENVIRONMENT.md) specify command arguments and tool versions.

| Claims and module | Declaration | First exit 0 | Clean exit 0 |
| --- | --- | --- | --- |
| A28-F Formal | [mixtureProof](../../Statement/Formal.lean) | [a0bfb55](../logs/f1-a0bfb55.log) | [9b2858b](../logs/clean-f1-9b2858b.log) |
| A28-R Realization | [Realization.realize_rates](../../Statement/Realization.lean) | [c815492](../logs/rates-c815492.log) | [9b2858b](../logs/clean-rates-9b2858b.log) |
| A28-F Exponents | [Transfer.comparison](../../Statement/Exponents.lean) | [9b2858b](../logs/comparison-9b2858b.log) | [9b2858b](../logs/clean-comparison-9b2858b.log) |
| A28-F GapRecovery | [Gap.recovery](../../Statement/GapRecovery.lean) | [722fa9d](../logs/gap-722fa9d.log) | [722fa9d](../logs/clean-gap-722fa9d.log) |
| A28-F,R Synthesis | [FourierTests.synthesis](../../Statement/Synthesis.lean) | [01d1a31](../logs/synthesis-01d1a31.log) | [01d1a31](../logs/clean-synthesis-01d1a31.log) |
| A28-I Precision | [Precision.results](../../Statement/Precision.lean) | [2c59026](../logs/precision-2c59026.log) | [2c59026](../logs/clean-precision-2c59026.log) |
| A28-C Certified | [Experiment.certified](../../Statement/Certified.lean) | [18ee791](../logs/certified-18ee791.log) | [119f6cb](../logs/clean-certified-119f6cb.log) |
| A28-R,I RateAndOracle | [rateAndOracle](../../Statement/RateAndOracle.lean) | [f2b5fa1](../logs/rate-oracle-f2b5fa1.log) | [4a2bb88](../logs/clean-rate-oracle-4a2bb88.log) |
| A28-C Streaming | [streaming](../../Statement/Streaming.lean) | [e6d5475](../logs/streaming-e6d5475.log) | [e6d5475](../logs/clean-streaming-e6d5475.log) |
| A28-I CostObstruction | [costObstruction](../../Statement/CostObstruction.lean) | [e6d5475](../logs/cost-obstruction-e6d5475.log) | [e6d5475](../logs/clean-cost-obstruction-e6d5475.log) |
| A28-C Computation | [computation](../../Statement/Computation.lean) | [4639118](../logs/computation-4639118.log) | [4639118](../logs/clean-computation-4639118.log) |
| A28-R,C Classification | [classification](../../Statement/Classification.lean) | [c81c698](../logs/classification-c81c698.log) | Pending |

I traced the initial F1, T1 and I1 claims to `30dd52e`, `8d8d851` and `ede2b48`, before the combined early sketches. All current records were indexed. The historical W6 validation note briefly had the wrong filename in `533f12e` and was attached to the original claim in `f4c85b9`. The [review register](../BOARD.md#manuscripts-and-final-review) separates fresh referee reports and coordinator repeats. I found no further required avenue. Before my final verdict I will check the dated Classification repeat, V15 and any resulting corrections against the final register.

**Review update at `3c674e7`.** [V15](V15_screenverify_01.md#outcome) accepted the unchanged screening paper at `3080879`. Its quiet-cell limitation agrees with the analysis above. All 16 referee reports are now accepted. The independent Classification repeat and my recheck of the completed register and archive remain outstanding.

## Final scope verdict

**I accept the constructive resolution under the original [brief](../BRIEF.md) at `01e7a786e43650ef99d50f8c2eb796f40736964d5bb820ca7405bb1c96bdc50a` on 2026-12-21.** All nine requirements in the [scope table](../BOARD.md#decisions-on-partial-and-superseded-routes) are covered. I find no remaining objection or overlooked route required for this outcome. This verdict supersedes the pending items in the provisional review. The coordinator retains the closure decision.

I independently reread the completed [verification archive](../VERIFICATION.md) using the checks above. The 25 successful outputs comprise the frozen definition and 12 theorem targets each checked twice. Every independent repeat has a clean checkout header, both kernel acceptance records, the permitted axiom list and exit 0. The only excluded output is the documented interrupted Streaming build. The [first](../logs/classification-c81c698.log) and [clean](../logs/clean-classification-c81c698.log) logs both record 55,477 declarations for `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` at `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127`. This completes the A28-R,C row above. The Lean sources are unchanged from that revision. I compared the original prompt under its new heading, frozen inputs, integrity scripts and brief with the original sources. I reviewed the archived evidence without launching further Lean jobs.

I checked all 16 entries against their [referee reports and validation records](../BOARD.md#manuscripts-and-final-review). Each current manuscript matches the accepted revision byte for byte. The W1 check used the corrected `1ea29c1`. W13–16 match `aa54b3d`, `607bd36`, `3080879` and `492c167`, respectively. Neither the papers nor the mathematical claims changed after the provisional review. The final Classification evidence supplies the remaining validation for these papers.

The unconditional result is a tight comparison with the entire optimized mixture. The one-observation transform meets all four tests for every positive rate on both grids, including extended lower and upper exponents. The rate sets, possible boundaries, arbitrary intermediate behavior and finite sample conditions use the same frozen risk. Exact closed thresholds may require all orders. The separate polynomial evaluation result uses fixed single-observation integral replies and an explicit probability of failure. Its weighted arithmetic and storage budgets charge the precision parameters and separate external integration costs. On the good event the finite comparison holds with a promised scale or on an active cell. Without a promise a quiet cell retains the stated tolerance certificate and asymptotic conclusions. These limitations are explicit in the papers and do not weaken the analytical criterion. The narrower obstructions and supplementary sketches are correctly confined to their stated scopes.
