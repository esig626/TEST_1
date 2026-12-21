# N1 coordinator record

[Board](../BOARD.md) · [Verification environment](../ENVIRONMENT.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | N1_coord_01 / N1 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | ede2b484960e8e88afe8f167811b78f9b1c2fca05b54d1548e68afe05098bc93 |
| Exact question and method | Formalise sharp finite implications of the two-sided guarantee and limit equivalences for arbitrary arrays. Investigate sample sets. |
| Dependencies and their verification status | Abstract comparisons. Application to mixture conditional on F1. |

## Claims

**N1-F, sketch.** For all real risks r and bounds b meeting the test 1 comparison, the feasible interval is exactly b≤r≤1−(1−b)² with b≥0. For any ε∈[0,1] the implications below follow. **N1-L, sketch.** Eventual comparison preserves convergence to each endpoint in both directions.

## Attempt history

2026-12-21, `c815492`. Inverted both sides and retained weak inequalities at the endpoints. Removed a redundant simplification rejected by the compiler. The algebra alone cannot decide the interior of the uncertainty interval.

## Argument, tightness and cost

Let r be the frozen risk, b a lower bound with 1−√(1−r)≤b≤r. Squaring 1−b≤√(1−r) gives the upper endpoint, and conversely. Given only those inequalities both endpoints are allowed. For any permitted n,M the tests are

| Target | Sufficient | Necessary | Width in b |
| --- | --- | --- | --- |
| r≤ε | b≤1−√(1−ε) | b≤ε | √(1−ε)−(1−ε) |
| r≥1−ε | b≥1−ε | b≥1−√ε | √ε−ε |

Evaluate each column at fixed M, M=⌈exp(nγ)⌉ or M=⌈nγ⌉, restricting to n≥1 and M≥2. Each sufficient set is contained in the qualifying set, which is contained in the corresponding necessary set. For any such set A the first qualifying size is min A if nonempty, infinity otherwise. The first permanent guarantee is the first admissible index strictly above all failing admissible indices, with infinity for unbounded failures and the first admissible index if none fail. Thus the first and permanent sizes are bounded below by those from the necessary sets and above by those from the sufficient sets. No finite bound on separation in n follows from an interval in b for arbitrary arrays. Exact tests from a verified converging approximation scheme remain open.

The scalar operations are constant in n,M, assuming the bound and exact comparisons at the threshold. Arbitrarily close threshold decisions can require unbounded precision. The work of producing the input is tracked under T1–T3. For limits squeeze r between b and 2b at zero and use the square-root comparison at one. Exponents and the full mixture comparison are tracked under X1.

## Independent audit and formal verification

[A1](A1_audit_01.md) checked the scalar scope. [Statement.Transfer](../../Statement/Transfer.lean) at `c815492` contains the exact types `MinimaxTesting.Transfer.interval_iff`, `finite` and `limits`. Direct compilation succeeded. The last two feed X1. For each name use `bash scripts/verify.sh theorem Statement.Transfer MinimaxTesting.Transfer.NAME`. Standalone checks pending.

## Remaining work

Formalize the sample-set operations and quantify sharper power comparisons. Recheck the scalar declarations and each downstream application.
