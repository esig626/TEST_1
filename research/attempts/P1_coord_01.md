# P1_coord_01

[Board](../BOARD.md) · [Environment](../ENVIRONMENT.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | P1_coord_01 / P1 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | aa9fff0f78f09b5fcf66802e27473ae97249974605521bb89067d4cfee95dedd |
| Exact question and method | Quantify certified numerical error sufficient for all four tests at finite n,M, with a scale-free stopping rule in terms of a lower endpoint. |
| Dependencies and their verification status | T4 Fourier margin, X1 and X2. This transfer does not certify the evaluation algorithm. |

## Claims and comparisons

**P1-M, proved.** At a lawful X2 cell, if y≤t and t−y≤r/(4M), then 1−√(1−r)≤y≤r and 1−y≤3(1−r). The score margin absorbs this loss because 1/M≤1−r≤√(1−r). Thus both extended exponent pairs and the two endpoint tests are preserved under both laws from any eventually valid such sequence.

**P1-S, proved.** If |z−t|≤δ and 8Mδ≤max(0,z−δ), the lower endpoint y=max(0,z−δ) meets the hypotheses above. It also works at exactly zero if the enclosure is exact. This sufficient rule does not give the X2 sharpened thresholds for y. It gives the N1 tests by direct comparison.

## History and cost

2026-12-21, [ScorePrecision](../../Statement/ScorePrecision.lean) at `f16f146`. A fixed tolerance can mask a small risk, so use a lower endpoint and a relative stopping condition. For success, split the factor of three into two comparisons with an intermediate min(2(1−r),1−y). This reuses the extended-log theorem without excluding zero. The extra work is a constant number of scalar operations once a validated enclosure is available. T2, T4-C and I4 address different aspects of computing one. No universal termination claim at δ>0 and r=0.

## Audit and verification

[A4](A4_fourier_01.md) reviewed the exact condition, its scope and limitations. The combined target is [Statement.Synthesis](../../Statement/Synthesis.lean) at `a9c60fd`. Run `bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis`. The compiler accepted the source. The [joint synthesis replay](../logs/synthesis-01d1a31.log) at `01d1a31` passed the permitted axiom audit (propext, Classical.choice, Quot.sound) and both kernels, exit 0. Lean4Lean checked 53,521 declarations. The only unrelated files at launch were an audit note and a separate untracked precision experiment. The cited modules were committed and unchanged. The numerical algorithms are outside this target. No numerical experiment is evidence for these statements.
