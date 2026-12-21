# R1_coord_02

[Board](../BOARD.md) · [Environment](../ENVIRONMENT.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | R1_coord_02 / R1 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | f382cda6a534c8eb2f2309a140a974f0431386c0aa7b7dd5b0d170578a3b7cfd |
| Exact question and method | Prove in Lean that arbitrary limiting behaviour can be prescribed along countably many distinct rates in both regimes simultaneously. Relate finite and permanent sample tests to admissible sets. |
| Dependencies and their verification status | Realization at c815492, path spacing from arithmetic and exponential growth. |

## Claims and comparisons

**R1-P, proved.** For each injectively indexed sequence of pairs (regime, positive rate) and any table u(i,n)∈[0,1], one fixed array of frozen experiments achieves risk u(i,n)(1−1/M) eventually on each indexed path i. The onset can depend on i. Thus every indexed path can independently prescribe any real limit in [0,1] or an oscillating sequence. This rules out any general interval requirement and includes the possibility of prescribing opposite endpoints on two disjoint dense countable sets. The latter consequences have no separate formal statements. No extension to arbitrary uncountable prescriptions is asserted.

## History and cost

2026-12-21, [RatePaths](../../Statement/RatePaths.lean) at `dbf0692`. Two distinct paths eventually select different cells. Use exponential growth to separate the two kinds, and a diverging difference for two positive rates of the same kind. At each cell use the first enumerated path hitting the cell, or zero when none does. For each i it suffices to separate from the finitely many smaller indices. Realize the prescribed value using the common atom theorem. This construction proves existence and does not implement a finite search for a missing path. It makes no complexity or new exponent claim. N1 and X2 treat arbitrary qualifying sets separately.

## Audit and verification

[A3](A3_cost_01.md) and [A4](A4_fourier_01.md) checked the order of quantifiers. The combined target is [Statement.Synthesis](../../Statement/Synthesis.lean) at `a9c60fd`. Run `bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis`. The compiler accepted the source. The [joint synthesis replay](../logs/synthesis-01d1a31.log) at `01d1a31` passed the permitted axiom audit (propext, Classical.choice, Quot.sound) and both kernels, exit 0. Lean4Lean checked 53,521 declarations. The only unrelated files at launch were an audit note and a separate untracked precision experiment. The cited modules were committed and unchanged. The numerical algorithms are outside this target. No numerical experiment is evidence for these statements.
