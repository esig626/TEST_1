# Reproducing the checks

The immutable proof revision is [60d810fe5720](https://github.com/esig626/TEST_1/commit/60d810fe5720da3f942b88b403f013964eb9154d1c00bf8f76dd01e2b283baea). It contains all five proof modules. Later commits record checks and the [preprint](../manuscript/Exact_Renyi_Tensorisation.pdf). Each individual command uses the original [driver](../../../scripts/verify-exact.sh) and [auditor](../../../scripts/ExactAudit.lean). A build of the library alone does not perform these checks.

Use the pinned Lean release including both checkers and the dependency versions from the unchanged Lake manifest. Use a new directory with a clean project build. In the runs recorded here the package checkouts and Mathlib cache were already available. The additional cache command below fetches the extra imports when starting without their compiled modules. The first checks below are the ones specified in [VERIFY.md](../VERIFY.md).

```bash
set -euo pipefail
git clone --single-branch --branch research/exact-renyi-all-orders https://github.com/esig626/TEST_1.git exact-review
cd exact-review
git switch --detach 60d810fe5720da3f942b88b403f013964eb9154d1c00bf8f76dd01e2b283baea
freeze=3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76
git merge-base --is-ancestor "$freeze" HEAD
git diff --exit-code "$freeze" -- AGENTS.md Statement.lean Statement/Exact.lean \
  FROZEN.sha256 lean-toolchain lakefile.toml lake-manifest.json \
  research/exact/FROZEN.sha256 research/exact/QUESTION.md \
  scripts/ExactAudit.lean scripts/verify-exact.sh
bash scripts/verify-exact.sh integrity
bash scripts/verify-exact.sh statement
lake exe cache get Mathlib.Analysis.Analytic.Binomial \
  Mathlib.MeasureTheory.Integral.Pi Mathlib.MeasureTheory.Integral.MeanInequalities
bash scripts/verify-exact.sh witness Statement.Construction MinimaxTesting.Exact.correct
bash scripts/verify-exact.sh positive Statement.Construction MinimaxTesting.Exact.resolution
```

The witness check covers the explicit definition. The positive check covers the exact existential proposition. Both export the named root and all dependencies. For each invocation the digest must remain the same from export through both kernel runs. The root differs between the commands, so the two commands have different digests.

The [index](ProofChecks.md) links the declaration types, all successful individual checks and the recorded digests. To run the separate checks of the 29 supporting declarations in the same checkout, use the following commands.

```bash
set -euo pipefail
for name in high_nonneg le_high ratio_nonneg ratio_le_one high_mul_ratio \
    high_measurable ratio_measurable entry_nonneg entry_le density_integrable \
    entry_integrable admissible expand entry_two benchmark pointwise \
    sample_integrable integrable eval
do
  bash scripts/verify-exact.sh theorem Statement.Expansion "MinimaxTesting.Exact.Expan.$name"
done
for name in sample_probability mixture_probability p_nonneg q_nonneg \
    p_measurable q_measurable p_density q_density
do
  bash scripts/verify-exact.sh theorem Statement.Products "MinimaxTesting.Exact.Products.$name"
done
bash scripts/verify-exact.sh theorem Statement.Scalar MinimaxTesting.Exact.scalar_series
bash scripts/verify-exact.sh theorem Statement.Density MinimaxTesting.Exact.density_formula
git status --short
```

For a machine with limited memory, running these in sequence avoids overlapping large exports. A first attempt at the positive command exited 137 during concurrent exports. The [retry](../logs/positive_retry.log) passed on the same checkout with fewer simultaneous processes. No source, dependency, axiom or verification change was made.

## Independent inspection

See the [quantifier comparison](../attempts/S001.md), [mathematical audit and dependency inspection](../attempts/A001.md), [formal review](../attempts/K001.md), [literature review](../attempts/L001.md) and [referee report](../attempts/R001.md). The role of each review differs from that of a kernel replay. In particular, inspect the use of the explicit finite tuple set in `Expan.recipe` and the coefficient `binCoeff`. The bijection used to enumerate a fixed finite set does not determine any summand. The theorem `Expan.expand` removes that enumeration for every real functional of the kernel.
