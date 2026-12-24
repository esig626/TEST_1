# How to verify this problem

## Trust the recorded commit

The permanent reference is [3690fdd41508](https://github.com/esig626/TEST_1/commit/3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76). A branch can move. A later edit cannot change the proposition fixed by that commit. If a frozen file differs, reject that checkout for this task. A change requires a new problem authorised by the owner. Do not refresh the hashes to make a failure pass.

Use a clean checkout of the exact revision being reviewed. Use the pinned Lean release, Lake manifest, Mathlib revision and dependency versions. Do not update dependencies. From the repository root run the following in Bash with the freeze commit available in local Git history.

```bash
set -euo pipefail
freeze=3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76
git merge-base --is-ancestor "$freeze" HEAD
git diff --exit-code "$freeze" -- AGENTS.md Statement.lean Statement/Exact.lean \
  FROZEN.sha256 lean-toolchain lakefile.toml lake-manifest.json \
  research/exact/FROZEN.sha256 research/exact/QUESTION.md \
  scripts/ExactAudit.lean scripts/verify-exact.sh
bash scripts/verify-exact.sh integrity
bash scripts/verify-exact.sh statement
```

The statement command builds the module, audits the dependencies and exports both propositions for independent checking. A first run needs the pinned dependencies and access to the Mathlib cache or a prepared copy. A successful statement run establishes no theorem. The [GitHub workflow](../../.github/workflows/exact.yml) checks the frozen files only.

## Verification of later submissions

The example identifiers below are placeholders for future modules. The target names are fixed. All proof modules must import `Statement.Exact`. Do not edit the definition file. Record each actual command, its full output, exit code, Git revision, Lean version and export digest.

| Mode | Required content |
| --- | --- |
| `witness` | A theorem of exactly `MinimaxTesting.Exact.Realises.{u} recipe` for a named closed definition of type `MinimaxTesting.Exact.Recipe`. Audit the definition and all dependencies for an explicit construction. |
| `positive` | A theorem of exactly `MinimaxTesting.Exact.Target.{u}` derived from the checked construction. Both positive checks are required. |
| `negative` | A theorem of exactly `MinimaxTesting.Exact.Impossible.{u}`. A restricted obstruction does not qualify. |
| `theorem` | A supporting theorem. Audit its exact type and mathematical meaning separately. This mode cannot certify a final verdict. |

```bash
# Constructive verdict, both commands
bash scripts/verify-exact.sh witness Statement.Construction Research.correct
bash scripts/verify-exact.sh positive Statement.Construction Research.resolution

# Alternative verdict, the full negation
bash scripts/verify-exact.sh negative Statement.Obstruction Research.impossible

# Repeat for each supporting result
bash scripts/verify-exact.sh theorem Statement.Auxiliary Research.supporting
```

The [auditor](../../scripts/ExactAudit.lean) verifies module ownership, declaration kind, the exact verdict type at an arbitrary universe, and the transitive axiom list. It accepts only `propext`, `Classical.choice` and `Quot.sound`. The [driver](../../scripts/verify-exact.sh) replays the identical export, including dependencies, with `leanchecker --from-export` and the separately implemented `lean4lean --import`. Either rejection, a changed export, an unverified dependency or an incomplete run blocks the label `proved`. Inspect any unsafe code used by tooling separately. No unsafe shortcut, nonstandard axiom or proof placeholder is permitted in a submission.

A kernel checks formal validity. A different human or agent must audit whether the definitions, use of an explicit witness, allowed methods, coverage of all exceptional cases and manuscript claims meet the frozen question. A generic theorem check or a clean CI result cannot replace that review.
