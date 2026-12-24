# Stage 1 verification record

On 24 December 2026 the exact question was frozen at [3690fdd41508](https://github.com/esig626/TEST_1/commit/3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76). The parent was the existing main revision `0110369fe1b93810fab1290862ad7383290cf5b4327971776c61b0d8869afd8a`. No candidate general formula or mathematical proof was submitted. No research attempts have begun.

## Checks performed

The pinned Lean distribution was checked against its published archive digest. The nine package checkouts matched the revisions in the inherited manifest. In a clean detached worktree of the freeze commit, using the prepared dependency cache and a clean project build directory, the following command exited with status zero.

```bash
bash scripts/verify-exact.sh statement
```

The two proposition definitions used only the three permitted axioms. Lean's default kernel accepted the export and Lean4Lean independently checked 24,999 declarations. Both passes used identical bytes. The verification driver printed its standard success message for the exported definitions. It did not prove or disprove the research question.

The three verdict modes for a witness, a positive proof and a negative proof were each tested against a declaration requiring an extra premise. The auditor rejected all three. A temporary copy with an extra newline in the target file failed the integrity check. The workflow shell steps were also checked locally with files read from the frozen Git tree.

## Statement log

The temporary export directory is abbreviated below.

```text
research/exact/FROZEN.sha256: OK
FROZEN.sha256: OK
Statement/Exact.lean: OK
scripts/ExactAudit.lean: OK
research/exact/QUESTION.md: OK
AGENTS.md: OK
Statement.lean: OK
lean-toolchain: OK
lakefile.toml: OK
lake-manifest.json: OK
3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76
Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)
Lake version 5.0.0-src+0b77e12 (Lean version 4.37.0-rc1)
Current branch: HEAD
Using cache from origin: (some leanprover-community/mathlib4)
No files to download
Already decompressed 2707 file(s)
✔ [5439/5442] Built Statement (1.4s)
✔ [5441/5442] Built Statement.Exact (1.2s)
Build completed successfully (5442 jobs).
research/exact/FROZEN.sha256: OK
FROZEN.sha256: OK
Statement/Exact.lean: OK
scripts/ExactAudit.lean: OK
research/exact/QUESTION.md: OK
AGENTS.md: OK
Statement.lean: OK
lean-toolchain: OK
lakefile.toml: OK
lake-manifest.json: OK
MinimaxTesting.Exact.Target in Statement.Exact depends on [propext, Classical.choice, Quot.sound]
MinimaxTesting.Exact.Impossible in Statement.Exact depends on [propext, Classical.choice, Quot.sound]
47554c45f3218119f8ec3ce72ef3cf73977256a970d175c4cd88b1c61a885411  <temporary>/terms
Replaying the exported declarations in leanchecker
Lean default kernel accepts the solution
<temporary>/terms: OK
Replaying the identical export independently in Lean4Lean
checked 24999 declarations
<temporary>/terms: OK
research/exact/FROZEN.sha256: OK
FROZEN.sha256: OK
Statement/Exact.lean: OK
scripts/ExactAudit.lean: OK
research/exact/QUESTION.md: OK
AGENTS.md: OK
Statement.lean: OK
lean-toolchain: OK
lakefile.toml: OK
lake-manifest.json: OK
Statement and definitions checked. Neither a proof nor a disproof.
Exit status 0
```
