# Reproducing this run

Working branch `research/strong-converse` from `0110369fe1b93810fab1290862ad7383290cf5b4327971776c61b0d8869afd8a`. The board and per-attempt records distinguish development checks, replays and reviews. No change to the frozen files is required.

## Host on 2026-12-21

Raspberry Pi 4 Model B Rev 1.5, AArch64 Linux, four CPUs, 7.6 GiB RAM, no swap. Initially 812 GiB free on the workspace volume. Git, Bash, Python, curl, zstd, tar and SHA-256 utilities were available. No Lean on the initial PATH. The first statement check passed the checksum stage and stopped at the Lean version check. A retry during extraction encountered an unavailable shared library. Both setup failures were resolved by completing the local toolchain extraction.

The [official Linux AArch64 archive](https://github.com/leanprover/lean4/releases/download/v4.37.0-rc1/lean-4.37.0-rc1-linux_aarch64.tar.zst) matched SHA-256 `ab28c2c36d3f5e79b5ef389896f585ef04c6a726a626f7037aef67595c13d04a`. It contains Lean, Lake, leanchecker and Lean4Lean. Lean reports version 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. Local dependency checkouts were made from cached Git objects after comparing each HEAD to the manifest. Their remotes were set to the manifest URLs and the revisions checked out detached. Mathlib is pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The statement script populated the pinned subset of the Mathlib cache. Further modules for the proofs were fetched with the cache executable.

## Local commands

From this checkout use the following commands. On another host use the corresponding official pinned toolchain for that platform. Lake can fetch the manifest dependencies directly.

```bash
export PATH="$PWD/.lake/toolchains/lean-4.37.0-rc1-linux_aarch64/bin:$PATH"
export LEAN_NUM_THREADS=2
bash scripts/verify.sh statement
lake exe cache get Mathlib.MeasureTheory.Integral.Pi Mathlib.Data.EReal.BigOperators
bash scripts/verify.sh f1 Statement.Formal MinimaxTesting.mixtureProof
bash scripts/verify.sh theorem Statement.Realization MinimaxTesting.Realization.realize_rates
bash scripts/verify.sh theorem Statement.Exponents MinimaxTesting.Transfer.comparison
```

The [statement log](logs/statement-ede2b48.log) reports a successful axiom audit, Lean replay and independent replay of 25,032 declarations. It covers the frozen definition and dependencies only. The initial check started at `ede2b48` with branch bookkeeping continuing during the run. Early research checks may have other modules under development in the checkout. For the validation runs in independent clean checkouts, see the [verification index](VERIFICATION.md).

On the Pi serialize large exports. Concurrent cold Lean imports caused significant I/O pressure. One-thread development checks can use `lake env lean` or an equivalent cached LEAN_PATH, with a shared lock at `.lake/lean.lock`. These do not replace the official script. Active logs are under `.lake/` until copied into [logs](logs). A final line `exit=0` together with both kernel messages is required.
