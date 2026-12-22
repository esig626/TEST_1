# Individual checks for the Theorem 4 disproof

The immutable verdict command in the root README checks the exact theorem and replays its dependencies. The scripts here provide an additional record for each named theorem in that proof. They never edit the export, the frozen type or either checker.

Use the pinned toolchain. Work from the root of a clean proof checkout. Set `checks` to the absolute path to this directory and `out` to an empty directory outside the source tree. Keep the exported terms from the official command for the inventory. The command below copies them after hashing, while the checker is still running. Do not run another Theorem 4 export in the same checkout at the same time.

```bash
set -eu
git diff --exit-code 006be7b -- Statement/Theorem4/Target.lean research/theorem4/FROZEN.sha256 scripts/theorem4.sh scripts/Theorem4Audit.lean
bash scripts/theorem4.sh integrity
bash scripts/theorem4.sh disproof Statement.Theorem4.Result MinimaxTesting.Theorem4.impossible > "$out/verdict.log" 2>&1 &
pid=$!
while kill -0 "$pid" 2>/dev/null; do
  if grep -q '^Export SHA256:' "$out/verdict.log"; then
    cp .lake/theorem4.*/terms "$out/terms"
    break
  fi
  sleep 2
done
rc=0
wait "$pid" || rc=$?
echo "exit $rc" >> "$out/verdict.log"
test "$rc" = 0
lake env lean --run "$checks/Support.lean" "$checks/origins.txt" > "$out/types.jsonl"
python3 "$checks/Inventory.py" "$out/terms" "$out/verdict.log" "$out/types.jsonl"
```

Each record contains the module, name, universe parameters, printed type and axiom list. The inventory locates the individual theorem records in the shared kernel input. Expression indices are local to the corresponding export. An index alone conveys no verification status. Acceptance requires the matching whole-export digest and both kernel verdicts. The official command prints the Lean4Lean declaration count and final success line only on success. The roster excludes the independent finite-converse implication, which is checked separately with the root README's supporting theorem command.

For the independent coverage check, run the following in the proof checkout. Use the digest that the official command printed for that run.

```bash
digest=$(awk '/^Export SHA256:/ {print $3}' "$out/verdict.log")
python3 "$checks/CrossCheck.py" "$out/terms" "$digest" "$out/types.jsonl"
```

[Independent review](../attempts/T4-042.md) describes the source layout assumptions and graph traversal. This check supplements both kernels. Only the matching export, verified type and successful replays establish the verdict.
