#!/usr/bin/env bash
# Replay the frozen definition or one exact positive / negative result.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1
usage() {
  echo 'Usage: bash scripts/theorem4.sh integrity | statement | {proof|disproof} Statement.Theorem4.Module Declaration' >&2
  exit 2
}
mode=${1:-}
case "$mode" in
  integrity|statement)
    [[ $# == 1 ]] || usage
    module=Statement.Theorem4.Target
    decl=MinimaxTesting.Theorem4.Target ;;
  proof|disproof)
    [[ $# == 3 ]] || usage
    module=$2
    decl=$3
    [[ $module =~ ^Statement\.Theorem4(\.[a-zA-Z_][a-zA-Z0-9_]*)+$ && -f ${module//.//}.lean ]] || usage ;;
  *) usage ;;
esac
if command -v sha256sum >/dev/null; then
  hash=(sha256sum)
else
  hash=(shasum -a 256)
fi
integrity() {
  echo '2f8f24173a17f5bc385f8828b4f0e87ff47303595235cec90e6b61784d7f7558  research/theorem4/FROZEN.sha256' | "${hash[@]}" -c -
  "${hash[@]}" -c research/theorem4/FROZEN.sha256
  "${hash[@]}" -c FROZEN.sha256
}
integrity
[[ $mode != integrity ]] || exit 0
echo "Checking $mode $module $decl"
if git rev-parse --verify HEAD 2>/dev/null; then git status --short; fi
lean --version
[[ $(lean --version) == *"commit 0b77e12952ad39077d80d8bd6b66d601f225c321,"* ]] || {
  echo "Expected the Lean commit pinned by this research branch" >&2; exit 1;
}
bin="$(lean --print-prefix)/bin"
for tool in leanchecker lean4lean; do
  [[ -x "$bin/$tool" ]] || { echo "Missing $tool from the pinned toolchain" >&2; exit 1; }
done
if [[ ! -f .lake/build/lib/lean/Statement.olean ]]; then
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp \
    Mathlib.MeasureTheory.Constructions.Pi Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym \
    Mathlib.MeasureTheory.Measure.ProbabilityMeasure
fi
lake build "+$module"
integrity
work="$(mktemp -d "$PWD/.lake/theorem4.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
lake env lean --run scripts/Theorem4Audit.lean "$mode" "$module" "$decl" "$work/terms"
test -s "$work/terms"
"${hash[@]}" "$work/terms" | awk '{print "Export SHA256: " $1}'
echo 'Lean kernel replay'
"$bin/leanchecker" --from-export "$work/terms"
echo 'Lean4Lean independent replay'
"$bin/lean4lean" --import "$work/terms"
integrity
case "$mode" in
  statement) echo 'Statement and dependencies checked only. The research problem is open.' ;;
  *) echo "Replayed $decl at the exact $mode type. Scope, implementation and validation gates remain separate." ;;
esac
