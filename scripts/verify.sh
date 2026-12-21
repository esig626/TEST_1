#!/usr/bin/env bash
# Check the frozen proposition or replay a particular theorem. Run from any directory.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1

usage() {
  echo 'Usage: bash scripts/verify.sh statement | {f1|theorem} Statement.Module Declaration' >&2
  exit 2
}
mode=${1:-}
case "$mode" in
  statement)
    [[ $# == 1 ]] || usage
    module=Statement
    decl=MinimaxTesting.MixtureTheorem ;;
  f1|theorem)
    [[ $# == 3 ]] || usage
    module=$2
    decl=$3
    [[ $module =~ ^Statement(\.[a-zA-Z_][a-zA-Z0-9_]*)+$ && -f ${module//.//}.lean ]] || usage ;;
  *) usage ;;
esac

if command -v sha256sum >/dev/null; then
  hash=(sha256sum)
else
  hash=(shasum -a 256)
fi
check_inputs() {
  echo '427ef6d5bd205bbedf6ba505bbf74946851f65933e53b0630a2638d44207163c  FROZEN.sha256' | "${hash[@]}" -c -
  "${hash[@]}" -c FROZEN.sha256
}
check_inputs
if git rev-parse --verify HEAD 2>/dev/null; then
  git status --short
fi
lean --version
bin="$(lean --print-prefix)/bin"
for tool in leanchecker lean4lean; do
  [[ -x "$bin/$tool" ]] || { echo "Missing $tool in the pinned toolchain" >&2; exit 1; }
done

# Only the frozen library is a default target. Build the requested module explicitly.
if [[ ! -f .lake/build/lib/lean/Statement.olean ]]; then
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp \
    Mathlib.MeasureTheory.Constructions.Pi Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym \
    Mathlib.MeasureTheory.Measure.ProbabilityMeasure
fi
lake build "+$module"
check_inputs

work="$(mktemp -d "$PWD/.lake/replay.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
lake env lean --run scripts/Audit.lean "$mode" "$module" "$decl" "$work/terms"
test -s "$work/terms"
"$bin/leanchecker" --from-export "$work/terms"
"$bin/lean4lean" --import "$work/terms"

case "$mode" in
  statement) echo 'Checked the statement and dependencies only. F1 has not been proved by this check.' ;;
  f1) echo "Replayed $decl at the exact frozen type in both kernels." ;;
  theorem) echo "Replayed $decl in both kernels. Audit its mathematical scope separately." ;;
esac
