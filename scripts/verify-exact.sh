#!/usr/bin/env bash
# Only the exact series project uses this entry point. Run in a clean checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1

usage() {
  echo 'Usage: bash scripts/verify-exact.sh integrity | statement | {witness|positive|negative|theorem} Statement.Module Declaration' >&2
  exit 2
}
mode=${1:-}
case "$mode" in
  integrity|statement)
    [[ $# == 1 ]] || usage
    module=Statement.Exact
    decl=MinimaxTesting.Exact.Target ;;
  witness|positive|negative|theorem)
    [[ $# == 3 ]] || usage
    module=$2
    decl=$3
    [[ $module =~ ^Statement(\.[a-zA-Z_][a-zA-Z0-9_]*)+$ && -f ${module//.//}.lean ]] || usage ;;
  *) usage ;;
esac

if command -v sha256sum >/dev/null; then hash=(sha256sum); else hash=(shasum -a 256); fi
check_inputs() {
  echo '849a10a6df0948a89618d0115349a014a11e9af516f1108eda10925786504b7d  research/exact/FROZEN.sha256' | "${hash[@]}" -c -
  "${hash[@]}" -c research/exact/FROZEN.sha256
  "${hash[@]}" -c FROZEN.sha256
}
check_inputs
[[ $mode != integrity ]] || exit 0
git rev-parse --verify HEAD
git status --short
lean --version
lake --version
bin="$(lean --print-prefix)/bin"
for tool in leanchecker lean4lean; do
  [[ -x "$bin/$tool" ]] || { echo "Missing checker: $tool" >&2; exit 1; }
done
if [[ ! -f .lake/build/lib/lean/Statement.olean ]]; then
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp \
    Mathlib.MeasureTheory.Constructions.Pi Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym \
    Mathlib.MeasureTheory.Measure.ProbabilityMeasure
fi
lake build "+$module"
check_inputs
work="$(mktemp -d "$PWD/.lake/exact-replay.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
lake env lean --run scripts/ExactAudit.lean "$mode" "$module" "$decl" "$work/terms"
test -s "$work/terms"
"${hash[@]}" "$work/terms" > "$work/hash"
cat "$work/hash"
echo 'Replaying the exported declarations in leanchecker'
"$bin/leanchecker" --from-export "$work/terms"
"${hash[@]}" -c "$work/hash"
echo 'Replaying the identical export independently in Lean4Lean'
"$bin/lean4lean" --import "$work/terms"
"${hash[@]}" -c "$work/hash"
check_inputs
case "$mode" in
  statement) echo 'Statement and definitions checked. Neither a proof nor a disproof.' ;;
  witness) echo "Checked $decl. Audit the named recipe for explicitness and compliance." ;;
  positive) echo "Checked $decl at the frozen positive type. Also require the named witness check." ;;
  negative) echo "Checked $decl at the frozen negative type. Audit the scope of impossibility." ;;
  theorem) echo "Checked supporting theorem $decl. This is not a verdict on the target." ;;
esac
