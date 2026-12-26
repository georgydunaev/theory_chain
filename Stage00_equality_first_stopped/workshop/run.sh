#!/bin/sh
# Check the workshop files in BASE. Usage: run.sh FILE...   (files of this folder, in order)
# FOOTPRINT=1: also record the axioms that each theorem uses (footprint.ML).
# BASE itself is loaded once and kept as a saved state in $CACHE; it is built again if BASE changed.
here=$(cd "$(dirname "$0")" && pwd)
base=${SET_THEORY_PROVER:-/botworkspace/set_theory_prover}
cache=${CACHE:-$here/.cache}
mkdir -p "$cache"
cd "$base/program" || exit 1
recorder=""; pairs=""
[ "${FOOTPRINT:-0}" = 1 ] && recorder="$here/footprint.ML" pairs="$here/footprint_pairs.ML"
files="shared/libs/000_use_all_libs.ML base/base_pedestal.ML $recorder base/base_deduction.ML base/base_theorems.ML
base/base_print.ML base/base_trees.ML $here/named_proofs.ML base/base_prover.ML base/base_pairs.ML $pairs base/base_inference.ML"
key=$(cat shared/libs/*.ML $files | cksum | cut -d' ' -f1)
state="$cache/base_$key.state"
exec 9> "$base/build/poly.lock"
flock 9
if [ ! -f "$state" ]; then
  { for f in $files; do echo "val _ = PolyML.use \"$f\";"; done
    echo "val _ = PolyML.SaveState.saveState \"$state.new\";"
  } | poly -q --error-exit --maxheap 3000 > "$cache/base.log" 2>&1 && mv "$state.new" "$state" || { tail -20 "$cache/base.log"; exit 1; }
fi
{
  echo "val _ = PolyML.SaveState.loadState \"$state\";"
  for f in "$@"; do echo "val _ = PolyML.use \"$here/$f\";"; done
  echo 'val _ = print "WORKSHOP_END";'
} | poly -q --error-exit --maxheap 3000
