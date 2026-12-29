#!/bin/sh
# Check the workshop files in BASE. Usage: run.sh FILE...   (files of this folder, in order)
# The word "restart" between two files: the files after it run in a new process that loads the state of the first one.
# This frees the memory that the first files needed: the proofs of class_terms take 3 GB, and 90 MB when they are shared.
# BASE itself is loaded once and kept as a saved state in $CACHE; it is built again if BASE changed.
here=$(cd "$(dirname "$0")" && pwd)
base=${SET_THEORY_PROVER:-/botworkspace/set_theory_prover}
[ -d "$base" ] || base=$here/../../../set_theory_prover     # next to this repository
cache=${CACHE:-$here/.cache}
mkdir -p "$cache" "$base/build"
cd "$base/program" || exit 1
files="shared/libs/000_use_all_libs.ML shared/libs/display_name.ML shared/libs/marked_names.ML base/base_pedestal.ML  base/base_deduction.ML base/base_theorems.ML
base/base_print.ML base/base_trees.ML $here/named_proofs.ML base/base_prover.ML base/base_pairs.ML  base/base_inference.ML"
key=$(cat shared/libs/*.ML $files | cksum | cut -d' ' -f1)
state="$cache/base_$key.state"
exec 9> "$base/build/poly.lock"
flock -n 9 || { echo "@@waiting for another Poly process"; flock 9; }
echo "@@start"
if [ ! -f "$state" ]; then
  { for f in $files; do echo "val _ = PolyML.use \"$f\";"; done
    echo "val _ = PolyML.SaveState.saveState \"$state.new\";"
  } | poly -q --error-exit --maxheap 3000 > "$cache/base.log" 2>&1 && mv "$state.new" "$state" || { tail -20 "$cache/base.log"; exit 1; }
fi
part="$cache/part_$$.state"
trap 'rm -f "$part" "$part.ML"' EXIT
for f in "$@"; do
  if [ "$f" = restart ]; then
    echo "val _ = PolyML.shareCommonData (BaseTrees.history, Theorem.all_theorems);"
    echo "val _ = PolyML.fullGC ();"
    echo "val _ = PolyML.SaveState.saveState \"$part\";"
    echo "@@restart"
  else echo "val _ = PolyML.use \"$here/$f\";"; fi
done > "$part.ML"
check() { { echo "val _ = PolyML.SaveState.loadState \"$1\";"; cat; } | poly -q --error-exit --maxheap ${MAXHEAP:-3000}; }
end='val _ = print "WORKSHOP_END";'
if grep -q '^@@restart' "$part.ML"; then
  sed '/^@@restart/,$d' "$part.ML" | check "$state" || exit 1
  { sed '1,/^@@restart/d' "$part.ML"; echo "$end"; } | check "$part"
else
  { cat "$part.ML"; echo "$end"; } | check "$state"
fi
