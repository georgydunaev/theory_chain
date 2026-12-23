#!/bin/sh
# Check the whole chain. Usage: check.sh [kernels]    (kernels: only the tests of the kernels)
# Stops at the first failure, with a status other than 0.
set -e
cd "$(dirname "$0")"
kernel_test() {    # FOLDER FILE...
  folder=$1; shift
  echo "@@kernel tests of $folder"
  uses=$(for f in "$@"; do echo "val _ = PolyML.use \"$f\";"; done)
  if out=$(cd "$folder" && echo "$uses" | poly -q --error-exit 2>&1); then echo "$out" | grep '^KERNEL_TEST_PASSED'
  else echo "$out" | grep -v '^ok ' | tail -n 30; exit 1; fi
}
kernel_test Stage00 kernel.ML kernel_test.ML
kernel_test Stage01 ../Stage00/kernel.ML kernel.ML to_stage00.ML kernel_test.ML derived.ML derived_test.ML
[ "$1" = kernels ] && exit 0
workshop() {       # COMMAND of Stage00/workshop, with its arguments
  echo "@@$*"
  command=$1; shift
  if out=$("Stage00/workshop/$command" "$@" 2>&1); then echo "$out" | grep -aE '^@@(Stage|BASE|example|all)'
  else echo "$out" | tail -n 30; exit 1; fi
}
workshop run.sh inductive.ML ../kernel.ML axioms_in_base.ML     # the axioms of Stage00 are theorems of BASE
workshop check.sh connectives
workshop check.sh deduction_propositional
workshop check.sh deduction                                     # justifies Stage01
echo CHECK_PASSED
