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
kernel_test Stage02 ../Stage00/kernel.ML ../Stage01/kernel.ML ../Stage01/to_stage00.ML ../Stage01/kernel_test.ML \
  ../Stage01/derived.ML ../Stage01/derived_test.ML kernel.ML to_stage01.ML kernel_test.ML \
  without_definitions.ML without_definitions_test.ML
kernel_test Stage03 ../Stage00/kernel.ML ../Stage01/kernel.ML ../Stage01/to_stage00.ML ../Stage01/kernel_test.ML \
  ../Stage01/derived.ML ../Stage02/kernel.ML ../Stage02/to_stage01.ML ../Stage01/derived_test.ML ../Stage02/kernel_test.ML \
  kernel.ML to_stage02.ML equality.ML kernel_test.ML
kernel_test Stage04 ../Stage00/kernel.ML ../Stage01/kernel.ML ../Stage01/to_stage00.ML ../Stage01/kernel_test.ML \
  ../Stage01/derived.ML ../Stage02/kernel.ML ../Stage02/to_stage01.ML ../Stage01/derived_test.ML ../Stage02/kernel_test.ML \
  ../Stage03/kernel.ML ../Stage03/to_stage02.ML ../Stage03/equality.ML ../Stage03/kernel_test.ML \
  language.ML kernel.ML rules.ML tautology.ML equality.ML named_terms.ML to_stage03.ML without_names.ML kernel_test.ML
P=../Stage04
kernel_test SetTheory ../Stage00/kernel.ML ../Stage01/kernel.ML ../Stage01/to_stage00.ML ../Stage01/kernel_test.ML \
  ../Stage01/derived.ML ../Stage02/kernel.ML ../Stage02/to_stage01.ML ../Stage03/kernel.ML ../Stage03/equality.ML \
  $P/language.ML $P/kernel.ML $P/rules.ML $P/tautology.ML $P/equality.ML $P/named_terms.ML $P/to_stage03.ML $P/without_names.ML \
  tools.ML relations.ML inductive.ML numbers.ML arithmetic.ML codes.ML \
  relations_test.ML numbers_test.ML arithmetic_test.ML codes_test.ML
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
workshop check.sh replacement                                   # justifies Stage02
workshop check.sh equality                                      # justifies Stage03
workshop check.sh class_terms                                   # justifies Stage04
workshop check.sh definition                                    # justifies define, without parameters
workshop check.sh definition_parameters                         # justifies define, with parameters
echo CHECK_PASSED
