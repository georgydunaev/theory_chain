#!/bin/sh
# Check the whole chain. Usage: check.sh [kernels]    (kernels: only the tests of the kernels and SetTheory)
# FRESH=1 check.sh: also the tests that already passed with the same files.
# Stops at the first failure, with a status other than 0.
set -e
cd "$(dirname "$0")"
kernel_test() {    # FOLDER FILE...
  folder=$1; shift
  for last in "$@"; do :; done
  uses=$(for f in "$@"; do echo "val _ = PolyML.use \"$f\";"; done)
  # a test that passed with the same files is not run again. FRESH=1 runs all
  passed="$PWD/.cache/passed_$({ poly -v; cd "$folder"; sha256sum "$@"; } | sha256sum | cut -d' ' -f1)"
  [ -z "$FRESH" ] && [ -f "$passed" ] && { echo "@@kernel tests of $folder, $last: not changed since they passed"; return; }
  if out=$(cd "$folder" && echo "$uses" | poly -q $HEAP --error-exit 2>&1); then echo "@@kernel tests of $folder, $last: $(echo "$out" | grep -c '^KERNEL_TEST_PASSED') files passed"; mkdir -p .cache; : > "$passed"
  else echo "@@kernel tests of $folder, $last: failed"; echo "$out" | grep -v '^ok ' | tail -n 30; exit 1; fi
}
jobs=
kernel_test Stage00 kernel.ML kernel_test.ML &
jobs="$jobs $!"
kernel_test Stage01 ../Stage00/kernel.ML kernel.ML to_stage00.ML kernel_test.ML derived.ML derived_test.ML &
jobs="$jobs $!"
kernel_test Stage02 ../Stage00/kernel.ML ../Stage01/kernel.ML ../Stage01/to_stage00.ML ../Stage01/kernel_test.ML \
  ../Stage01/derived.ML ../Stage01/derived_test.ML kernel.ML to_stage01.ML kernel_test.ML \
  without_definitions.ML without_definitions_test.ML &
jobs="$jobs $!"
kernel_test Stage03 ../Stage00/kernel.ML ../Stage01/kernel.ML ../Stage01/to_stage00.ML ../Stage01/kernel_test.ML \
  ../Stage01/derived.ML ../Stage02/kernel.ML ../Stage02/to_stage01.ML ../Stage01/derived_test.ML ../Stage02/kernel_test.ML \
  kernel.ML to_stage02.ML equality.ML kernel_test.ML &
jobs="$jobs $!"
kernel_test Stage04 ../Stage00/kernel.ML ../Stage01/kernel.ML ../Stage01/to_stage00.ML ../Stage01/kernel_test.ML \
  ../Stage01/derived.ML ../Stage02/kernel.ML ../Stage02/to_stage01.ML ../Stage01/derived_test.ML ../Stage02/kernel_test.ML \
  ../Stage03/kernel.ML ../Stage03/to_stage02.ML ../Stage03/equality.ML ../Stage03/kernel_test.ML \
  language.ML kernel.ML rules.ML tautology.ML equality.ML named_terms.ML to_stage03.ML without_names.ML kernel_test.ML &
jobs="$jobs $!"
P=../Stage04
set_theory() {     # FILE...: after the files of the stages
  kernel_test SetTheory ../Stage00/kernel.ML ../Stage01/kernel.ML ../Stage01/to_stage00.ML ../Stage01/kernel_test.ML \
    ../Stage01/derived.ML ../Stage02/kernel.ML ../Stage02/to_stage01.ML ../Stage03/kernel.ML ../Stage03/equality.ML \
    $P/language.ML $P/kernel.ML $P/rules.ML $P/tautology.ML $P/equality.ML $P/named_terms.ML $P/to_stage03.ML $P/without_names.ML \
    tools.ML relations.ML inductive.ML "$@"
}
set_theory tools_test.ML relations_test.ML &
jobs="$jobs $!"
set_theory numbers.ML numbers_test.ML arithmetic.ML arithmetic_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML order.ML order_test.ML &
jobs="$jobs $!"
set_theory cuts.ML cuts_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML order.ML cuts.ML fractions.ML fractions_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML cuts.ML cut_operations.ML cut_operations_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML order.ML cuts.ML fractions.ML cut_operations.ML sums.ML real_numbers.ML real_numbers_test.ML \
  distributive.ML distributive_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML cuts.ML cut_operations.ML cut_difference.ML cut_difference_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML order.ML cuts.ML fractions.ML cut_operations.ML sums.ML real_numbers.ML cut_difference.ML \
  subtraction.ML subtraction_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML order.ML cuts.ML fractions.ML cut_operations.ML sums.ML real_numbers.ML cut_difference.ML \
  distributive.ML subtraction.ML signed.ML signed_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML order.ML cuts.ML fractions.ML cut_operations.ML sums.ML real_numbers.ML cut_difference.ML \
  distributive.ML subtraction.ML signed.ML reciprocal.ML reciprocal_test.ML division.ML division_test.ML &
jobs="$jobs $!"
set_theory numbers.ML arithmetic.ML order.ML cuts.ML fractions.ML cut_operations.ML sums.ML real_numbers.ML cut_difference.ML \
  distributive.ML subtraction.ML signed.ML bounds.ML bounds_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML codes_test.ML hilbert.ML provable.ML provable_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML quantifiers_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML sequents.ML sequents_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML replacement_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML leibniz_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML expressions_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  proof_lists.ML proof_lists_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML programs.ML programs_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML proof_lists.ML programs.ML checker.ML checker_test.ML \
  correct_proofs.ML complete.ML complete_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML stage_checkers.ML stage_checkers_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML stage_checkers.ML stage04_checker_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML correct_proofs.ML complete.ML stage_checkers.ML stage_complete.ML stage_complete_test.ML stages_complete_test.ML &
jobs="$jobs $!"
set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML correct_proofs.ML complete.ML stage_checkers.ML stage_complete.ML stage00_checker_test.ML &
jobs="$jobs $!"
# the tests above run at the same time; wait for each, and stop if one failed
failed=0
for job in $jobs; do wait "$job" || failed=1; done
# these need much memory, so each runs alone
(set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  class_laws.ML atom_laws.ML translation.ML class_terms.ML nothing_new.ML nothing_new_test.ML) || failed=1
(set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML correct_proofs.ML complete.ML stage_checkers.ML stage_complete.ML stage_complete_test.ML stage04_complete_test.ML) || failed=1
(set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML correct_proofs.ML complete.ML stage_checkers.ML translator.ML writers.ML \
  step_translation.ML translator_correct.ML translation_tests.ML translator_test.ML) || failed=1
(set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML correct_proofs.ML complete.ML stage_checkers.ML translator.ML exchange_translator.ML writers.ML \
  step_translation.ML exchange_correct.ML translation_tests.ML exchange_test.ML) || failed=1
(set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML correct_proofs.ML complete.ML stage_checkers.ML translator.ML stage00_rules.ML deduction_translator.ML writers.ML \
  step_translation.ML deduction_correct.ML translation_tests.ML deduction_test.ML) || failed=1
# this one takes more than half an hour. Without the limit for the heap (in megabytes) it can need more than 15 gigabytes
(HEAP=--maxheap=9000; set_theory numbers.ML codes.ML hilbert.ML provable.ML quantifiers.ML natural.ML replacement.ML leibniz.ML expressions.ML \
  axioms.ML proof_lists.ML programs.ML checker.ML correct_proofs.ML complete.ML stage_checkers.ML translator.ML exchange_translator.ML class_translator.ML writers.ML \
  step_translation.ML class_correct.ML translation_tests.ML class_test.ML) || failed=1
[ $failed = 0 ] || { echo KERNEL_TESTS_FAILED; exit 1; }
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
