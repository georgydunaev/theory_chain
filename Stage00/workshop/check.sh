#!/bin/sh
# Check the theorem in one folder. Usage: check.sh FOLDER [base|stage00|stage01]
#   base:    only in BASE
#   stage00: also in the kernel of Stage00 (default)
#   stage01: also in the kernel of Stage01, to compare the number of steps
here=$(cd "$(dirname "$0")" && pwd)
logic= small= rules= restart=
case "$1" in
  deduction) small="deduction/small.ML";;
  replacement|definition|definition_parameters) logic="deduction/logic.ML deduction/proof.ML"; small="deduction/small.ML";;     # they extend that logic
  equality) logic="deduction/logic.ML deduction/proof.ML replacement/logic.ML replacement/proof.ML"; small="deduction/small.ML"
    MAXHEAP=${MAXHEAP:-6000}; export MAXHEAP;;                   # 3000 MB, the limit in run.sh, is not enough
  class_terms) logic="deduction/logic.ML deduction/proof.ML replacement/logic.ML replacement/proof.ML equality/logic.ML equality/proof.ML"
    rules=class_terms/rules.ML; restart=restart; MAXHEAP=${MAXHEAP:-9000}; export MAXHEAP;;
esac
files="inductive.ML hilbert.ML definitions.ML $logic $1/logic.ML $rules $1/proof.ML $1/theorem.ML $small $1/examples.ML"
case "${2:-stage00}" in stage00|stage01) files="$files $restart ../kernel.ML ../translator.ML to_stage00.ML translate_theorems.ML";; esac
case "$2" in stage01) files="$files ../../Stage01/kernel.ML ../../Stage01/workshop/translate_theorems.ML";; esac
exec "$here/run.sh" $files
