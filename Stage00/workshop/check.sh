#!/bin/sh
# Check the theorem in one folder. Usage: check.sh FOLDER [base|stage00|stage01]
#   base:    only in BASE
#   stage00: also in the kernel of Stage00 (default)
#   stage01: also in the kernel of Stage01, to compare the number of steps
here=$(cd "$(dirname "$0")" && pwd)
files="inductive.ML hilbert.ML definitions.ML $1/logic.ML $1/proof.ML $1/theorem.ML $1/examples.ML"
case "${2:-stage00}" in stage00|stage01) files="$files ../kernel.ML ../translator.ML to_stage00.ML translate_theorems.ML";; esac
case "$2" in stage01) files="$files ../../Stage01/kernel.ML ../../Stage01/workshop/translate_theorems.ML";; esac
exec "$here/run.sh" $files
