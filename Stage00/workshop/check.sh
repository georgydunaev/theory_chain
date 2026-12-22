#!/bin/sh
# Check the theorem in one folder: first in BASE, then in the kernel of Stage00. Usage: check.sh FOLDER [base]
# With "base" as second argument the translation to Stage00 is left out.
here=$(cd "$(dirname "$0")" && pwd)
theorem="inductive.ML hilbert.ML definitions.ML $1/logic.ML $1/proof.ML $1/theorem.ML $1/examples.ML"
[ "$2" = base ] || theorem="$theorem ../kernel.ML ../translator.ML to_stage00.ML translate_theorems.ML"
exec "$here/run.sh" $theorem
