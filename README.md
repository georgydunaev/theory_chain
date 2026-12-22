# theory_chain

An "imaginary history" of the foundations of mathematics: a tiny set theory was found first, and each
richer theory grew out of it, justified by the one before. The stages are the folders `Stage00`, `Stage01`, ...

- `STEPS.txt`: how the system can become more advanced, step by step, and where to start.
- `Stage00/THEOREM.md`: the first theorem, about defined connectives, and its proof on paper.
- `Stage00/kernel.ML`: the kernel of Stage00: logic, four axioms of set theory, definitions as abbreviations.
  Only this file must be trusted. `Stage00/kernel_test.ML`: its tests.
- `Stage00/translator.ML`: turns proofs in BASE into proofs in Stage00, by recursion. It need not be trusted.
- `Stage00/workshop/`: the theorems, proved in BASE (`/botworkspace/set_theory_prover/program/base/`). BASE is only
  a workshop: a theorem counts when the kernel of Stage00 accepts it. Each theorem has a folder with the coded
  definitions (`logic.ML`, read this first), the proof, the list of theorems and examples. The other files are tools.
- `Stage00_equality_first_stopped/`: earlier work on a first theorem about `=`, with its own copy of the tools.

## Check

    cd Stage00
    printf 'use "kernel.ML"; use "kernel_test.ML";' | poly -q

    cd workshop
    ./run.sh inductive.ML ../kernel.ML axioms_in_base.ML            # the axioms of Stage00 are theorems of BASE
    ./check.sh connectives                                          # the theorem in this folder
