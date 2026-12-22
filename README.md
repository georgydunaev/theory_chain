# theory_chain

An "imaginary history" of the foundations of mathematics: a tiny set theory was found first, and each
richer theory grew out of it, justified by the one before. The stages are the folders `Stage00`, `Stage01`, ...

All stages use the standard classical notions of first-order theory, term, formula and "t is free for x in φ" (FFI).

- `Stage00/THEOREM.md`: the first theorem and its proof on paper.
- `Stage00/kernel.ML`: the kernel of Stage00, with its logic and its four axioms of set theory. `Stage00/kernel_test.ML`: its tests.
- `Stage00/workshop/`: the same theorem, proved in BASE (`/botworkspace/set_theory_prover/program/base/`).
  BASE is only a workshop here. It may contain errors, and its proof is a hint, not the final check:
  that is the kernel of Stage00, to which the proof still has to be translated.

## Check the kernel

    cd Stage00
    printf 'use "kernel.ML"; use "kernel_test.ML";' | poly -q

The axioms of Stage00 are theorems of BASE:

    cd Stage00/workshop
    ./run.sh inductive.ML ../kernel.ML axioms_in_base.ML

## Check the workshop

    cd Stage00/workshop
    ./run.sh inductive.ML logic.ML translation.ML main_theorem.ML definitions.ML first_theorem.ML examples.ML

The axioms of BASE that the proof uses (pairing and "the empty class is a set" count as principles of their own):

    FOOTPRINT=1 ./run.sh inductive.ML logic.ML translation.ML main_theorem.ML definitions.ML first_theorem.ML footprint_report.ML

Read `logic.ML` first: it has the definitions that the theorem is about.
