# theory_chain

An "imaginary history" of the foundations of mathematics: a tiny set theory was found first, and each
richer theory grew out of it, justified by the one before. The stages are the folders `Stage00`, `Stage01`, ...

- `STEPS.txt`: how the system can become more advanced, step by step, and where to start.
- `Stage00/THEOREM.md`: the first theorem, about defined connectives, and its proof on paper.
- `Stage00/kernel.ML`: the kernel of Stage00: logic, four axioms of set theory, definitions as abbreviations.
  Only this file must be trusted. `Stage00/kernel_test.ML`: its tests.
- `Stage00/DEFINITIONS.md`: the theorem that defined names, also with parameters, can be added safely, and its proof on
  paper. It justifies `define` in the kernel.
- `Stage00/translator.ML`: turns proofs in BASE into proofs in Stage00 or a later stage, by recursion. It need not be
  trusted.
- `Stage00/workshop/`: the theorems, proved in BASE (`/botworkspace/set_theory_prover/program/base/`,
  or `set_theory_prover` next to this repository). BASE is only
  a workshop: a theorem counts when the kernel of Stage00 accepts it. Each theorem has a folder with the coded
  definitions (`logic.ML`, read this first), the proof, the list of theorems and examples. The other files are tools.
- `Stage01/THEOREM.md`: the theorem that proofs from assumptions can be added safely (the deduction theorem for
  first-order logic), and its proof on paper.
- `Stage01/kernel.ML`: the kernel of Stage01: theorems of Stage00, and rules for assumptions. This file and the kernel of
  Stage00 must be trusted. `Stage01/kernel_test.ML`: its tests.
- `Stage01/to_stage00.ML`: turns proofs in Stage01 into proofs in Stage00.
- `Stage01/derived.ML`: derived rules for "not", "and", "or", "iff", "exists", and the use of a lemma. Need not be
  trusted. `Stage01/derived_test.ML`: its tests.
- `Stage02/THEOREM.md`: the theorem that equivalent formulas can be replaced safely, also under quantifiers, and its
  proof on paper.
- `Stage02/kernel.ML`: the kernel of Stage02: the rules of Stage01, and replacement. This file and the kernels of Stage00
  and Stage01 must be trusted. `Stage02/kernel_test.ML`: its tests.
- `Stage02/to_stage01.ML`: turns proofs in Stage02 into proofs in Stage01, and further into proofs in Stage00.
- `Stage02/without_definitions.ML`: turns proofs in Stage00 with defined names into proofs in Stage00 without them. It
  needs renaming and replacement, so it is in Stage02. `Stage02/without_definitions_test.ML`: its tests.
- `Stage03/THEOREM.md`: the theorem that equal classes can be exchanged safely (the law of Leibniz), and its proof on paper.
- `Stage03/kernel.ML`: the kernel of Stage03: the rules of Stage02, and this law. This file and the kernels of Stage00,
  Stage01 and Stage02 must be trusted. `Stage03/kernel_test.ML`: its tests, and those of `equality.ML`.
- `Stage03/to_stage02.ML`: turns proofs in Stage03 into proofs in Stage02, and further into proofs in Stage00.
- `Stage03/equality.ML`: the symbol "=" as a defined name, and its rules, also inside other defined names. Need not be
  trusted.
- `Stage04/THEOREM.md`: class terms `{x | A}` can be added safely: the proof on paper, the theorem inside Stage00, and what
  is still missing.
- `Stage04/language.ML`: formulas with class terms.
- `Stage04/kernel.ML`: the kernel of Stage04: the rules of Stage01 for these formulas, instantiation with a term, and the law of
  class terms. This file, `language.ML` and the kernels of Stage00 to Stage03 must be trusted. `Stage04/kernel_test.ML`: its tests.
- `Stage04/rules.ML`: derived rules, for example for the elements of a class term. Need not be trusted.
- `Stage04/equality.ML`: the rules for `=` between terms, and replacement of equal terms and equivalent formulas, also inside
  class terms. Need not be trusted.
- `Stage04/named_terms.ML`: names for terms: the empty class, `{a, b}`, `(a, b)`, "the only y with ...", `f(x)`, and their first
  theorems. Need not be trusted.
- `Stage04/without_names.ML`: turns proofs with defined names, for example "=" between class terms, into proofs without them. Need
  not be trusted.
- `Stage04/tautology.ML`: propositional steps: a formula from premises, if it follows by propositional logic. Need not be trusted.
- `SetTheory/relations.ML`: ordered pairs, relations, functions, the value `f(x)`, equal functions, composition. The proofs are
  written in Stage04. `SetTheory/relations_test.ML`: the statements, and an example.
- `SetTheory/inductive.ML`: the least class closed under given clauses, with induction. `SetTheory/numbers.ML`: natural numbers,
  induction, and functions defined by recursion. `SetTheory/numbers_test.ML`: the statements, and an example.
  `SetTheory/arithmetic.ML`: addition and multiplication: commutative, associative, distributive. `SetTheory/arithmetic_test.ML`:
  the statements, and 2 * 3 = 6.
  `SetTheory/order.ML`: cancellation and the order of the numbers. `SetTheory/order_test.ML`: its statements.
  `SetTheory/cuts.ML`: cuts of any ordered class (classes that are closed downwards), and least upper bounds of families of cuts.
  `SetTheory/fractions.ML`: fractions, their order, and the real numbers that are not negative, as cuts of fractions: two of them
  can be compared, and each family of them with an upper bound has a least one. `SetTheory/cuts_test.ML`,
  `SetTheory/fractions_test.ML`: the statements.
  `SetTheory/cut_operations.ML`: an operation on an ordered class gives one on its cuts, with the same laws.
  `SetTheory/sums.ML`: a program that proves equations between sums of products, for natural numbers and others.
  `SetTheory/real_numbers.ML`: addition and multiplication of fractions and of real numbers that are not negative: commutative,
  associative, with 0 and 1, and they keep the order. `SetTheory/distributive.ML`: a * (b + c) = a * b + a * c.
  `SetTheory/cut_difference.ML`: subtraction of cuts. `SetTheory/subtraction.ML`: subtraction of real numbers, a + (b - a) = b for
  a at most b, and the law of Archimedes for fractions. `SetTheory/cut_operations_test.ML`, `SetTheory/real_numbers_test.ML`,
  `SetTheory/distributive_test.ML`, `SetTheory/cut_difference_test.ML`, `SetTheory/subtraction_test.ML`: the statements.
  `SetTheory/signed.ML`: all real numbers, also the negative ones, as differences of two cuts: the laws of +, * and -, and of
  the order. `SetTheory/signed_test.ML`: the statements.
  `SetTheory/reciprocal.ML`: 1 / a for a cut a. `SetTheory/division.ML`: 1 / x for all real numbers, with x * (1 / x) = 1 if x is
  not 0. `SetTheory/reciprocal_test.ML`, `SetTheory/division_test.ML`: the statements.
  `SetTheory/bounds.ML`: each family of real numbers that has a member and an upper bound has a least upper bound.
  `SetTheory/bounds_test.ML`: the statements.
  `SetTheory/codes.ML`: codes of formulas; each code can be read in only one way. `SetTheory/codes_test.ML`: the statements.
  `SetTheory/provable.ML`: provable formulas and the deduction theorem for propositional logic, now also proved in Stage04.
  `SetTheory/provable_test.ML`: the statements, and an example.
  `SetTheory/quantifiers.ML`: the coded logic of Stage00 with quantifiers, and its deduction theorem for one class of
  assumptions. `SetTheory/quantifiers_test.ML`: the statements, and cases in which the definitions must hold or must fail.
  `SetTheory/sequents.ML`: the theorem that justifies Stage01: a formula that is provable there without assumptions is
  provable in Stage00. `SetTheory/sequents_test.ML`: the statements and small cases.
  `SetTheory/replacement.ML`: the theorem that justifies Stage02: its theorems are theorems of Stage01.
  `SetTheory/replacement_test.ML`: the statements, and cases in which the definitions must hold or must fail.
  `SetTheory/leibniz.ML`: the theorem that justifies Stage03: its theorems are theorems of Stage02, if extensionality is
  provable. `SetTheory/leibniz_test.ML`: the statements, and cases in which the definitions must hold or must fail.
  `SetTheory/expressions.ML`: codes of formulas with class terms, and the coded rules of Stage04.
  `SetTheory/expressions_test.ML`: cases in which the definitions must hold or must fail.
  `SetTheory/nothing_new.ML`: the theorem that justifies Stage04: each formula without class terms that it proves is a theorem
  of Stage01, if extensionality and comprehension are provable. `SetTheory/nothing_new_test.ML`: the statement. The steps before
  it: `class_laws.ML` and `atom_laws.ML` (laws of Stage01 for the formulas that say "n is {i | p}"), `translation.ML` (the
  translation of formulas with class terms, which exists and is unique), `class_terms.ML` (putting a class term for a variable).
  `SetTheory/proof_lists.ML`: proofs as finite lists, for any inductive list of rules: what the rules prove is what occurs in
  such a list. `SetTheory/proof_lists_test.ML`: the statement for the stages, a small proof, and a list that is none.
  `SetTheory/programs.ML`: a small programming language, coded as sets: what each instruction does, that a program has at most
  one result, and a rule for proofs about programs that run themselves. `SetTheory/programs_test.ML`: the statements, a program
  that swaps the parts of a pair, and one that never ends.
  `SetTheory/checker.ML`: from any list of rules, a program that checks proofs, and the theorem that all it accepts follows from
  the rules. `SetTheory/checker_test.ML`: the theorem for a small list of rules, a proof that the program accepts, and one that it
  refuses.
  `SetTheory/axioms.ML`: codes of the axioms of set theory.
  `SetTheory/stage_checkers.ML`: the rules of all stages, from Stage00 to Stage04, for this program, and the theorem that all it accepts is provable
  in the stage. `SetTheory/stage_checkers_test.ML`: what the rules of Stage01 to Stage03 prove, and a
  run on a proof that uses the axiom of the empty set.
  `SetTheory/stage04_checker_test.ML`: the statement for Stage04, a small proof that the program accepts, and the theorem that
  follows from this run.
  `SetTheory/complete.ML`: the converse for any list of rules: the program accepts each correct proof, and if x follows from the rules,
  then there is a correct proof of x. `SetTheory/complete_test.ML`: this for a small list of rules.
  `SetTheory/stage_complete.ML`: the rules of `stage_checkers.ML` prove each theorem of the stage, so the program accepts a proof
  of each. `SetTheory/stage_complete_test.ML`, `stages_complete_test.ML`, `stage04_complete_test.ML`: the statements.
  `SetTheory/stage00_checker_test.ML`: both statements for Stage00, and a small proof.
  `SetTheory/correct_proofs.ML`: what a list of steps for the checker is in which no step is wrong, and what it proves.
  `SetTheory/translator.ML`: a program that turns proofs in Stage02 into proofs in Stage01. `SetTheory/writers.ML`: tools for proofs
  about programs that write proofs. `SetTheory/translator_correct.ML`: the theorem that the result of this program is always correct:
  for each correct proof in Stage02 it gives a correct proof in Stage01 of the same theorems. `SetTheory/translator_test.ML`: the
  statement, and the translation of a small proof.
  `SetTheory/exchange_translator.ML`, `exchange_correct.ML`, `exchange_test.ML`: the same from Stage03 to Stage02.
  `SetTheory/deduction_translator.ML`, `deduction_correct.ML`, `deduction_test.ML`: the same from Stage01 to Stage00. Stage00 has no
  assumptions, so a theorem p with the assumptions l becomes the chain of implications (l => p), as in `Stage01/THEOREM.md`.
  `SetTheory/stage00_rules.ML`: what (l => p) is.
  `SetTheory/class_translator.ML`, `class_correct.ML`, `class_test.ML`: the same from Stage04 to Stage03. A formula with class terms
  becomes a formula without them, as in `Stage04/THEOREM.md`. If a proof in Stage04 proves p from no assumptions, and p has no class
  terms, then the program gives a proof of p itself in Stage03. The test takes more than half an hour.
  `SetTheory/step_translation.ML`: what the four proofs have in common. `SetTheory/translation_tests.ML`: what the tests have in common.
  `SetTheory/natural.ML`: the coded logic of Stage01, and tools for proofs about it.
  `SetTheory/hilbert.ML`: small proofs in the coded logics.
  `SetTheory/tools.ML`: small steps for the proofs in this folder. `SetTheory/tools_test.ML`: definitions keep the variables of
  the terms that are put into them.
- `Stage04/to_stage03.ML`: proofs with class terms, turned into proofs in Stage03.
- `Stage00_equality_first_stopped/`: earlier work on a first theorem about `=`, with its own copy of the tools.

## Check

    ./check.sh             # everything; stops at the first failure, with a status other than 0
    FRESH=1 ./check.sh     # also the kernel tests that already passed with the same files
    ./check.sh kernels     # only the tests of the kernels and SetTheory: 3 minutes

One theorem, in one folder of the workshop (`cd Stage00/workshop`):

    ./check.sh connectives                  # in BASE and in the kernel of Stage00
    ./check.sh deduction base               # only in BASE
    ./check.sh deduction stage01            # also in the kernel of Stage01, with the number of steps

`class_terms` is the longest one: about 15 minutes and 9 GB of memory.
