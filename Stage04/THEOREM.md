# Stage04: class terms can be added safely

**State:** the translation is a program (`to_stage03.ML`), and this page has the proof on paper. The theorem is not coded yet,
so by the rules in `../STEPS.txt` there is no kernel of Stage04. Proofs with class terms can be written now: the program
turns them into theorems of the kernel of Stage03.

## Two systems

**Stage03** proves statements `Γ ⊢ φ`; its rules are in `../Stage03/THEOREM.md`. Its only terms are variables.

**Stage04** has one more kind of term, `{x | φ}`: the class of all sets x with φ. A term may stand wherever a variable may
stand, except after a quantifier. In `{x | φ}` the variable x is bound. Below, t and u are terms. Stage04 has the axioms and rules
of Stage01 for all its formulas, the theorems of Stage03, and:

- `((∀x φ) → φ[t/x])`, if t is free for x in φ: no free variable of t gets bound.
- The law of class terms, if t is free for x in φ: `((t ∈ {x | φ}) ↔ (t is a set and φ[t/x]))`. "t is a set" is `(∃y (t ∈ y))`.

"t is a set" is needed. For `R = {x | (x ∉ x)}` the law without it gives `((R ∈ R) ↔ (R ∉ R))`. With it, R is not a set.

## Translation

φ* is a formula without class terms. For variables c and x let `D(c)` be "c is `{x | φ}`":
`(∀x ((x ∈ c) ↔ (x is a set and φ*)))`.

- `*` commutes with `⊥`, `→` and `∀`. An atom without class terms stays the same.
- An atom with class terms, say `(u ∈ {x | φ})` with a variable u, becomes `(∃c (D(c) ∧ (u ∈ c)))`. With several class terms, there is
  one such quantifier for each of them, from left to right. Defined names, such as `(t = u)`, are translated in the same way.

The new variable c is `#1` for the first argument of an atom, `#2` for the second, and so on. The formulas of Stage04 have no variable
with `#`. So the translation does not depend on the names in φ, and `(φ[y/x])*` is `φ*[y/x]` for a variable y that is free for x.

**Theorem.** If `Γ ⊢ φ` in Stage04, then `Γ* ⊢ φ*` in Stage03.

**Corollary.** If φ has no class terms and Stage04 proves φ, then Stage03 proves φ, because φ* is φ.

## Proof

**Lemma 1.** Stage03 proves `(∃c D(c))`, and `(D(c) → (D(d) → (c = d)))`.
*Proof.* The first is comprehension, with another name for the bound variable in "x is a set". For the second: c and d have
the same elements. ∎

**Lemma 2.** Let t be a class term that is free for x in φ, D the formula of t, and c a new variable. From the assumption `D(c)`,
Stage03 proves `(φ*[c/x] ↔ (φ[t/x])*)`.
*Proof.* Induction on φ. `⊥`, `→` and `∀` are as in the proof of Lemma 2 in `../Stage02/THEOREM.md`: a variable that φ quantifies
above a free x is not free in t, so it is not free in `D(c)`. For an atom, change one argument after the other, each time with the
equivalence for the arguments after it.
- The argument is x. On the left stands `ψ(c)`, on the right `(∃d (D(d) ∧ ψ(d)))`. From left to right, take c for d. From right to left,
  `(d = c)` by Lemma 1, so `ψ(d)` gives `ψ(c)` by the law of Leibniz.
- The argument is a class term `{y | χ}` in which x is free. The induction hypothesis for χ and replacement of equivalent formulas
  change χ. The variable y is not free in t.
- Any other argument stays the same. ∎

The theorem follows by induction over the proof in Stage04.

- The rules and the first three axioms: `*` commutes with `→`, `⊥` and `∀`, and φ* has the same free variables as φ.
- `((∀x φ) → φ[t/x])` for a class term t: assume `D(c)` for a new c. `(∀x φ*)` gives `φ*[c/x]`, and by Lemma 2 `(φ[t/x])*`. The
  variable c is not in the result, so `(∃c D(c))` is enough, which is Lemma 1. For a variable t it is axiom 4.
- The law of class terms for a variable u: from `(∃c (D(c) ∧ (u ∈ c)))` follows "u is a set and φ*[u/x]" by the definition of `D(c)`. The
  other direction uses Lemma 1. For a class term t, first take a new variable u, then put t for u with the rule above. ∎

The proof in Stage03 grows with φ, so class terms are a stage and no derived rule of fixed length.

## What is missing

1. The coded theorem. Terms and formulas are defined together, so there are two new kinds of codes, and "free", FFI and
   substitution must be defined for both.
2. The kernel. It needs one decision: where the class terms are added.
   - *A language of its own* (as `language.ML` now): the kernels of Stage00 to Stage03 stay as they are. But the derived rules
     (`../Stage01/derived.ML`, `../Stage03/equality.ML`) work with the old formulas, so they must be written again or made general.
   - *Class terms in `Language` of Stage00*: everything is written once. But the trusted language of the first stages then
     has a feature that they do not have and must refuse.
3. Names for terms: `∅`, `{a, b}`, `f(x)`. A function that builds the term is enough at first; a symbol in the language needs its
   own theorem.
