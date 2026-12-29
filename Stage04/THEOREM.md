# Stage04: class terms can be added safely

**State:** the kernel is `kernel.ML`, with the language of `language.ML`. The theorem that justifies it is proved inside Stage00
(`../Stage00/workshop/class_terms`), and in Stage04 without BASE (`../SetTheory/nothing_new.ML`). `to_stage03.ML` turns each proof
in Stage04 into a theorem of the kernel of Stage03.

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

## The theorem inside Stage00

The folder `../Stage00/workshop/class_terms` has the coded definitions (`logic.ML`), derived rules of the coded Stage03
(`rules.ML`), the proof (`proof.ML`) and small tests of the definitions (`examples.ML`). The theorems, for coded formulas:

- `translation_exists`: every formula and every term has a translation.
- `stage04_to_stage03`: if `Γ ⊢ φ` in Stage04, then `Γ* ⊢ φ*` in Stage03, for all translations `Γ*` and `φ*`.
- `nothing_new`: if Stage04 proves φ without assumptions and φ has no class terms, then Stage03 proves φ.

Three things differ from the text above. They make the coded proof shorter:

- *The translation treats all atoms alike.* `(s ∈ t)` becomes `(∃a (a is s ∧ (∃b (b is t ∧ (a ∈ b)))))`, also if s or t is a
  variable. "a is x" is `(a = x)`, and "a is `{x | φ}`" is `D(a)`. So φ* is only equivalent to φ if φ has no class terms,
  and `nothing_new` uses this equivalence.
- *The law of class terms is `((x ∈ {x | φ}) ↔ (x is a set and φ))`.* The law for a term t follows with "for all x" and the first rule
  of Stage04.
- *New variables:* four fixed variables of Stage03, which no formula of Stage04 has.

The theorems have these conditions about the codes, besides those of the coded Stage03. The kernel of Stage04 must satisfy them:

- The variables of Stage04 are variables of Stage03, and at least four variables of Stage03 are not among them.
- No variable is the code of a class term.
- Stage01 proves `(∃c D(c))` for every formula: this is the scheme of comprehension.

## The kernel

`kernel.ML` has the rules of the coded Stage04, with these differences:

- Assumptions are a list without repetitions, as in Stage01. The first two axioms and the axiom for `∀` and `→` follow from
  `discharge` and `generalisation`, so they are no rules of their own.
- It refuses every variable that begins with `#`. So these variables of Stage03 are not in Stage04, as the theorem needs.
- It takes only theorems of Stage03 without assumptions.
- *Defined names:* the coded logic has none, as in the stages before. The kernel allows class terms as their parameters. The next
  section removes the names from a proof first.

The language is a decision that can still be changed: Stage04 has *a language of its own*, so the kernels of Stage00 to Stage03
stay as they are, and the first stages refuse class terms. The price: derived rules
are written again for Stage04. The other way was class terms in
`Language` of Stage00: everything is written once, but the first stages have a feature that they must refuse.

## Defined names

`(s = t)` and other defined names may have class terms as parameters. For a formula φ let φ° be φ without names: each
`d(t₁, ..., tₙ)` becomes the template of d with `t₁°, ..., tₙ°` for its parameters. The template is the definition of d, itself
without names, with new bound variables that no formula of the user has. Conditions of class terms are changed in the same way.

**Theorem.** If `Γ ⊢ φ` in Stage04 with names, then `Γ° ⊢ φ°` in Stage04 without names.

*Proof.* Induction over the proof.
- `°` commutes with `⊥`, `→`, `∀` and class terms, and φ° has the free variables of φ, except those of parameters that a definition
  does not use. So each rule, `¬¬φ → φ` and the law of class terms become the same step.
- `((∀x φ) → φ[t/x])`: t° is free for x in φ°, because the bound variables of templates are not in t°. And `(φ[t/x])°` is `φ°[t°/x]`. In
  an atom both put `tᵢ°[t°/x]` for the i-th parameter.
- A theorem of Stage03 with names: the same argument for the stages before; see `../Stage00/DEFINITIONS.md`. A definition
  `(∀x₁...∀xₙ (d(x₁, ..., xₙ) ↔ φ))` becomes an equivalence of two formulas that differ only in the names of bound variables. ∎

If φ has no names, φ° is φ. So with `nothing_new` above: a formula without names and class terms that Stage04 proves is a theorem of
Stage03 already, even if the proof uses `=` between class terms.

`without_names.ML` is this proof as a program. After it, `to_stage03.ML` removes the class terms; the tests do both steps.
*This theorem is proved on paper and not inside Stage00*, as for the names of Stage00.

## Replacement and equality

`equality.ML` has the rules for `=` between terms, and replacement: from theorems `(s = t)` and `(φ ↔ ψ)` it proves
`(χ ↔ χ')`, where χ' is χ with some of these terms and formulas replaced, also inside class terms. They are derived rules, so
nothing new must be trusted, and Stage04 needs no further theorem:

- For an atom, the law of Leibniz is proved in Stage03 for new variables, and then terms are put for these variables.
- `{x | φ} = {x | ψ}` follows from `(∀x (φ ↔ ψ))` by the law of class terms, since both classes have the same elements.
- A premise used inside `∀x` or `{x | ...}` must not have x free in its assumptions. The kernel checks this at each generalisation.

Bound variables may have other names in χ'. `put` is the rule for `∀` without a condition on names: it gives new names to bound
variables where this is necessary.

## Names for terms

`named_terms.ML` has `∅`, `{s, t}`, `{t}`, `(s, t)`, `∪`, `∩`, `\`, "the only y with φ" and `f(t)`. They are functions that build a
class term, and no symbols of the language, so they need no theorem. "The only y with φ" is `{z | ∃y (φ ∧ (z ∈ y))}`. If exactly one
class c has φ, this term is equal to c (`the_only`). `f(t)` is the only y with `((t, y) ∈ f)`.

## What is missing

1. Symbols of the language for terms, with parameters. They would make formulas shorter, and need their own theorem.
2. The theorem about defined names inside Stage00.
