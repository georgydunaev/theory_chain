# A defined name without parameters can be added safely

## Two systems

**L.** The logic of Stage00: formulas from `(x ∈ y)`, `⊥`, `→`, `∀`; the axioms and rules in `../Stage01/THEOREM.md`; a class
t of further axioms.

**L⁺.** One more formula N, a name, for a formula δ of L without free variables. No variable is free in N, every
variable is free for every other in N, and `N[y/x]` is N. The axioms of logic and the rules hold for all formulas of L⁺.
Additional axioms: `(N → δ)` and `(δ → N)`. It has a class s of further axioms.

## Translation

φ* is φ with δ for every N. It is a formula of L.

Assumption: if α is in s, then α* is in t. For a scheme such as comprehension this holds, since α* is another instance
of the scheme.

**Theorem.** If L⁺ proves φ, then L proves φ*.

**Corollary.** If φ is a formula of L and L⁺ proves φ, then L proves φ.

## Proof

Three facts, each by induction. In each, the case N uses that δ has no free variables.

- (a) If x is not free in φ, then x is not free in φ*.
- (b) If y is free for x in φ, then y is free for x in φ*. For `(∀k ψ)` in which x is not free, use (a). For N: x is not
  free in δ, so every y is free for x in δ.
- (c) `(φ[y/x])*` is `φ*[y/x]`. For N: x is not free in δ, so `δ[y/x]` is δ.

The theorem follows by induction over the proof of φ in L⁺:

- Axioms 1, 2, 3: * commutes with `→` and `⊥`. Axiom 4 becomes an axiom 4 by (b) and (c), axiom 5 an axiom 5 by (a).
- A further axiom: by the assumption.
- `(N → δ)` and `(δ → N)` both become `(δ → δ)`, because δ* is δ.
- The rules: * commutes with `→` and `∀`. ∎

For the corollary: φ has no N, so φ* is φ. ∎

The condition on δ is needed. If x were free in δ, but not in N, then L⁺ would prove too much: `(N → δ)` gives
`(∀x (N → δ))`, axiom 5 gives `(N → (∀x δ))`, and with `(δ → N)` we get `(δ → (∀x δ))`. So the free variables of δ must be
parameters of the name.

Several names: remove the last one first. On paper this is the same proof, with a language L that has the earlier names,
because they are atoms without free variables. The coded theorem below is only about one name, added to a language
without names.

## The theorem inside Stage00

Everything is in `workshop/definition/`:

- `logic.ML`: the coded definitions. The relations of L are those of `workshop/deduction/logic.ML`; those of L⁺ are made
  from them by a program that adds the clauses for N. Read this file.
- `theorem.ML`: `exists_...`: the classes in the definitions exist. `translation_exists`, `translation_unique`: each
  formula of L⁺ has exactly one translation. `translated_theorem`: the theorem. `nothing_new`: the corollary.
- `examples.ML`: small cases that test the definitions.

The kernel of Stage00 has the two axioms joined with "and": `define ("N", [], δ)`. It also allows parameters; this
theorem says nothing about them.
