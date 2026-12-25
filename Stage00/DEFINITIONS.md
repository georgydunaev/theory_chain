# Defined names can be added safely

First a name without parameters, then all names together, with parameters.

# A defined name without parameters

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

The kernel of Stage00 has the two axioms joined with "and": `define ("N", [], δ)`.

# Defined names with parameters

## Two systems

**L.** As above, with the variables W.

**L⁺.** Its variables are only a part V of W. It has more formulas `d(a, b, ...)`, for names d and variables a, b, ... in V;
which ones are allowed does not matter for the proof (the kernel: the right number of variables). The free variables of
`d(a, b, ...)` are a, b, ...; every variable is free for every other in it; `d(a, b, ...)[y/x]` has y for each x in the list.
Additional axioms, for each definition of a formula α as δ: `(α → δ)` and `(δ → α)`, where α is `d(x, y, ...)` and δ is a
formula of L⁺; it may have other names. L⁺ has a class s of further axioms.

Why V is only a part of W: a proof is finite, so it has only finitely many variables. Let V contain them. Then there are
variables left for the templates.

## Translation

Each name d has one *template*: a list of parameters x, y, ... in V and a formula ε of L. No quantifier in ε has a
variable of V. An *instance* of the template for a, b, ... is ε with a for x, b for y, and so on, all at once.

φ* is φ with the instance of the template for every `d(a, b, ...)`. It is a formula of L.

Assumptions:

1. Each allowed `d(a, b, ...)` has an instance. This holds if the template has as many parameters as the name.
2. For each definition of α as δ, L proves `(α* → δ*)` and `(δ* → α*)`.
3. If φ is in s, then φ* is in t.

How to find templates: take the definitions in their order. If the names in δ have templates, δ* is known; ε is δ* with
other names for the quantified variables, outside V. For the parameters x, y, ... themselves, α* is ε, so assumption 2 says
that a formula may have other names for its bound variables. That is renaming and replacement: `../Stage01/derived.ML`
and `../Stage02/THEOREM.md`. This paragraph is not part of the coded theorem; there assumption 2 is a condition.

**Theorem.** If L⁺ proves φ, then L proves φ*.

**Corollary.** If φ is a formula of L with variables in V, and L⁺ proves φ, then L proves φ.

## Proof

Let ε(a, b, ...) be an instance, and let i and j be in V. Three facts, each by induction on ε:

- (a) If i is not one of a, b, ..., then i is not free in ε(a, b, ...). The variables in ε(a, b, ...) are a, b, ... and
  variables outside V.
- (b) j is free for i in ε(a, b, ...), because no quantifier of ε is `(∀j ...)`.
- (c) ε(a, b, ...)[j/i] is ε(a', b', ...), where a', b', ... are a, b, ... with j for i. No quantifier of ε is `(∀i ...)`, so
  every i in the instance is replaced.

They are the cases `d(a, b, ...)` of the facts (a), (b), (c) in the proof for names without parameters. The other cases
and the induction over the proof of φ are the same. The axioms for a definition are translated into `(α* → δ*)` and
`(δ* → α*)`; use assumption 2. ∎

Without the condition on the quantifiers of ε, (b) fails: let `d(x)` be `(∃y (x ∈ y))`, translated without renaming. In
`((∀x (¬d(x))) → (¬d(y)))` y is free for x, but it is not in `(¬(∃y (x ∈ y)))`.

## The theorem inside Stage00

Everything is in `workshop/definition_parameters/`:

- `logic.ML`: the coded definitions, made as those above. Read this file. The five conditions at its end are what the
  theorem assumes: V is a part of W, each name has one template, and the assumptions 1, 2, 3.
- `theorem.ML`: `exists_...`: the classes in the definitions exist. `value_unique`, `instance_unique`: a template has at
  most one instance for each list. `translation_exists`, `translation_unique`, `translated_theorem`, `nothing_new`: as above.
- `examples.ML`: small cases that test the definitions.

This theorem has all names at once. The first one has only one name, but the same variables in both systems.
