# Stage03: equal classes can be exchanged safely

## Two systems

**Stage02** proves statements `Γ ⊢ φ`; its rules are in `../Stage02/THEOREM.md`.

`(x = y)` is no symbol of the language. It stands for the formula `(∀k ((k ∈ x) ↔ (k ∈ y)))`, "x and y have the same
elements", where k is neither x nor y.

**Stage03** has the rules of Stage02 and one more axiom scheme, the law of Leibniz:

- `Γ ⊢ ((x = y) → (φ → φ'))`, if φ' comes from φ by exchanging x for y.

"φ' comes from φ by exchanging x for y" means that one of these holds:

1. φ' is φ.
2. φ is `(x ∈ z)` and φ' is `(y ∈ z)`; or φ is `(z ∈ x)` and φ' is `(z ∈ y)`; or φ is `(x ∈ x)` and φ' is `(y ∈ y)`.
3. φ is `(ψ → χ)`, φ' is `(ψ' → χ')`, and ψ' and χ' come from ψ and χ in this way.
4. φ is `(∀k ψ)`, φ' is `(∀k ψ')`, k is neither x nor y, and ψ' comes from ψ in this way.

So some free occurrences of x are replaced, not necessarily all.

The condition on k in clause 4 is needed. Without it, `((x = y) → ((∀y (y ∈ x)) → (∀y (y ∈ y))))` would be an axiom: the new
y is captured. And in `(∀x (x ∈ z))` the variable x is not the x of `(x = y)`.

One direction is enough: for `(φ' → φ)` use `(y = x)`.

## The theorem

Assumption: for all variables x, y, z and k, where k is neither x nor y, Stage01 proves

    (E)  ((x = y) → ((x ∈ z) → (y ∈ z)))

without assumptions. This is the axiom of extensionality with other names of variables.

**Theorem.** If `Γ ⊢ φ` in Stage03, then `Γ ⊢ φ` in Stage02.

**Corollary.** If Stage03 proves φ without assumptions, then Stage00 proves φ.

## Proof

Everything in the three lemmas is proved in Stage01 from the one assumption `(x = y)`.

**Lemma 1.** `((z ∈ x) → (z ∈ y))` and `((z ∈ y) → (z ∈ x))`, for every variable z.
*Proof.* z is free for k in the formula `((k ∈ x) ↔ (k ∈ y))`, which has no quantifier. So axiom 4 gives
`((z ∈ x) ↔ (z ∈ y))`. ∎

**Lemma 2.** `((x ∈ z) → (y ∈ z))` and `((y ∈ z) → (x ∈ z))`, for every variable z.
*Proof.* The first is (E). Lemma 1 for k gives `((k ∈ y) ↔ (k ∈ x))`. The variable k is not free in `(x = y)`, so
`(y = x)` follows. Now use (E) for y and x. ∎

**Lemma 3.** If φ' comes from φ by exchanging x for y, then `(φ → φ')` and `(φ' → φ)`.
*Proof.* Induction over the four clauses, both directions together.
1. `(φ → φ)` is provable.
2. The first case is Lemma 2, the second Lemma 1. From `(x ∈ x)` to `(y ∈ x)` by Lemma 2, and to `(y ∈ y)` by Lemma 1;
   back in the other order.
3. and 4. As in the proof of Lemma 2 in `../Stage02/THEOREM.md`. For 4: k is not free in the assumption `(x = y)`, because
   it is neither x nor y. ∎

The theorem follows by induction over the proof in Stage03. For the new axiom: Lemma 3 gives `(x = y) ⊢ (φ → φ')`, so
`⊢ ((x = y) → (φ → φ'))`, and more assumptions do no harm. Every other rule is a rule of Stage02. The corollary follows
with the corollary for Stage02. ∎

The proof in Stage02 grows with φ, so this is no derived rule of fixed length.

## The theorem inside Stage00

Everything is in `../Stage00/workshop/equality/`. The logics of Stage01 and Stage02 are those of
`../Stage00/workshop/deduction/logic.ML` and `../Stage00/workshop/replacement/logic.ML`.

- `logic.ML`: the two new coded definitions, `Le` (the four clauses) and `Sl` (provable in Stage03), and the assumption (E),
  `extensional`. Read this file: no kernel can check that it says what this page says.
- `theorem.ML`: `exists_...`: the classes in the definitions exist. `equal_variables`: Lemma 3. `stage03_to_stage02`: the
  theorem. The corollary is this theorem for the empty list, followed by `stage02_to_stage00` of
  `../Stage00/workshop/replacement/`; it has no coded proof of its own.
- `examples.ML`: small cases that test the definitions.

Not coded: that (E) follows from the one axiom of extensionality in the kernel, for all variables. The program
`to_stage02.ML` proves (E) for the given variables each time: it first uses the axiom for new variables, so that nothing
is captured, and then puts x, y, z for them.

## Defined names

The coded logic has no defined names, and the new axiom changes nothing inside them: from `d(x)` to `d(y)` the kernel
refuses the exchange. `equality.ML` proves such steps, from the definition of d. It also has the symbol `=` itself,
`define ("=", [x, y], (x = y))`, with the rules: `(x = x)`; from `(x = y)` infer `(y = x)`; from `(x = y)` and `(y = z)` infer
`(x = z)`; from `(x = y)` and φ infer φ'. This file need not be trusted.
