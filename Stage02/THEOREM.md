# Stage02: equivalent formulas can be replaced safely

## Two systems

**Stage01** proves statements `Γ ⊢ φ`; its rules are in `../Stage01/THEOREM.md`.

**Stage02** has the same rules and one more:

- From `Γ ⊢ (α → β)` and `Γ ⊢ (β → α)` infer `Γ ⊢ (φ → φ')`, if φ' comes from φ by replacing α with β, for Γ.

"φ' comes from φ by replacing α with β, for Γ" means that one of these holds:

1. φ' is φ.
2. φ is α, and φ' is β.
3. φ is `(ψ → χ)`, φ' is `(ψ' → χ')`, and ψ' and χ' come from ψ and χ in this way.
4. φ is `(∀x ψ)`, φ' is `(∀x ψ')`, x is not free in any formula of Γ, and ψ' comes from ψ in this way.

So some occurrences of α are replaced, not necessarily all. Variables may be captured: α may contain x, and the
occurrence may be inside `(∀x ...)`.

The condition on x in clause 4 is needed. Let Γ consist of `((x ∈ y) → (x ∈ z))` and `((x ∈ z) → (x ∈ y))`. They say
something about one x only, so `((∀x (x ∈ y)) → (∀x (x ∈ z)))` must not follow from them.

One direction is enough: for `(φ' → φ)` exchange α and β.

## The theorem

**Theorem.** If `Γ ⊢ φ` in Stage02, then `Γ ⊢ φ` in Stage01.

**Corollary.** If Stage02 proves φ without assumptions, then Stage00 proves φ.

## Proof

**Lemma 1.** Every variable x is free for x in every formula φ, and `φ[x/x]` is φ. So `((∀x φ) → φ)` is an axiom.
*Proof.* Induction on φ. In `(∀k ψ)`: if k is x, then x is not free in it, and nothing changes. If k is not x, use the
induction hypothesis for ψ. ∎

**Lemma 2.** Let Stage01 prove `Γ ⊢ (α → β)` and `Γ ⊢ (β → α)`. If φ' comes from φ by replacing α with β, for Γ, then
Stage01 proves `Γ ⊢ (φ → φ')` and `Γ ⊢ (φ' → φ)`.
*Proof.* Induction over the four clauses. Both directions are proved together, because clause 3 needs both.
1. `(φ → φ)` is provable.
2. These are the two given statements.
3. From `(ψ' → ψ)` and `(χ → χ')` follows `((ψ → χ) → (ψ' → χ'))`. The other direction is the same.
4. By Lemma 1, `((∀x ψ) → ψ)`, and so `Γ ⊢ ((∀x ψ) → ψ')`. The variable x is not free in Γ, so
   `Γ ⊢ (∀x ((∀x ψ) → ψ'))`. It is not free in `(∀x ψ)`, so axiom 5 gives `Γ ⊢ ((∀x ψ) → (∀x ψ'))`. The other direction
   is the same. ∎

The theorem follows by induction over the proof in Stage02: the new rule is Lemma 2, every other rule is a rule of
Stage01. The corollary follows with the corollary for Stage01. ∎

The proof in Stage01 grows with φ, so this is no derived rule of fixed length.

## The theorem inside Stage00

Everything is in `../Stage00/workshop/replacement/`. The formulas, lists and the logic of Stage01 are those of
`../Stage00/workshop/deduction/logic.ML`.

- `logic.ML`: the two new coded definitions, `Re` (the four clauses) and `Sr` (provable in Stage02). Read this file: no
  kernel can check that it says what this page says.
- `theorem.ML`: `exists_...`: the classes in the definitions exist. `replacement`: Lemma 2. `stage02_to_stage01`: the
  theorem. `stage02_to_stage00`: the corollary.
- `examples.ML`: small cases that test the definitions.

As in Stage01, the coded logic has no defined names. The proof treats an atom like any other formula.
