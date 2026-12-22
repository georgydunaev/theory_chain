# Stage01: proofs from assumptions can be added safely

## Two systems

**Stage00.** Classical first-order logic with `∈`, `⊥`, `→`, `∀`, and a class t of further axioms. The axioms of logic,
for all formulas φ, ψ, χ and variables x, y:

1. `(φ → (ψ → φ))`
2. `((φ → (ψ → χ)) → ((φ → ψ) → (φ → χ)))`
3. `(((φ → ⊥) → ⊥) → φ)`
4. `((∀x φ) → φ[y/x])`, if y is free for x in φ
5. `((∀x (φ → ψ)) → (φ → (∀x ψ)))`, if x is not free in φ

Rules: from φ and `(φ → ψ)` infer ψ; from φ infer `(∀x φ)`.

**Stage01.** It proves statements `Γ ⊢ φ`, where Γ is a list of formulas, the assumptions.

- `Γ ⊢ φ`, if φ is an axiom of Stage00 or occurs in Γ.
- From `Γ ⊢ φ` and `Γ ⊢ (φ → ψ)` infer `Γ ⊢ ψ`.
- From `Γ ⊢ φ` infer `Γ ⊢ (∀x φ)`, if x is not free in any formula of Γ.
- From `Γ, φ ⊢ ψ` infer `Γ ⊢ (φ → ψ)`.
- From `Γ ⊢ φ` infer `Δ ⊢ φ`, if every formula of Γ occurs in Δ.

The kernel in `kernel.ML` joins the last rule with the others: modus ponens takes premises with different
assumptions and puts the lists together. Each of its steps is one or a few steps of the rules above.

The condition in the third rule concerns only the assumptions of this one proof. It would be wrong to fix one class of
assumptions for a whole proof and to forbid x as soon as it is free in any of them. Then `(∀x ((x ∈ y) → (x ∈ y)))`
would be provable without assumptions, but not from the assumption `(x ∈ z)`.

## The theorem

`(Γ ⇒ φ)` is the formula `(γ₁ → (... → (γₙ → φ)))` for the assumptions γ₁, ..., γₙ of Γ. Without assumptions it is φ.

**Theorem.** If `Γ ⊢ φ` in Stage01, then Stage00 proves `(Γ ⇒ φ)`.

**Corollary.** If Stage01 proves φ without assumptions, then Stage00 proves φ.

## Proof

Five facts about Stage00, each by induction over Γ. The step from Γ to `Γ, γ` uses that `(Γ, γ ⇒ φ)` is
`(Γ ⇒ (γ → φ))`.

- (a) If φ is provable, then `(Γ ⇒ φ)` is. Step: axiom 1 gives `(γ → φ)`.
- (b) If γ occurs in Γ and `(γ → φ)` is provable, then `(Γ ⇒ φ)` is.
- (c) If `(χ → (ψ → φ))` is provable, then `((Γ ⇒ χ) → ((Γ ⇒ ψ) → (Γ ⇒ φ)))` is. Step: with axiom 2 put γ before
  χ, ψ and φ.
- (d) If `((∀x ψ) → φ)` is provable and x is not free in any formula of Γ, then `((∀x (Γ ⇒ ψ)) → (Γ ⇒ φ))` is. Step:
  axiom 5 moves γ out of the quantifier.
- (e) If every formula of Γ occurs in Δ and `(Γ ⇒ φ)` is provable, then `(Δ ⇒ φ)` is. Step: `(Δ ⇒ (γ → φ))` is
  provable by induction, `(Δ ⇒ γ)` by (b), so (c) gives `(Δ ⇒ φ)`.

The theorem follows by induction over the proof of `Γ ⊢ φ`:

- An axiom: (a). An assumption: (b) with `(φ → φ)`.
- Modus ponens: (c) with `((φ → ψ) → (φ → ψ))`.
- Generalisation: `(Γ ⇒ φ)` is provable, so `(∀x (Γ ⇒ φ))` is; then (d) with `((∀x φ) → (∀x φ))`.
- Discharge: `(Γ ⇒ (φ → ψ))` is the formula `(Γ, φ ⇒ ψ)`.
- More assumptions: (e). ∎

## The theorem inside Stage00

Stage00 speaks about sets, not about formulas, so formulas, lists and "provable" are modelled by sets and classes of
codes. Everything is in `../Stage00/workshop/deduction/`:

- `logic.ML`: the coded definitions. Read this file: no kernel can check that it says what this page says.
- `theorem.ML`: `exists_...`: the classes in the definitions exist. `implication_exists`: `(Γ ⇒ φ)` exists for all Γ and φ.
  `stage01_to_stage00`: the theorem. `nothing_new`: the corollary.
  About `φ[y/x]` in axiom 4: `substitution_exists` and `substitution_unique`: it exists and is unique, also where y is
  not free for x. `not_free_unchanged`: if x is not free in φ, then y is free for x in φ, and `φ[y/x]` is φ.
- `examples.ML`: small cases that test the definitions.

The coded logic has no defined names, although the kernels have them. For them the theorem says nothing by itself; but
Stage01 has the same definitions as Stage00, and the proof treats an atom like any other formula.

A first, smaller theorem for propositional logic with one fixed class of assumptions is in
`../Stage00/workshop/deduction_propositional/`.
