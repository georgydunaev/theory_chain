# The first theorem: a language with `=` is translated into one without it

## Syntax

- Variables: x, y, z, ... Terms: variables only.
- Formulas without `=`: `(x ∈ y)`, `⊥`, `(φ → ψ)`, `(∀x φ)`. Formulas with `=`: also `(x = y)`.
- Abbreviations: `(¬φ)` is `(φ → ⊥)`, `(φ ∧ ψ)` is `(¬(φ → (¬ψ)))`, `(φ ↔ ψ)` is `((φ → ψ) ∧ (ψ → φ))`.
- FFI(t, x, φ), "t is free for x in φ": no free occurrence of x in φ is inside a quantifier `(∀t ...)`.
- `φ[t/x]` is φ with t for the free occurrences of x. It is used only if FFI(t, x, φ).

## Logic

Axioms, for all formulas φ, ψ, χ and variables x, t:

1. `(φ → (ψ → φ))`
2. `((φ → (ψ → χ)) → ((φ → ψ) → (φ → χ)))`
3. `((¬(¬φ)) → φ)`
4. `((∀x φ) → φ[t/x])`, if FFI(t, x, φ)
5. `((∀x (φ → ψ)) → (φ → (∀x ψ)))`, if x is not free in φ

Rules: from φ and `(φ → ψ)` infer ψ; from φ infer `(∀x φ)`.

## Theories and translation

- T is a theory in the language without `=`. T⁼ has the language with `=`, axioms of its own, and
  `((x = y) ↔ (∀k ((k ∈ x) ↔ (k ∈ y))))` for all variables x, y, k with k different from x and y.
- Let z be a variable that is not in the language of T⁼. φ* is φ with every `(a = b)` rewritten as
  `(∀z ((z ∈ a) ↔ (z ∈ b)))`. The variables of T are those of T⁼ and z.
- Assumption: if α is an axiom of T⁼ other than the axiom for `=`, then α* is an axiom of T.
  For a scheme such as comprehension this holds, since α* is another instance of the scheme.

**Theorem.** For every formula φ of the language with `=`: if T⁼ proves φ, then T proves φ*.

## Proof

**Lemma 1.** If x is not free in φ, then x is not free in φ*. *Proof.* Induction on φ. In `(a = b)`, x differs from a
and b; it differs from z, because z is new. So x is not free in `(∀z ((z ∈ a) ↔ (z ∈ b)))`.

**Lemma 2.** If FFI(t, x, φ), then FFI(t, x, φ*), and `(φ[t/x])*` is `φ*[t/x]`. *Proof.* Induction on φ.
- `(a = b)`: the only new quantifier is `∀z`, and t is not z. So nothing is captured, and both sides are
  `(∀z ((z ∈ a') ↔ (z ∈ b')))`, where a' and b' are a and b after the substitution.
- `(∀k ψ)`, x not free in it: by Lemma 1, x is not free in its translation, so nothing changes on either side.
- `(∀k ψ)`, x free in it: then k is neither x nor t, and the induction hypothesis for ψ applies.
- The other cases are clear.

**Lemma 3.** T proves `((∀z ((z ∈ a) ↔ (z ∈ b))) ↔ (∀k ((k ∈ a) ↔ (k ∈ b))))`, if z and k differ from each other and from a and b.
*Proof.* Write E for the left side. Axiom 4 gives `(E → ((k ∈ a) ↔ (k ∈ b)))`. Generalise over k; k is not free in E, so
axiom 5 gives `(E → (∀k ((k ∈ a) ↔ (k ∈ b))))`. The other direction is the same, and logic joins them.

**The theorem** is proved by induction over the proof of φ in T⁼.
- Axioms 1, 2, 3 are translated into axioms of the same form, because * commutes with `→` and `⊥`.
- Axiom 4 becomes an axiom 4 by Lemma 2, and axiom 5 an axiom 5 by Lemma 1.
- An axiom of T⁼ other than that for `=` becomes an axiom of T by assumption.
- The axiom for `=` becomes the formula of Lemma 3.
- The rules become the same rules, because * commutes with `→` and `∀`. ∎

**Corollary.** If φ has no `=`, then φ* is φ. So if T⁼ proves φ, then T proves φ.

No axiom of T is used, not even extensionality.

## In BASE

`workshop/first_theorem.ML` has this theorem as a statement about codes. BASE does not speak about variables and
formulas but about sets that model them: "code of a variable", "code of a formula". That the coded relations model the
notions above is not proved; it is checked by reading `workshop/logic.ML` and by `workshop/examples.ML`.

Not proved in BASE yet: the corollary; the theorem for a z that is a variable of T⁼ but not in φ; and `(φ ↔ φ*)` in T⁼.
