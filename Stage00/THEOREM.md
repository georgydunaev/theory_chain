# The first theorem: the connectives `⊤`, `¬`, `∧`, `∨` can be added safely

## Two systems

**L.** Formulas: propositional letters, `⊥`, `(φ → ψ)`. Axioms, for all formulas φ, ψ, χ:

1. `(φ → (ψ → φ))`
2. `((φ → (ψ → χ)) → ((φ → ψ) → (φ → χ)))`
3. `(((φ → ⊥) → ⊥) → φ)`

Rule: from φ and `(φ → ψ)` infer ψ.

**L⁺.** Formulas: also `⊤`, `(¬φ)`, `(φ ∧ ψ)`, `(φ ∨ ψ)`. The axioms 1, 2, 3 and the rule hold for all these formulas.
Additional axioms: each formula on the left implies the one on the right, and the other way round.

| | |
|---|---|
| `⊤` | `(⊥ → ⊥)` |
| `(¬φ)` | `(φ → ⊥)` |
| `(φ ∧ ψ)` | `((φ → (ψ → ⊥)) → ⊥)` |
| `(φ ∨ ψ)` | `((φ → ⊥) → ψ)` |

## Translation

φ* is φ with every `⊤`, `¬`, `∧`, `∨` replaced according to the table, also inside its parts. So
`(φ → ψ)*` is `(φ* → ψ*)`, and letters and `⊥` stay as they are. φ* is a formula of L.

**Theorem.** For every formula φ of L⁺: if L⁺ proves φ, then L proves φ*.

**Corollary.** If φ is a formula of L and L⁺ proves φ, then L proves φ.

## Proof

By induction over the proof of φ in L⁺.

- Axioms 1, 2, 3: * commutes with `→` and `⊥`, so the translation is an axiom of the same form.
- An additional axiom: both sides have the same translation, so it becomes `(χ → χ)` for a formula χ of L. L proves
  this: by axiom 2, `((χ → ((χ → χ) → χ)) → ((χ → (χ → χ)) → (χ → χ)))`; both premises are cases of axiom 1.
- The rule: `(φ → ψ)*` is `(φ* → ψ*)`. L proves it and φ*, so it proves ψ*. ∎

For the corollary: φ has nothing to replace, so φ* is φ. ∎

The logic is classical. In intuitionistic logic the formulas in the table for `∧` and `∨` are not equivalent to
"and" and "or"; there `∧` and `∨` cannot be defined from `→` and `⊥`.

## The theorem inside Stage00

Stage00 speaks about sets, not about formulas. Each formula is modelled by a set, its code, and "is a formula", "is
the translation of", "is provable" by classes of codes, the least ones that satisfy the clauses in
`workshop/connectives/logic.ML`. The theorems, in `workshop/connectives/theorem.ML`:

- `exists_...`: these classes exist. Without this the other theorems could be about nothing.
- `translation_exists`, `translation_unique`: each formula has exactly one translation.
- `translated_theorem`: the theorem. `nothing_new`: the corollary.

What the kernel of Stage00 cannot check: that the clauses say what is written above. For that read
`workshop/connectives/logic.ML`; `workshop/connectives/examples.ML` tests it on small formulas.
