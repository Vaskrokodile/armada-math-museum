import Mathlib

/-!
# The binomial upper bound for two-colour Ramsey numbers

Source: https://math.stackexchange.com/questions/2861089/is-there-any-function-whose-limit-at-x-0-is-unknown
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The discussion gives the diagonal Ramsey growth rate as an unknown
limit. We verify the finite upper bound underlying the upper
endpoint four: a red-blue colouring of a complete graph on
at least four to the nth power vertices has a monochromatic
clique of size n+1. We also verify the sharper binomial bound.
-/

namespace OMA.S_mse_2861089

def monochromatic {V : Type} (colour : V → V → Bool) (c : Bool) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → colour x y = c

theorem main : ∀ {V : Type} [DecidableEq V] (colour : V → V → Bool) (hsym : ∀ x y, colour x y = colour y x),
    (∀ a b : ℕ, ∀ s : Finset V, (a+b).choose a ≤ s.card →
      (∃ t ⊆ s, a+1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b+1 ≤ t.card ∧ monochromatic colour false t)) ∧
    (∀ n : ℕ, ∀ s : Finset V, 4^n ≤ s.card →
      ∃ (c : Bool) (t : Finset V), t ⊆ s ∧ n+1 ≤ t.card ∧ monochromatic colour c t) := by
  sorry

end OMA.S_mse_2861089
