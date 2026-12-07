import Mathlib

/-!
# A binomial identity from the ranks of K_0 of parabolic-bundle moduli on P^1

Source: https://arxiv.org/abs/2305.18058, Proposition of Section 3, formula (4) (Anton Fonarev,
"Derived category of moduli of parabolic bundles on P^1")

This is the arithmetic content of the unnumbered Proposition of Section 3 (the equalities
l_g = r_g = g * 4^(g-1)). The last displayed formula (4) of its proof rewrites r_g as
sum_{t=0}^{g-1} C(g+1-t, 2) * C(2g+1, t), and the proof then evaluates this sum as g * 4^(g-1)
(the same identity is the paper's Remark (5)). We formalize exactly this identity, for every
g >= 1. The statement about the ranks of the Grothendieck groups K_0 of derived categories is not
formalized.
-/

namespace OMA.S_arxiv_2305_18058

theorem main : ∀ g : ℕ, 1 ≤ g →
    ∑ t ∈ Finset.range g, (g + 1 - t).choose 2 * (2 * g + 1).choose t = g * 4 ^ (g - 1) := by
  sorry

end OMA.S_arxiv_2305_18058
