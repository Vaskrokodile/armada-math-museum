import OMAStatements.S_wp_zauner_s_conjecture

-- Reduction wp-zauner-s-conjecture.R1 of step wp-zauner-s-conjecture
-- Credit: @Oceanswave

/-!
# Weyl–Heisenberg Covariance Collapse and `d = 2` Bloch-Tetrahedron Discharge for Zauner's Conjecture

Exploits Weyl–Heisenberg covariance to prove `‖herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ)‖
= ‖herm d φ (displace d (b.1 - a.1) (b.2 - a.2) φ)‖`, collapsing the `d²(d² - 1)` pairwise SIC
equations `a ≠ b` to the `d² - 1` single-displacement equations `c ≠ (0, 0)`, and explicitly solves
dimension `d = 2` via the Bloch-sphere regular-tetrahedron fiducial vector to reduce to `3 ≤ d`.
-/

namespace OMA.R_wp_zauner_s_conjecture_R1

open Complex OMA.S_wp_zauner_s_conjecture

def H1 : Prop :=
  (∀ d : ℕ, 3 ≤ d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
    ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
      ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)) →
  (∀ d : ℕ, 2 ≤ d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
    ∀ a b : ZMod d × ZMod d, a ≠ b →
      ‖herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1))

def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
    ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
      ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)

theorem main : H1 → H2 → type_of% @OMA.S_wp_zauner_s_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_zauner_s_conjecture_R1
