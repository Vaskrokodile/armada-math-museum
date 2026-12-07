import FormalConjectures.OEIS.«2»
import Mathlib

/-!
# Two-sided asymptotic density reduction for the Kolakoski sequence (A000002)

Splits the open conjecture that the density of 1s in the Kolakoski sequence equals 1/2
into the two one-sided asymptotic bounds (upper density <= 1/2 and lower density >= 1/2).
-/

namespace OMA.R_OeisA2_density_one_R1

/-- Asymptotic upper bound: for every ε > 0, eventually the partial density of 1s is at most 1/2 + ε. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in Filter.atTop,
    ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b ≤ 1 / 2 + ε

/-- Asymptotic lower bound: for every ε > 0, eventually the partial density of 1s is at least 1/2 - ε. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in Filter.atTop,
    1 / 2 - ε ≤ ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b

theorem main : H1 → H2 → type_of% @OeisA2.density_one := by
  intro h1 h2
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (h1 (ε / 2) hε2)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (h2 (ε / 2) hε2)
  refine ⟨max N₁ N₂, fun b hb => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hhi := hN₁ b (le_trans (le_max_left N₁ N₂) hb)
  have hlo := hN₂ b (le_trans (le_max_right N₁ N₂) hb)
  constructor <;> linarith

end OMA.R_OeisA2_density_one_R1
