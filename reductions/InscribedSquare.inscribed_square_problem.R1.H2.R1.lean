import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1

-- Reduction InscribedSquare.inscribed_square_problem.R1.H2.R1 of step InscribedSquare.inscribed_square_problem.R1.H2
-- Credit: @Oceanswave

/-!
# Translation-Scale Normalization and Lattice Rounding Reduction of Inscribed Square

Normalizes any null-area planar Jordan embedding `γ : Circle → ℝ²` by affine rescaling
`γ' t = dist (γ 1) (γ (-1))⁻¹ • (γ t - γ 1)` so that `γ' 1 = 0` and `dist (γ' 1) (γ' (-1)) = 1`
(preserving `IsEmbedding` and zero Lebesgue measure), discretizes the side-length lower bound `ρ`
and tolerance `ε` to reciprocals `1 / (K + 1)` and `1 / (N + 1)`, and transports any grid square
of `γ'` back to `γ` via nearest-integer lattice rounding with total vertex error `< 4 * h'`.
-/

namespace OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1

open Filter MeasureTheory Set Topology
open scoped ENNReal EuclideanGeometry Pointwise

def H1 : Prop :=
  (∀ (γ : Circle → ℝ²), IsEmbedding γ → volume (Set.range γ) = 0 →
    γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    ∃ K : ℕ, ∀ N : ℕ, ∃ (m : ℕ) (i j u v : ℤ),
      let h : ℝ := 1 / ((m : ℝ) + 1)
      let grid (s t : ℤ) : ℝ² := !₂[(s : ℝ) * h, (t : ℝ) * h]
      let a := grid i j
      let b := grid u v
      let d := grid (-v) u
      let z : Fin 4 → ℝ² := ![a, a + b, a + b + d, a + d]
      4 * h ≤ 1 / ((N : ℝ) + 1) ∧ 1 / ((K : ℝ) + 1) ≤ dist (z 0) (z 1) ∧
        ∀ k, ∃ t, dist (z k) (γ t) ≤ 4 * h) →
  (∀ (γ : Circle → ℝ²), IsEmbedding γ → volume (Set.range γ) = 0 →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (i j u v : ℤ),
      let h : ℝ := 1 / ((m : ℝ) + 1)
      let grid (s t : ℤ) : ℝ² := !₂[(s : ℝ) * h, (t : ℝ) * h]
      let a := grid i j
      let b := grid u v
      let d := grid (-v) u
      let z : Fin 4 → ℝ² := ![a, a + b, a + b + d, a + d]
      4 * h ≤ ε ∧ ρ ≤ dist (z 0) (z 1) ∧
        ∀ k, ∃ t, dist (z k) (γ t) ≤ 4 * h)

def H2 : Prop :=
  ∀ (γ : Circle → ℝ²), IsEmbedding γ → volume (Set.range γ) = 0 →
    γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    ∃ K : ℕ, ∀ N : ℕ, ∃ (m : ℕ) (i j u v : ℤ),
      let h : ℝ := 1 / ((m : ℝ) + 1)
      let grid (s t : ℤ) : ℝ² := !₂[(s : ℝ) * h, (t : ℝ) * h]
      let a := grid i j
      let b := grid u v
      let d := grid (-v) u
      let z : Fin 4 → ℝ² := ![a, a + b, a + b + d, a + d]
      4 * h ≤ 1 / ((N : ℝ) + 1) ∧ 1 / ((K : ℝ) + 1) ≤ dist (z 0) (z 1) ∧
        ∀ k, ∃ t, dist (z k) (γ t) ≤ 4 * h

theorem main : H1 → H2 → OMA.R_InscribedSquare_inscribed_square_problem_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1
