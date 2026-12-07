import OMAStatements.S_wpc_log_rank_conjecture

-- Reduction wpc-log-rank-conjecture.R1 of step wpc-log-rank-conjecture
-- Credit: @Oceanswave

/-!
# Canonical Domain, Rank-At-Most-One Rectangle Discharge, and Multiplicative Reduction of Log-Rank

Canonicalizes arbitrary finite domains `X, Y : Type` to `Fin m, Fin n` via `Fintype.equivFin` and
`Matrix.rank_submatrix`, explicitly discharges all Boolean matrices of rank at most `1` via a
depth-`≤ 2` combinatorial-rectangle protocol (proving `M i j = M i₀ j * M i j₀` from
`Module.finrank_le_one_iff`), eliminates the additive constant `+ C`, and discretizes `C : ℕ`.
-/

namespace OMA.R_wpc_log_rank_conjecture_R1

open OMA.S_wpc_log_rank_conjecture

def H1 : Prop :=
  (∃ (k C : ℕ), 1 ≤ C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    2 ≤ (commMatrix f).rank →
    (commComplexity f : ℝ) ≤ (C : ℝ) * Real.logb 2 (commMatrix f).rank ^ k) →
  (∃ (k : ℕ) (C : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool),
    (commComplexity f : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C)

def H2 : Prop :=
  ∃ (k C : ℕ), 1 ≤ C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    2 ≤ (commMatrix f).rank →
    (commComplexity f : ℝ) ≤ (C : ℝ) * Real.logb 2 (commMatrix f).rank ^ k

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_wpc_log_rank_conjecture_R1
