import OMAStatements.S_mo_83550
import Mathlib

/-!
# Reduction of MathOverflow 83550 (`n² |sin n|` tends to infinity)

`|sin n|` is comparable to the distance from `n` to the nearest multiple of `π`, so the limit
is a statement about how well `π` is approximated by rationals `n / m`:

* `H1`, the bridge: if for every `C` the bound `C ≤ n² |n - m π|` holds for all large `n` and
  all integers `m`, then `n² |sin n|` tends to infinity. This uses `|sin x| ≥ (2 / π) |x - m π|`
  for the nearest multiple `m π` of `π`.
* `H2`, the Diophantine core: for every `C`, `n² |n - m π| ≥ C` for all large `n` and all
  integers `m`, that is, `|π - n / m|` is eventually larger than every multiple of `1 / n³`.
  This is the open part (it would give irrationality measure at most 3 for `π`).
-/

-- Credit: @01-1

namespace OMA.R_mo_83550_R1

/-- Bridge: the Diophantine lower bound gives the limit of `n² |sin n|`. -/
def H1 : Prop :=
  (∀ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℤ,
      C ≤ (n : ℝ) ^ 2 * |(n : ℝ) - m * Real.pi|) →
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop

/-- Diophantine core: `n² |n - m π|` is eventually above every bound, uniformly in `m`. -/
def H2 : Prop :=
  ∀ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℤ,
    C ≤ (n : ℝ) ^ 2 * |(n : ℝ) - m * Real.pi|

theorem main : H1 → H2 → type_of% @OMA.S_mo_83550.main := fun h1 h2 => h1 h2

end OMA.R_mo_83550_R1
