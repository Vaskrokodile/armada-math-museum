import OMAStatements.S_mo_462321
import Mathlib

/-!
# Reduction of MathOverflow 462321 (the `5n + 1` orbit of 7 diverges)

The orbit of a deterministic map tends to infinity exactly when it never repeats a value: a
repeated value makes the orbit eventually periodic, hence bounded, and a sequence of naturals
with no repeated value leaves every finite set. So divergence splits into

* `H1`, the bridge: if the orbit of 7 never repeats a value, it tends to infinity;
* `H2`, the integer core: the orbit of 7 never repeats a value, that is, 7 is not preperiodic
  for the `5n + 1` map. This is the open part.
-/

-- Credit: @01-1

namespace OMA.R_mo_462321_R1
open OMA.S_mo_462321

/-- Bridge: an orbit of 7 with no repeated value tends to infinity. -/
def H1 : Prop :=
  (∀ i j : ℕ, i < j → f^[i] 7 ≠ f^[j] 7) →
    Filter.Tendsto (fun k : ℕ => f^[k] 7) Filter.atTop Filter.atTop

/-- Integer core: the orbit of 7 under the `5n + 1` map never repeats a value. -/
def H2 : Prop :=
  ∀ i j : ℕ, i < j → f^[i] 7 ≠ f^[j] 7

theorem main : H1 → H2 → type_of% @OMA.S_mo_462321.main := fun h1 h2 => h1 h2

end OMA.R_mo_462321_R1
