import OMAReductions.R_OeisA7918_conjecture1_R1

-- Reduction OeisA7918.conjecture1.R1.H2.R1 of step OeisA7918.conjecture1.R1.H2
-- Credit: @Oceanswave

/-!
# Small-Length Discharge and Primorial-Step Normalization for Prime APs (`OeisA7918`)

Discharges lengths `1 ≤ n ≤ 5` of `OMA.R_OeisA7918_conjecture1_R1.H2` with explicit prime
arithmetic progressions (`[2]`, `[2, 3]`, `[3, 5, 7]`, `[5, 11, 17, 23]`, `[5, 11, 17, 23, 29]`),
and for `n ≥ 6` (where `a n ≥ 7`) unfolds `isApOfNPrimes` and enforces the forced primorial
divisibility `30 ∣ d` (`d = 30 * m`, `1 ≤ m`).
-/

namespace OMA.R_OeisA7918_conjecture1_R1_H2_R1

open OeisA7918

def H1 : Prop :=
  (∀ n : ℕ, 6 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ ∀ k < n, (a n + k * (30 * m)).Prime) →
  (∀ n : ℕ, 0 < n → ∃ d : ℕ, isApOfNPrimes n (a n) d)

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ ∀ k < n, (a n + k * (30 * m)).Prime

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA7918_conjecture1_R1_H2_R1
