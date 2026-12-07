import Mathlib

/-!
# A103673: If in binary representation n! contains 5! then 1 else 0.

Source: https://oeis.org/A103673
Credit: @thatoneguy006

The conjecture stated here, from the entry:

  Conjecture: a(n) = 1 for n > 65. - Charles R Greathouse IV, Apr 07 2013

Definitions. 5! = 120 is 1111000 in binary. a(n) = 1 when the binary string of 120 occurs as a
contiguous block in the binary string of n!. Both strings are read from `Nat.digits 2` (least
significant digit first); reversing both strings preserves contiguous occurrences, so this is the
same as the usual reading. With this definition the terms for n = 0..33 are the data of the entry
(a(5) = a(10) = a(12) = 1, ...), and a(65) = 0.
-/

namespace OMA.S_oeis_a103673

/-- A103673(n): `1` if the binary digits of `5! = 120` occur contiguously in those of `n!`. -/
def a (n : ℕ) : ℕ :=
  if (Nat.digits 2 120).IsInfix (Nat.digits 2 n.factorial) then 1 else 0

/-- Greathouse's conjecture: the binary expansion of `n!` contains that of `5!` for all `n > 65`. -/
theorem main : ∀ n : ℕ, 65 < n → a n = 1 := by
  sorry

end OMA.S_oeis_a103673
