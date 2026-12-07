import Mathlib

/-!
# OEIS A262526: every number beyond a(n) has more representations as a sum of three palindromes

Source: https://oeis.org/A262526
Credit: Sudharsan Rajendiran

Let `r(k)` = A261132(k) be the number of ways to write `k` as `u + v + w` with `0 ≤ u ≤ v ≤ w`
palindromes in base 10 (A002113, which includes `0`). A262526 lists the positions of the latest
occurrences of the increasing minima of `r`; its name states the conjecture that
any number greater than `a(n)` can be represented in more ways by sums of three
base-10 palindromes than `a(n)` itself.

We state this conjecture for each of the 37 listed terms `a(1), ..., a(37)`: for every `k > a(n)`,
`r(k) > r(a(n))`.

Conventions: `IsPal m` means the base-10 digit list of `m` is a palindrome (`0` has the empty
digit list and counts as a palindrome); representations are counted as triples `(u, v, w)` with
`u ≤ v ≤ w`, i.e. as multisets.
-/

namespace OMA.S_oeis_a262526

/-- `m` is a base-10 palindrome (A002113, including `0`). -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

instance : DecidablePred IsPal := fun m => inferInstanceAs (Decidable (_ = _))

/-- A261132(n): the number of triples `u ≤ v ≤ w` of base-10 palindromes with `u + v + w = n`. -/
def r (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      IsPal t.1 ∧ IsPal t.2.1 ∧ IsPal t.2.2).card

/-- The listed terms `a(1), ..., a(37)` of A262526. -/
def aData : List ℕ :=
  [1, 2, 3, 4, 98, 120, 142, 164, 172, 192, 212, 223, 2082, 2102, 2203, 2213, 130282, 130992,
    131392, 131492, 131592, 131742, 131752, 131792, 131902, 132002, 132102, 132192, 132202,
    132482, 132502, 132602, 132662, 132672, 132752, 132782, 132802]

theorem main : ∀ a ∈ aData, ∀ k : ℕ, a < k → r a < r k := by
  sorry

end OMA.S_oeis_a262526
