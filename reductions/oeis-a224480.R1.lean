import OMAStatements.S_oeis_a224480

-- Reduction oeis-a224480.R1 of oeis-a224480.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b18.gp, PARI/GP polisirreducible over F_q): a prime q ≤ (n+4)(n+5)+1 with P n irreducible mod q exists for 1 ≤ n ≤ 300 (max q 8233).
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a224480_R1

open OMA.S_oeis_a224480

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((P n).map (Int.castRingHom (ZMod q)))

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((P n).map (Int.castRingHom (ZMod q)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224480.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a224480_R1
