import Mathlib

/-!
# OEIS A195901: integers n > 1 with A141822(n) = 5 (Zaremba's conjecture)

Source: https://oeis.org/A195901
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

For `n ≥ 2`, A141822(n) is the minimum, over `k < n` with `gcd(k, n) = 1`, of the maximum partial
quotient in the continued fraction `[0; c1, c2, ..., cm]` of `k/n`. A195901 lists the `n > 1`
with A141822(n) = 5 (data: 6, 54, 150). The entry states: Zaremba conjectured that A141832, A141833, A141823
and A195901 (the `n > 1` with A141822(n) = 2, 3, 4 and 5 respectively) form a partition of the
integers `> 1`, i.e. that `2 ≤ A141822(n) ≤ 5` for every `n ≥ 2`. We state this conjecture.

Conventions (identical to the merged statements of A141822 and A141833): the partial quotients
`c1, ..., cm` of `k/n` are the quotients of the Euclidean algorithm on `(n, k)`, computed by
`quots`; the fuel argument `b` suffices since the second argument strictly decreases at each
step. `zar n` is the `sInf` of the attained maxima (the set is nonempty for `n ≥ 2`, e.g. `k = 1`).
-/

namespace OMA.S_oeis_a195901

/-- Quotients of the Euclidean algorithm on `(a, b)` with fuel `f`. -/
def quotsAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, a, b => if b = 0 then [] else (a / b) :: quotsAux f b (a % b)

/-- The partial quotients of `b/a` (for `b < a`): the quotients of the Euclidean algorithm. -/
def quots (a b : ℕ) : List ℕ := quotsAux b a b

/-- A141822(n): the minimum over `k` coprime to `n`, `1 ≤ k < n`, of the largest partial quotient
of `k/n`. -/
noncomputable def zar (n : ℕ) : ℕ :=
  sInf {v | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 = v}

/-- Zaremba's conjecture as quoted in A195901: `2 ≤ A141822(n) ≤ 5` for every `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 2 ≤ zar n ∧ zar n ≤ 5 := by
  sorry

end OMA.S_oeis_a195901
