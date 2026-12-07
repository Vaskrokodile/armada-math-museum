import OMAStatements.S_oeis_a262526
import Mathlib

/-!
# A262526: a finite start-up check plus the remaining range

`A262526` claims that every listed term `a` is beaten by every larger `k`:
`r a < r k` for all `k > a`.  We split the statement into three independent
parts:

* `H1`: the finitely many pairs with `a ≤ 4` and `a < k ≤ 12`, a finite
  computation on the explicit definition of `r`;
* `H2`: the terms `a ≤ 4` against every `k > 12`;
* `H3`: the terms `a ≥ 98` against every larger `k`.

`H1` is decided by direct evaluation; `H2` and `H3` are the genuine
arithmetic content of the conjecture (monotonicity of `r` in the large).
-/

open OMA.S_oeis_a262526

namespace OMA.R_oeis_a262526_R1

/-- The finite check: the first four listed terms beat every `k` in `5, ..., 12`. -/
def H1 : Prop := ∀ a ∈ aData, a ≤ 4 → ∀ k : ℕ, a < k → k ≤ 12 → r a < r k

/-- The first four listed terms beat every `k ≥ 13`. -/
def H2 : Prop := ∀ a ∈ aData, a ≤ 4 → ∀ k : ℕ, 12 < k → r a < r k

/-- Every listed term `a ≥ 98` beats every larger `k`. -/
def H3 : Prop := ∀ a ∈ aData, 4 < a → ∀ k : ℕ, a < k → r a < r k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262526.main := by
  intro h1 h2 h3 a ha k hak
  by_cases hsmall : a ≤ 4
  · by_cases hk : k ≤ 12
    · exact h1 a ha hsmall k hak hk
    · exact h2 a ha hsmall k (by omega)
  · exact h3 a ha (by omega) k hak

end OMA.R_oeis_a262526_R1
