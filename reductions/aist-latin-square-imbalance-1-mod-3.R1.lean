import OMAStatements.S_aist_latin_square_imbalance_1_mod_3

-- Credit: @carterleffen

/-!
# Reduction R1 for `aist-latin-square-imbalance-1-mod-3`

Splits `OMA.S_aist_latin_square_imbalance_1_mod_3.main` (which asserts that for every
`n ≡ 1 (mod 3)` the minimum imbalance of an order-`n` Latin square is `4n(n-1)/9`) into its two
exact `IsLeast` components:

* `H1`: Universal lower bound (Theorem 3 of Xia, Gomes, Selman, Szeider, arXiv:2603.08322):
  every Latin square of order `n ≡ 1 (mod 3)` has imbalance at least `4n(n-1)/9`.
* `H2`: Existence / attainment (open conjecture): for every `n ≡ 1 (mod 3)` there exists a Latin
  square of order `n` with imbalance equal to `4n(n-1)/9`.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1

open OMA.S_aist_latin_square_imbalance_1_mod_3

/-- Lower bound (Theorem 3 of arXiv:2603.08322): every Latin square of order `n ≡ 1 (mod 3)`
has imbalance at least `4n(n-1)/9`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → ∀ L : Fin n → Fin n → Fin n,
    IsLatin L → (4 * n * (n - 1) / 9 : ℚ) ≤ imbalance L

/-- Existence (open conjecture): for every `n ≡ 1 (mod 3)` there exists a Latin square of order
`n` attaining imbalance `4n(n-1)/9`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → ∃ L : Fin n → Fin n → Fin n,
    IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_aist_latin_square_imbalance_1_mod_3.main := by
  intro h1 h2 n hn
  refine ⟨h2 n hn, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  exact h1 n hn L hL

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1
