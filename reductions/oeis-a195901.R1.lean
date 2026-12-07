import OMAStatements.S_oeis_a195901

-- Reduction oeis-a195901.R1 of OEIS A195901: integers n > 1 with A141822(n) = 5 (Zaremba's conjecture)
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Zaremba's conjecture in A195901: the lower bound proved, the upper bound split by size

For `1 ≤ k < n` write `M(n, k)` for the largest partial quotient of `k / n`, that is
`(quots n k).foldr max 0`; `zar n` is the infimum of `M(n, k)` over `k` coprime to `n`.

* `H1`: for `2 ≤ n ≤ 150` there is `k` coprime to `n`, `1 ≤ k < n`, with `M(n, k) ≤ 5`
  (a finite, decidable range; `quots` is computable).
* `H2`: the same for every `n > 150` (the open rest).

The reduction proves the rest:
* the lower bound `2 ≤ zar n`, with no hypothesis: the last quotient of the Euclidean algorithm
  on `(a, b)` with `0 < b < a` is at least `2`, because the last division is exact and `b < a`
  (lemma `two_le_foldr`, by induction on the fuel);
* the passage from `zar n = sInf …` to witnesses: the infimum of a nonempty set of naturals is
  attained (giving the lower bound from the lemma) and is at most each member (giving the upper
  bound from the witness of `H1` or `H2`).
-/

namespace OMA.R_oeis_a195901_R1

open OMA.S_oeis_a195901

/-- Zaremba's bound `5` on the finite range `2 ≤ n ≤ 150`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 150 →
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

/-- Zaremba's bound `5` for every `n > 150`. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n →
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

/-- The Euclidean algorithm on `(a, b)` with `0 < b < a` and enough fuel has a quotient `≥ 2`:
the last one. -/
lemma two_le_foldr : ∀ (f a b : ℕ), 0 < b → b < a → b ≤ f →
    2 ≤ (quotsAux f a b).foldr max 0 := by
  intro f
  induction f with
  | zero =>
    intro a b hb _ hf
    omega
  | succ f ih =>
    intro a b hb hab hf
    have hb0 : b ≠ 0 := by omega
    rw [quotsAux, if_neg hb0, List.foldr_cons]
    by_cases hr : a % b = 0
    · have hdvd : b ∣ a := Nat.dvd_of_mod_eq_zero hr
      obtain ⟨c, rfl⟩ := hdvd
      have hc : 2 ≤ c := by
        by_contra hc
        have : c ≤ 1 := by omega
        nlinarith
      have : b * c / b = c := Nat.mul_div_cancel_left c hb
      rw [this]
      exact le_trans hc (le_max_left _ _)
    · have hlt : a % b < b := Nat.mod_lt a hb
      have := ih b (a % b) (Nat.pos_of_ne_zero hr) hlt (by omega)
      exact le_trans this (le_max_right _ _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195901.main := by
  intro h1 h2 n hn
  have hne : {v | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧
      (quots n k).foldr max 0 = v}.Nonempty :=
    ⟨_, 1, le_refl 1, hn, Nat.coprime_one_left n, rfl⟩
  constructor
  · obtain ⟨k, hk1, hk2, _, hk4⟩ := Nat.sInf_mem hne
    unfold zar
    rw [← hk4]
    exact two_le_foldr k n k hk1 hk2 le_rfl
  · have hw : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
      rcases Nat.lt_or_ge 150 n with h | h
      · exact h2 n h
      · exact h1 n hn h
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hw
    exact le_trans (Nat.sInf_le ⟨k, hk1, hk2, hk3, rfl⟩) hk4

end OMA.R_oeis_a195901_R1
