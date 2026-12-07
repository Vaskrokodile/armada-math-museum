import OMAStatements.S_oeis_a188766
import Mathlib.Data.Nat.Prime.Basic

theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main := by
  intro n
  dsimp only [OMA.S_oeis_a188766.InSeq, OMA.S_oeis_a188766.IsComposite]
  constructor
  · rintro ⟨hn, h1 | ⟨hgt, hnp⟩⟩
    · refine ⟨hn, ?_, ?_⟩
      · omega
      · rw [h1]; exact Nat.not_prime_one
    · exact ⟨hn, by omega, hnp⟩
  · rintro ⟨hn, hne0, hnp⟩
    refine ⟨hn, ?_⟩
    by_cases h1 : OMA.S_oeis_a188766.goldbachCount n = 1
    · exact Or.inl h1
    · exact Or.inr ⟨by omega, hnp⟩
