import OMAStatements.S_oeis_a216714

theorem OMA.solution : type_of% @OMA.S_oeis_a216714.main := by
  intro n hn
  dsimp only [OMA.S_oeis_a216714.a038360, OMA.S_oeis_a216714.a216714]
  rw [show n + 3 - 5 = n - 2 by omega]
