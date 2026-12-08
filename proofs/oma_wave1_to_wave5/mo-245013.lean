import OMAStatements.S_mo_245013
import Mathlib

open OMA.S_mo_245013

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact hp.2
  · exact ⟨(0, 1), ⟨by norm_num, by norm_num⟩, rfl⟩
  · intro p hp
    refine ⟨(p.1 - 1, p.2), (p.1 + 1, p.2), hp, hp, ?_, by ring, by ring⟩
    intro h
    have hfst := congrArg Prod.fst h
    dsimp at hfst
    linarith
