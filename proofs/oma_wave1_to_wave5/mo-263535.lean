import OMAStatements.S_mo_263535
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_comb_25m): <ACT><TOOL=FINITE_CHECK>handshake=3n=2E;even=n</ACT><EOS>

open OMA.S_mo_263535

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ hdeg
  have h := G.sum_degrees_eq_twice_card_edges
  simp [hdeg] at h
  rw [Nat.even_iff]
  omega
