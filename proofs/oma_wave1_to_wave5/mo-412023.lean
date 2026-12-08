import OMAStatements.S_mo_412023
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_comb_25m): <ACT><TOOL=GROUP_SEMI>comm=1;k>=1;series={1}</ACT><EOS>

open OMA.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  cases k with
  | zero => omega
  | succ m =>
    have hbot : derivedSeries G (m + 1) = ⊥ := by
      rw [derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_bot, commutatorElement_def, mul_comm a b]
      group
    rw [hbot, Subgroup.mem_bot]
