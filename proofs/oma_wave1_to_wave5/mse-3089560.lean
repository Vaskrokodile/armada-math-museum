import OMAStatements.S_mse_3089560
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: flagship_phys_150m
raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>parity=even_odd;bij=1;diff=n-i</ACT><OBS><OK=1><SOLVED=1>
-/

open OMA.S_mse_3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold label
    split_ifs <;> omega
  · intro i j hi hj h
    unfold label at h
    split_ifs at h <;> omega
  · intro v hv
    by_cases h2 : 2 * v ≤ n
    · refine ⟨2 * v, h2, ?_⟩
      unfold label
      split_ifs <;> omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      unfold label
      split_ifs <;> omega
  · intro i hi
    unfold label
    split_ifs <;> omega
