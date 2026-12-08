import OMAStatements.S_mo_149397
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-149397
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>avg=sum/n;max>=t</ACT><EOS>
-/

open OMA.S_mo_149397

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra h
  push_neg at h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, X i < ∑ _i : Fin n, t := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    · intro i _; exact h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have ht' : t * (n : ℝ) ≤ ∑ i : Fin n, X i := (le_div_iff₀ hn_pos).mp ht
  linarith
