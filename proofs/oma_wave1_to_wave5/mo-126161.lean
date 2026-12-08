import OMAStatements.S_mo_126161
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-126161
- discovered_by_model: flagship_phys_150m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>grid=mxn;half=1;card=mn</ACT><EOS>
-/

open OMA.S_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, ?_, ?_⟩
  · simp
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_Icc] at hz
    rcases hz with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨by omega, by omega, ?_⟩
    nlinarith
