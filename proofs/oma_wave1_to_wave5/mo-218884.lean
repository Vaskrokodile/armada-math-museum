import OMAStatements.S_mo_218884
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: flagship_phys_150m
raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>y=0;seg=[-r,r];len>=2r</OBS><EOS>
-/

open OMA.S_mo_218884

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcov
  have hsub : Set.Icc (-r) r ⊆ ⋃ i : Fin n, Set.Icc (a i) (b i) := by
    intro x hx
    have hx2 : x ^ 2 + (0 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith [hx.1, hx.2]
    rcases hcov x 0 hx2 with ⟨i, h1, h2⟩
    exact Set.mem_iUnion.mpr ⟨i, h1, h2⟩
  have hvol : MeasureTheory.volume (Set.Icc (-r) r) ≤
      ∑ i : Fin n, MeasureTheory.volume (Set.Icc (a i) (b i)) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
  simp only [Real.volume_Icc] at hvol
  have hsum : (∑ i : Fin n, ENNReal.ofReal (b i - a i)) =
      ENNReal.ofReal (∑ i : Fin n, (b i - a i)) :=
    (ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))).symm
  rw [hsum] at hvol
  have hle := (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hab i)))).mp hvol
  linarith
