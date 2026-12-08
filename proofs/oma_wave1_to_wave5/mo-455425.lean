import OMAStatements.S_mo_455425
import Mathlib

open OMA.S_mo_455425

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · exact ⟨fun x y h => by linarith, fun y => ⟨y - 1, by ring⟩⟩
  · refine ⟨?_, ?_⟩
    · have h101 : StrictMono (fun x : ℝ => x ^ 101) := Odd.strictMono_pow (by decide)
      have h3 : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
      have hg : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) :=
        fun x y hxy => by linarith [h101 hxy, h3 hxy]
      exact hg.injective
    · intro y
      let g : ℝ → ℝ := fun x => x ^ 101 + x ^ 3 + 17
      have hcont : Continuous g := by fun_prop
      let M : ℝ := |y - 17| + 1
      have hM1 : 1 ≤ M := by
        dsimp [M]
        linarith [abs_nonneg (y - 17)]
      have hM0 : 0 ≤ M := by linarith
      have hM101 : 0 ≤ M ^ 101 := pow_nonneg hM0 101
      have hM3 : M ≤ M ^ 3 := by
        have : M * 1 ≤ M * (M * M) := by nlinarith
        linarith
      have hlo : g (-M) ≤ y := by
        have h1 : (-M) ^ 101 = -(M ^ 101) := by
          rw [Odd.neg_pow (by decide)]
        have h2 : (-M) ^ 3 = -(M ^ 3) := by ring
        have hle : -(y - 17) ≤ |y - 17| := neg_le_abs (y - 17)
        dsimp [g, M] at *
        linarith
      have hhi : y ≤ g M := by
        have hle : y - 17 ≤ |y - 17| := le_abs_self (y - 17)
        dsimp [g, M] at *
        linarith
      have hmem : y ∈ Set.Icc (g (-M)) (g M) := ⟨hlo, hhi⟩
      have hsub := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
      rcases hsub with ⟨x, _, hx⟩
      exact ⟨x, hx⟩
