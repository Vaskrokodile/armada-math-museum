import OMAReductions.R_mo_462321_R1

-- Step mo-462321.R1.H1: hypothesis H1 of reduction mo-462321.R1
-- An injective sequence in ℕ tends to infinity because the preimage of {m | m < B} is finite,
-- hence bounded above by some N₀, so every k ≥ N₀ + 1 satisfies B ≤ f^[k] 7.

theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro h
  have hinj : Function.Injective (fun k : ℕ => OMA.S_mo_462321.f^[k] 7) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (h i j hlt)
    · rfl
    · exact absurd hij.symm (h j i hgt)
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N₀, hN₀⟩ := ((Set.finite_lt_nat B).preimage hinj.injOn).bddAbove
  refine ⟨N₀ + 1, fun k hk => ?_⟩
  by_contra! hlt
  have hmem : k ∈ (fun n : ℕ => OMA.S_mo_462321.f^[n] 7) ⁻¹' {m : ℕ | m < B} := hlt
  have hle : k ≤ N₀ := hN₀ hmem
  omega
