import OMAStatements.S_mo_234993
import Mathlib

private lemma cancel_primeIdeal {M : Type} [CommMonoidWithZero M]
    {N : Type} [MonoidWithZero N] [IsCancelMulZero N] [Nontrivial N] (f : M →*₀ N) :
    OMA.S_mo_234993.PrimeIdeal {x | f x = 0} := by
  refine ⟨map_zero f, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq, map_one]
    exact one_ne_zero
  · intro x y
    simp only [Set.mem_setOf_eq, map_mul, mul_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_234993.main := by
  intro M _
  refine ⟨?_, ?_, ?_⟩
  · intro N _ _ _ f
    exact cancel_primeIdeal f
  · intro P
    constructor
    · intro hP
      classical
      let χ : M →*₀ ZMod 2 :=
        { toFun := fun x => if x ∈ P then 0 else 1
          map_zero' := if_pos hP.1
          map_one' := if_neg hP.2.1
          map_mul' := fun x y => by
            by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
            · have hxy : x * y ∈ P := (hP.2.2 x y).2 (Or.inl hx)
              simp [hx, hy, hxy]
            · have hxy : x * y ∈ P := (hP.2.2 x y).2 (Or.inl hx)
              simp [hx, hy, hxy]
            · have hxy : x * y ∈ P := (hP.2.2 x y).2 (Or.inr hy)
              simp [hx, hy, hxy]
            · have hxy : x * y ∉ P := fun h => by
                rcases (hP.2.2 x y).1 h with h1 | h2
                · exact hx h1
                · exact hy h2
              simp [hx, hy, hxy] }
      refine ⟨χ, fun x => ?_⟩
      change (if x ∈ P then (0 : ZMod 2) else 1) = 0 ↔ x ∈ P
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    · rintro ⟨χ, hχ⟩
      have hpi := cancel_primeIdeal χ
      have hset : {x : M | χ x = 0} = P := Set.ext hχ
      rwa [hset] at hpi
  · refine ⟨{p : ZMod 2 × ZMod 2 | p.1 = 0}, ?_, (1, 0), (1, 0), (1, 1), ?_⟩
    · refine ⟨rfl, by decide, fun x y => ?_⟩
      simp [Set.mem_setOf_eq, Prod.fst_mul, mul_eq_zero]
    · refine ⟨by decide, by decide, by decide, by decide, by decide⟩
