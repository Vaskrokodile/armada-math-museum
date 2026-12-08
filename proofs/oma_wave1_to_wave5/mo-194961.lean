import OMAStatements.S_mo_194961
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_comb_25m): <ACT><TOOL=FINITE_CHECK>pts=[(0,0),(0,1)];card=2</ACT><EOS>

open OMA.S_mo_194961

theorem OMA.solution : type_of% @OMA.S_mo_194961.main := by
  let e : {x : Fin 2 → ZMod 2 // x 0 = 0} ≃ ZMod 2 :=
    { toFun := fun x => x.1 1
      invFun := fun y => ⟨![0, y], rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext i
        fin_cases i
        · simpa using hx.symm
        · rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, ZMod.card]
