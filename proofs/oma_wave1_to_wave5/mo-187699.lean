import OMAStatements.S_mo_187699
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-187699
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=MOD_OBSTRUCT>prime=1;b_in={0,1}</ACT><EOS>
-/

open OMA.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => hp.eq_one_or_self_of_dvd d hd, fun a b => ?_⟩
  constructor
  · intro h
    have hp0 : 0 < p := hp.pos
    rcases b with _ | _ | b
    · left; omega
    · right; omega
    · nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
