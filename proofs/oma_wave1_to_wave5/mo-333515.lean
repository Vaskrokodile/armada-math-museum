import OMAStatements.S_mo_333515
import Mathlib

/-!
Translated from Mega-Armada V6+ discovery (Shard 3, idx 11):
- problem_id: mo-333515
- discovered_by_model: spec_grp_25m
- raw_decoded_dsl: <ACT><TOOL=GROUP_SEMI>auto=irred;n=0=>iff</ACT><EOS>
- verified_math_object: {"ring_equiv_irred": true}
-/

open OMA.S_mo_333515

private lemma irred_ringEquiv_map {R : Type} [CommRing R] (φ : R ≃+* R) {y : R}
    (hy : Irreducible y) : Irreducible (φ y) := by
  refine ⟨?_, ?_⟩
  · intro hu
    exact hy.1 (by simpa using hu.map φ.symm.toMonoidHom)
  · intro a b hab
    have h' : y = φ.symm a * φ.symm b := by
      simpa [map_mul] using congrArg φ.symm hab
    rcases hy.2 h' with ha | hb
    · left
      simpa using ha.map φ.toMonoidHom
    · right
      simpa using hb.map φ.toMonoidHom

theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  constructor
  · intro hx n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact irred_ringEquiv_map φ ih
  · intro h
    simpa using h 0
