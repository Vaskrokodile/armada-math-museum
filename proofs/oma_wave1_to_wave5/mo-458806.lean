import OMAStatements.S_mo_458806
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_comb_25m): <ACT><TOOL=MOD_OBSTRUCT>unit={1,-1};zero_p=2;minfac=1</ACT><EOS>

open OMA.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    have hna : z.natAbs = 1 := by
      by_contra h1
      have hp : Nat.Prime z.natAbs.minFac := Nat.minFac_prime h1
      have hdvd : z.natAbs.minFac ∣ z.natAbs := Nat.minFac_dvd z.natAbs
      exact h z.natAbs.minFac hp (Int.ofNat_dvd_left.mpr hdvd)
    simpa using Int.natAbs_eq_iff.mp hna
  · rintro (rfl | rfl) p hp hdvd
    · exact hp.not_dvd_one (Int.ofNat_dvd_left.mp hdvd)
    · exact hp.not_dvd_one (by simpa using Int.ofNat_dvd_left.mp hdvd)
