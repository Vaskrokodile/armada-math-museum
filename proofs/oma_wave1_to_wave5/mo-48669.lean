import OMAStatements.S_mo_48669
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=MOD_OBSTRUCT>mod=2;p_odd=>2|f(p);q=2</ACT><EOS>

open OMA.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have h2sub : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      refine ⟨((p - 1) / 2 : ℕ), ?_⟩
      omega
    have hpoly : (p : ℤ) - 1 ∣ f.eval (p : ℤ) - f.eval 1 :=
      Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have h2diff : (2 : ℤ) ∣ f.eval (p : ℤ) - f.eval 1 := dvd_trans h2sub hpoly
    have h2fp : (2 : ℤ) ∣ f.eval (p : ℤ) := by
      have hadd := dvd_add h2diff he
      simpa using hadd
    rw [h] at h2fp
    have h2q : 2 ∣ q := Int.ofNat_dvd.mp h2fp
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
