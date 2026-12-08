import OMAStatements.S_mo_380192
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=IDENTITY_CHECK>dvd=j!|k!;z=(k!/;z=(k!/j!)*a^j</ACT><EOS>

open OMA.S_mo_380192

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  refine ⟨((k.factorial / j.factorial : ℕ) : ℤ) * a ^ j, ?_⟩
  have hpos : (j.factorial : ℚ) ≠ 0 := by positivity
  have hdvd : j.factorial ∣ k.factorial := Nat.factorial_dvd_factorial hjk
  have hmul : (k.factorial / j.factorial : ℕ) * j.factorial = k.factorial :=
    Nat.div_mul_cancel hdvd
  have hmul_q : ((k.factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast hmul
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  field_simp [hpos]
  rw [← hmul_q]
  ring
