import OMAStatements.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

-- Reduction wp-can-a-discrete-logarithm-be-computed-in-polynomial-time.R1 of step wp-can-a-discrete-logarithm-be-computed-in-polynomial-time
-- Credit: @Oceanswave

/-!
# Odd-Prime Lucas Criterion and Elementary Congruence Reduction for Discrete Logarithm

Applies three arithmetic simplifications to the polynomial-time discrete logarithm problem in
`(ZMod p)ˣ`:
1. Discharges the even prime `p = 2` unconditionally (the unique generator `g = 1` satisfies
   `1 ^ x = 1` for every output of any machine `f`).
2. Restricts generators and targets to `Odd p`, `2 ≤ g < p`, and `1 ≤ h < p`.
3. Replaces `orderOf (g : ZMod p) = p - 1` by the prime-divisor Lucas criterion
   `∀ q, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p]` and rewrites the target
   congruence via `Nat.ModEq`, eliminating both `ZMod` and `orderOf`.
-/

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

namespace OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

def H1 : Prop :=
  (∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) ∧
    ∀ p g h : ℕ, p.Prime → Odd p → 2 ≤ g → g < p → 1 ≤ h → h < p →
      (∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p]) →
        g ^ ofBits (f (encNat p ++ encNat g ++ encNat h)) ≡ h [MOD p]) →
  (∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) ∧
    ∀ p g h : ℕ, p.Prime → g < p → h < p →
      orderOf (g : ZMod p) = p - 1 → (h : ZMod p) ≠ 0 →
        (g : ZMod p) ^ ofBits (f (encNat p ++ encNat g ++ encNat h)) = (h : ZMod p))

def H2 : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) ∧
    ∀ p g h : ℕ, p.Prime → Odd p → 2 ≤ g → g < p → 1 ≤ h → h < p →
      (∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p]) →
        g ^ ofBits (f (encNat p ++ encNat g ++ encNat h)) ≡ h [MOD p]

theorem main : H1 → H2 → type_of% @OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1
