import OMAReductions.R_oeis_a347228_R1

/-!
For A347228, a parity certificate can detect nonzero inverse coefficients
without evaluating the integer inverse. The proposed support consists of the
squares of odd squarefree integers and their doubles. On powerful indices
only the first family can occur. The certificate identity and the remaining
integer nonvanishing problem are separate obligations.

Arithmetic route to H1: σ(n) is odd exactly when the odd part of n is a
square, by the geometric sums at prime powers. Whenever σ(n) is even,
n has an odd prime factor p, so p+1 makes ψ(n) even as well. Thus their
gcd has precisely the same parity as σ(n). Its parity is multiplicative:
at 2 the local generating series is 1/(1-X), and at each odd prime it is
1/(1-X²). Inverting those series over F₂ gives 1+X and 1+X² respectively.
This yields the stated support without assuming that the integer gcd
function is multiplicative.

Source: https://oeis.org/A347228
-/

namespace OMA.R_oeis_a347228_R1_H2_R1
open OMA.S_oeis_a347228

/-- A parity identity on explicit coefficients, with no unknown inverse. -/
def H1 : Prop :=
  let m : ℕ → ZMod 2 := fun n => if ∃ s ∈ Finset.range (n+1),
    s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p^2 ∣ s) ∧ (n = s^2 ∨ n = 2*s^2) then 1 else 0
  ∀ d : ℕ, 1 < d →
    -(∑ b ∈ d.properDivisors, (a344695 (d/b) : ZMod 2) * m b) = m d

/-- Only indices outside the explicit parity support need an integer argument. -/
def H2 : Prop :=
  let m : ℕ → ZMod 2 := fun n => if ∃ s ∈ Finset.range (n+1),
    s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p^2 ∣ s) ∧ (n = s^2 ∨ n = 2*s^2) then 1 else 0
  let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
    (fun _ prev d => if d = 1 then 1 else
      -(∑ b ∈ d.properDivisors, (a344695 (d/b) : ℤ) * prev b))
  ∀ n : ℕ, 1 ≤ n → 3 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) → m n = 0 →
    v (Nat.log 2 n) n ≠ 0

/-- Transfer a certificate in any ring to the finite proper-divisor inverse
as soon as its depth reaches the binary logarithm of the index. -/
theorem transfer_certificate {R : Type*} [Ring R] (f : ℕ → ℤ) (m : ℕ → R) (h1 : m 1 = 1)
    (h : ∀ d : ℕ, 1 < d →
      -(∑ b ∈ d.properDivisors, (f (d/b) : R) * m b) = m d) :
    let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
      (fun _ prev d => if d = 1 then 1 else
        -(∑ b ∈ d.properDivisors, f (d/b) * prev b))
    ∀ k d : ℕ, 0 < d → d < 2^(k+1) → (Int.cast (v k d) : R) = m d := by
  let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
    (fun _ prev d => if d = 1 then 1 else
      -(∑ b ∈ d.properDivisors, f (d/b) * prev b))
  change ∀ k d : ℕ, 0 < d → d < 2^(k+1) → (Int.cast (v k d) : R) = m d
  intro k
  induction k with
  | zero =>
    intro d hd hb
    have : d = 1 := by norm_num at hb; omega
    subst d
    simp [v, h1]
  | succ k ih =>
    intro d hd hbound
    by_cases hone : d = 1
    · subst d; simp [v, h1]
    change (Int.cast (if d = 1 then 1 else -(∑ b ∈ d.properDivisors,
      f (d/b) * v k b) : ℤ) : R) = m d
    rw [if_neg hone, Int.cast_neg, Int.cast_sum, ← h d (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hbpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr
      ⟨(Nat.mem_properDivisors.mp hb).1, hd.ne'⟩)
    obtain ⟨c,hc⟩ := (Nat.mem_properDivisors.mp hb).1
    have hlt := (Nat.mem_properDivisors.mp hb).2
    have hc2 : 2 ≤ c := by by_contra! hsmall; interval_cases c <;> simp_all
    have hle : 2*b ≤ d := by nlinarith
    rw [pow_succ 2 (k+1)] at hbound
    rw [Int.cast_mul, ih b hbpos (by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a347228_R1.H2 := by
  intro hpar hrest n hn hcard hp
  let m : ℕ → ZMod 2 := fun n => if ∃ s ∈ Finset.range (n+1),
    s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p^2 ∣ s) ∧ (n = s^2 ∨ n = 2*s^2) then 1 else 0
  let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
    (fun _ prev d => if d = 1 then 1 else
      -(∑ b ∈ d.properDivisors, (a344695 (d/b) : ℤ) * prev b))
  change v (Nat.log 2 n) n ≠ 0
  by_cases hm : m n = 0
  · exact hrest n hn hcard hp hm
  have hbase : m 1 = 1 := by decide +kernel
  have h := transfer_certificate (fun m => (a344695 m : ℤ)) m hbase
    (by simpa [H1, m] using hpar) (Nat.log 2 n) n hn (Nat.lt_pow_succ_log_self (by decide) n)
  intro hz
  change (Int.cast (v (Nat.log 2 n) n) : ZMod 2) = m n at h
  rw [hz, Int.cast_zero] at h
  exact hm h.symm

end OMA.R_oeis_a347228_R1_H2_R1
