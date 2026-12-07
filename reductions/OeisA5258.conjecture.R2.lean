import FormalConjectures.OEIS.«5258»

/-! Reduce Apéry irreducibility to a factor-degree bound at primes above n
and the exclusion of low-degree factors. -/

namespace OMA.R_OeisA5258_conjecture_R2

open Polynomial OeisA5258

/-- A prime occurring once in the leading coefficient can lower the degree of
at most one of two integral factors. Gauss's lemma transfers the bound to ℚ. -/
def H1 : Prop :=
  ∀ (p d : ℕ) (f : ℤ[X]), p.Prime → f.coeff 0 = 1 →
    (p : ℤ) ∣ f.leadingCoeff → ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff →
    (∀ k : ℕ, d < k → (p : ℤ) ∣ f.coeff k) →
    ¬ Irreducible (f.map (Int.castRingHom ℚ)) →
    ∃ g : ℚ[X], g ∣ f.map (Int.castRingHom ℚ) ∧ 0 < g.natDegree ∧ g.natDegree ≤ d

/-- Exclude only small positive factor degrees, using a prime just above n. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n ∧
    ∀ g : ℚ[X], g ∣ aperyPoly n → 0 < g.natDegree → p - n - 1 < g.natDegree

theorem coeff_apery_int (n k : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      C (((n.choose i ^ 2 * (n + i).choose i : ℕ) : ℤ)) * X ^ i : ℤ[X]).coeff k =
      if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ) else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- When n < p ≤ 2n, the prime occurs once at the top and divides all
coefficients of degree at least p − n. -/
theorem central_choose_divisibility {n p : ℕ} (hp : p.Prime) (hnp : n < p)
    (hpn : p ≤ 2 * n) : p ∣ (n + n).choose n ∧ ¬p ^ 2 ∣ (n + n).choose n := by
  have hp2 := hp.two_le
  have hlt : n + n < p ^ 2 := by nlinarith
  have hchoose : (n + n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  refine ⟨hp.dvd_choose_add hnp hnp (by omega), ?_⟩
  intro h
  have hval := (hp.pow_dvd_iff_le_factorization hchoose).1 h
  have hupper := Nat.factorization_choose_le_one (k := n) hlt
  omega

theorem main : H1 → H2 → type_of% @OeisA5258.conjecture := by
  intro hgap hsmall n hn
  obtain ⟨p, hp, hnp, hpn, hsmall⟩ := hsmall n hn
  let F : ℤ[X] := ∑ i ∈ Finset.range (n + 1),
    C (((n.choose i ^ 2 * (n + i).choose i : ℕ) : ℤ)) * X ^ i
  have hmap : F.map (Int.castRingHom ℚ) = aperyPoly n := by
    simp [F, aperyPoly, Polynomial.map_sum]
  have hzero : F.coeff 0 = 1 := by
    rw [show F.coeff 0 = _ from coeff_apery_int n 0]
    simp
  have htop : F.coeff n = ((n + n).choose n : ℤ) := by
    rw [show F.coeff n = _ from coeff_apery_int n n]
    simp
  have htop0 : F.coeff n ≠ 0 := by
    rw [htop]
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ n + n)).ne'
  have hdegree : F.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr (by
        intro k hk
        rw [show F.coeff k = _ from coeff_apery_int n k, if_neg (Nat.not_le.mpr hk)])) htop0
  have hlead : F.leadingCoeff = ((n + n).choose n : ℤ) := by
    rw [leadingCoeff, hdegree, htop]
  obtain ⟨hdvd, hnot⟩ := central_choose_divisibility hp hnp hpn
  have hlead_dvd : (p : ℤ) ∣ F.leadingCoeff := by
    rw [hlead]
    exact_mod_cast hdvd
  have hlead_not : ¬ (p : ℤ) ^ 2 ∣ F.leadingCoeff := by
    rw [hlead]
    exact_mod_cast hnot
  have hcoeff : ∀ k : ℕ, p - n - 1 < k → (p : ℤ) ∣ F.coeff k := by
    intro k hk
    rw [show F.coeff k = _ from coeff_apery_int n k]
    split_ifs with hkn
    · have hdiv : p ∣ (n + k).choose k :=
        hp.dvd_choose (b := n + k) (hkn.trans_lt hnp) (by omega) (by omega)
      exact_mod_cast (dvd_mul_of_dvd_right hdiv (n.choose k ^ 2))
    · exact dvd_zero _
  by_contra hirr
  obtain ⟨g, hg, hpos, hle⟩ := hgap p (p - n - 1) F hp hzero hlead_dvd hlead_not hcoeff
    (by simpa only [hmap] using hirr)
  rw [hmap] at hg
  exact (not_lt_of_ge hle) (hsmall g hg hpos)

end OMA.R_OeisA5258_conjecture_R2
