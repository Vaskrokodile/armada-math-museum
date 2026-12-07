import OMAStatements.S_oeis_a401805
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

namespace OMA.R_oeis_a401805_R1

open OMA.S_oeis_a401805

/-!
# Reduction of `oeis-a401805` (Exceptions to `p = k*(k+1) + q` for Twin Prime `q`)

We prove an **exact equivalence reduction** (`main ↔ H1 ∧ H2`) of OEIS A401805:
1. **Exact Mod-3 Congruence Forcing (`hasRepresentation_iff_mod_three`):**
   For every `p` with `p % 6 = 1`, `HasRepresentation p` is equivalent to
   `∃ m : ℕ, (3 * m + 1) * (3 * m + 2) + 5 ≤ p ∧
     (p - (3 * m + 1) * (3 * m + 2)).Prime ∧ (p - (3 * m + 1) * (3 * m + 2) + 2).Prime`,
   eliminating `q = 2`, `q = 3`, `Finset.Icc 1 p.sqrt`, and `2 / 3` of all candidate `k`.
2. **Unconditional Verification of All 12 Exceptions (`listed_subset_exceptions`):**
   Certifies via kernel-verified small-divisor tables (`not_hasRepresentation_of_cert`) that
   every element of `{739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807}`
   is indeed an exception.
3. **Exact Equivalence (`reduction_mp`, `main`):**
   Splits the converse `{p | IsException p} ⊆ listed` cleanly into:
   - `H1`: Provable finite range check (`p ≤ 46807` outside the 12 listed exceptions).
   - `H2`: Open asymptotic tail (`p > 46807`, `p.Prime`, `p % 6 = 1`).
-/

/-- Every smaller member `q` of a twin prime pair `(q, q + 2)` satisfies `q = 3 ∨ (5 ≤ q ∧ q % 6 = 5)`. -/
lemma twin_prime_mod_six {q : ℕ} (hq : q.Prime) (hq2 : (q + 2).Prime) :
    q = 3 ∨ (5 ≤ q ∧ q % 6 = 5) := by
  have hq2_le : 2 ≤ q := hq.two_le
  by_cases hq2' : q = 2
  · subst hq2'
    exact absurd hq2 (by decide)
  by_cases hq3 : q = 3
  · exact Or.inl hq3
  have hq_ge5 : 5 ≤ q := by
    have hq4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
    omega
  have hnot2 : q % 2 ≠ 0 := fun h => by
    rcases hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hnot3 : q % 3 ≠ 0 := fun h => by
    rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hnot3' : (q + 2) % 3 ≠ 0 := fun h => by
    rcases hq2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hmod6 : q % 6 = 5 := by
    have hcases : q % 6 = 0 ∨ q % 6 = 1 ∨ q % 6 = 2 ∨ q % 6 = 3 ∨ q % 6 = 4 ∨ q % 6 = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> omega
  exact Or.inr ⟨hq_ge5, hmod6⟩

/-- Exact mod-3 congruence reduction of `HasRepresentation p` for `p % 6 = 1`. -/
lemma hasRepresentation_iff_mod_three {p : ℕ} (hp6 : p % 6 = 1) :
    HasRepresentation p ↔
      ∃ m : ℕ, (3 * m + 1) * (3 * m + 2) + 5 ≤ p ∧
        (p - (3 * m + 1) * (3 * m + 2)).Prime ∧
        (p - (3 * m + 1) * (3 * m + 2) + 2).Prime := by
  constructor
  · rintro ⟨k, hk, hq, hq2⟩
    have hle_p : k * (k + 1) ≤ p := by
      by_contra hgt
      have h0 : p - k * (k + 1) = 0 := by omega
      rw [h0] at hq
      exact absurd hq (by decide)
    have hmod6 : k * (k + 1) % 6 = 0 ∨ k * (k + 1) % 6 = 2 := by
      have : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
      rcases this with h | h | h | h | h | h
      · left; rw [Nat.mul_mod, h]; simp
      · right; rw [Nat.mul_mod, Nat.add_mod, h]
      · left; rw [Nat.mul_mod, Nat.add_mod, h]
      · left; rw [Nat.mul_mod, Nat.add_mod, h]
      · right; rw [Nat.mul_mod, Nat.add_mod, h]
      · left; rw [Nat.mul_mod, Nat.add_mod, h]
    rcases twin_prime_mod_six hq hq2 with hq3 | ⟨hq5, hqmod6⟩
    · exfalso
      omega
    · have hk_mod3 : k % 3 = 1 := by
        have hk_mod6 : k * (k + 1) % 6 = 2 := by omega
        have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases this with h | h | h
        · exfalso
          have h3dvd : 3 ∣ k * (k + 1) := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
          omega
        · exact h
        · exfalso
          have h3dvd : 3 ∣ k * (k + 1) := dvd_mul_of_dvd_right (by omega : 3 ∣ k + 1) _
          omega
      refine ⟨k / 3, ?_, ?_, ?_⟩
      · have hk_eq : k = 3 * (k / 3) + 1 := by omega
        have hk1_eq : k + 1 = 3 * (k / 3) + 2 := by omega
        rw [← hk_eq, ← hk1_eq]
        omega
      · have hk_eq : k = 3 * (k / 3) + 1 := by omega
        have hk1_eq : k + 1 = 3 * (k / 3) + 2 := by omega
        rwa [← hk_eq, ← hk1_eq]
      · have hk_eq : k = 3 * (k / 3) + 1 := by omega
        have hk1_eq : k + 1 = 3 * (k / 3) + 2 := by omega
        rwa [← hk_eq, ← hk1_eq]
  · rintro ⟨m, hle, hq, hq2⟩
    refine ⟨3 * m + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hq, hq2⟩
    rw [Nat.le_sqrt]
    nlinarith

/-- Fast divisor-certificate verifier for `¬ HasRepresentation p` when `p % 6 = 1`. -/
lemma not_hasRepresentation_of_cert {p : ℕ} (hp6 : p % 6 = 1) (N : ℕ)
    (hN : p < (3 * N + 1) * (3 * N + 2) + 5) (ds : List ℕ)
    (hcert : (List.range N).all (fun m =>
      let t := (3 * m + 1) * (3 * m + 2)
      let q := p - t
      let d := ds.getD m 0
      p < t + 5 || (1 < d && ((d < q && q % d == 0) || (d < q + 2 && (q + 2) % d == 0)))) = true) :
    ¬ HasRepresentation p := by
  rw [hasRepresentation_iff_mod_three hp6]
  rintro ⟨m, hle, hq, hq2⟩
  have hmN : m < N := by
    by_contra hge
    have h1 : 3 * N + 1 ≤ 3 * m + 1 := by omega
    have h2 : 3 * N + 2 ≤ 3 * m + 2 := by omega
    have hmul : (3 * N + 1) * (3 * N + 2) ≤ (3 * m + 1) * (3 * m + 2) := Nat.mul_le_mul h1 h2
    omega
  have hmem := List.all_eq_true.mp hcert m (List.mem_range.mpr hmN)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmem
  rcases hmem with hlt | ⟨hd1, ⟨hdq, hmod⟩ | ⟨hdq2, hmod2⟩⟩
  · omega
  · have hdvd : ds.getD m 0 ∣ p - (3 * m + 1) * (3 * m + 2) := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
  · have hdvd : ds.getD m 0 ∣ p - (3 * m + 1) * (3 * m + 2) + 2 := Nat.dvd_of_mod_eq_zero hmod2
    rcases hq2.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega

/-- Unconditional verification that all 12 listed primes belong to `{p | IsException p}`. -/
lemma listed_subset_exceptions :
    ({739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807} : Set ℕ) ⊆
      {p : ℕ | IsException p} := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 10 (by decide)
      [11, 7, 5, 17, 13, 7, 19, 5, 7, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 11 (by decide)
      [5, 7, 23, 17, 5, 5, 17, 13, 7, 5, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 14 (by decide)
      [19, 7, 5, 13, 11, 7, 11, 29, 7, 13, 19, 17, 5, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 18 (by decide)
      [7, 19, 5, 13, 17, 29, 7, 5, 31, 13, 11, 11, 5, 7, 7, 13, 13, 5] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 21 (by decide)
      [5, 17, 53, 13, 5, 5, 7, 7, 11, 5, 5, 41, 31, 7, 5, 5, 13, 23, 17, 5, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 22 (by decide)
      [7, 5, 17, 13, 11, 11, 7, 7, 31, 13, 29, 5, 41, 7, 7, 11, 13, 11, 29, 17, 7, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 26 (by decide)
      [13, 5, 11, 67, 43, 7, 5, 19, 11, 19, 13, 19, 13, 11, 37, 7, 5, 31, 41, 11, 29, 5, 37, 5,
        11, 13] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 30 (by decide)
      [13, 17, 11, 7, 7, 73, 31, 5, 11, 7, 7, 7, 13, 11, 17, 17, 19, 7, 17, 11, 19, 19, 53, 7, 7,
        13, 13, 5, 13, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 35 (by decide)
      [7, 29, 103, 61, 47, 19, 7, 7, 17, 59, 19, 5, 47, 7, 7, 11, 43, 11, 5, 13, 7, 7, 31, 5, 19,
        17, 43, 7, 7, 19, 29, 5, 13, 5, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 38 (by decide)
      [5, 11, 23, 11, 5, 5, 7, 7, 19, 5, 5, 107, 11, 7, 5, 5, 61, 41, 19, 5, 5, 7, 59, 11, 5, 5,
        71, 7, 7, 5, 5, 11, 31, 43, 5, 5, 11, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 46 (by decide)
      [19, 7, 5, 13, 11, 7, 17, 5, 7, 31, 13, 41, 5, 17, 29, 7, 13, 5, 19, 7, 17, 31, 5, 13, 31,
        43, 7, 5, 13, 7, 17, 89, 5, 7, 71, 13, 7, 5, 19, 11, 7, 13, 5, 7, 17, 0] (by decide)⟩
  · exact ⟨by norm_num, by decide, not_hasRepresentation_of_cert (by decide) 73 (by decide)
      [5, 13, 7, 7, 5, 5, 17, 19, 101, 5, 5, 11, 83, 31, 5, 5, 7, 7, 73, 5, 5, 11, 11, 17, 5, 5,
        19, 13, 127, 5, 5, 7, 11, 11, 5, 5, 37, 13, 7, 5, 5, 131, 137, 11, 5, 5, 23, 17, 31, 5, 5,
        7, 7, 13, 5, 5, 101, 17, 7, 5, 5, 17, 61, 13, 5, 5, 7, 7, 23, 5, 5, 17, 0] (by decide)⟩

/-- Hypothesis `H1` (Provable Finite Range Verification `p ≤ 46807`):
every prime `p ≤ 46807` congruent to `1 (mod 6)` outside the 12 listed exceptions has a
`k = 3 * m + 1` twin-prime representation. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 6 = 1 → p ≤ 46807 →
    p ∉ ({739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807} : Set ℕ) →
    ∃ m : ℕ, (3 * m + 1) * (3 * m + 2) + 5 ≤ p ∧
      (p - (3 * m + 1) * (3 * m + 2)).Prime ∧
      (p - (3 * m + 1) * (3 * m + 2) + 2).Prime

/-- Hypothesis `H2` (Open Asymptotic Tail `p > 46807`):
every prime `p > 46807` congruent to `1 (mod 6)` has a `k = 3 * m + 1` twin-prime representation. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 6 = 1 → 46807 < p →
    ∃ m : ℕ, (3 * m + 1) * (3 * m + 2) + 5 ≤ p ∧
      (p - (3 * m + 1) * (3 * m + 2)).Prime ∧
      (p - (3 * m + 1) * (3 * m + 2) + 2).Prime

/-- Forward direction: `OMA.S_oeis_a401805.main` implies both `H1` and `H2` (exact equivalence). -/
lemma reduction_mp (h : type_of% @OMA.S_oeis_a401805.main) : H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro p hp hp6 _ hnotmem
    rw [← hasRepresentation_iff_mod_three hp6]
    by_contra hnorep
    have hex : p ∈ {p : ℕ | IsException p} := ⟨hp, hp6, hnorep⟩
    rw [h] at hex
    exact hnotmem hex
  · intro p hp hp6 hgt
    rw [← hasRepresentation_iff_mod_three hp6]
    by_contra hnorep
    have hex : p ∈ {p : ℕ | IsException p} := ⟨hp, hp6, hnorep⟩
    rw [h] at hex
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hex
    omega

/-- Main reduction theorem: finite verification `H1` and asymptotic tail `H2` together imply
`OMA.S_oeis_a401805.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401805.main := by
  intro h1 h2
  apply Set.Subset.antisymm _ listed_subset_exceptions
  intro p hp
  obtain ⟨hprime, hp6, hnorep⟩ := hp
  by_contra hnotmem
  by_cases hle : p ≤ 46807
  · exact hnorep ((hasRepresentation_iff_mod_three hp6).mpr (h1 p hprime hp6 hle hnotmem))
  · exact hnorep ((hasRepresentation_iff_mod_three hp6).mpr (h2 p hprime hp6 (by omega)))

end OMA.R_oeis_a401805_R1
