import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1

private lemma cube_le_cube {x y : ℕ} (h : x ≤ y) : x ^ 3 ≤ y ^ 3 :=
  Nat.pow_le_pow_left h 3

private lemma cube_lt_cube {x y : ℕ} (h : x < y) : x ^ 3 < y ^ 3 :=
  Nat.pow_lt_pow_left h (by decide)

private lemma cube_inj {x y : ℕ} (h : x ^ 3 = y ^ 3) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (cube_lt_cube hlt))
  · exact heq
  · exact absurd h (Nat.ne_of_gt (cube_lt_cube hgt))

private lemma ordered_sidon
    {A : Finset ℕ}
    (hAsidon : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a < c → c ≤ d → d < b → a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3)
    {x y u v : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hxy : x ≤ y) (huv : u ≤ v) (hxu : x ≤ u)
    (hsum : x ^ 3 + y ^ 3 = u ^ 3 + v ^ 3) :
    x = u ∧ y = v := by
  rcases eq_or_lt_of_le hxu with rfl | hlt
  · exact ⟨rfl, cube_inj (by omega)⟩
  · exfalso
    have hxu3 : x ^ 3 < u ^ 3 := cube_lt_cube hlt
    have hvy3 : v ^ 3 < y ^ 3 := by omega
    have hvy : v < y := by
      by_contra h
      have hy3 : y ^ 3 ≤ v ^ 3 := cube_le_cube (Nat.le_of_not_lt h)
      omega
    exact hAsidon x hx y hy u hu v hv hlt huv hvy hsum

private lemma unordered_sidon_aux
    {A : Finset ℕ}
    (hAsidon : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a < c → c ≤ d → d < b → a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3)
    {x y u v : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hxy : x ≤ y) (huv : u ≤ v)
    (hsum : x ^ 3 + y ^ 3 = u ^ 3 + v ^ 3) :
    x = u ∧ y = v := by
  rcases le_total x u with hxu | hux
  · exact ordered_sidon hAsidon hx hy hu hv hxy huv hxu hsum
  · obtain ⟨rfl, rfl⟩ := ordered_sidon hAsidon hu hv hx hy huv hxy hux hsum.symm
    exact ⟨rfl, rfl⟩

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H1 := by
  rintro ⟨K, hK, hm⟩
  refine ⟨2 * K, by omega, ?_⟩
  intro N hN
  let m : ℕ := Nat.log 2 N
  have hpow_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) N
  obtain ⟨A, hAsub, hAsidon, hAcard⟩ := hm m
  refine ⟨A, Finset.Subset.trans hAsub (Finset.Icc_subset_Icc_right hpow_le), ?_, ?_⟩
  · intro a ha b hb c hc d hd hsum
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · exact Or.inl (unordered_sidon_aux hAsidon ha hb hc hd hab hcd hsum)
    · exact Or.inr (unordered_sidon_aux hAsidon ha hb hd hc hab hdc (by omega))
    · obtain ⟨rfl, rfl⟩ := unordered_sidon_aux hAsidon hb ha hc hd hba hcd (by omega)
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := unordered_sidon_aux hAsidon hb ha hd hc hba hdc (by omega)
      exact Or.inl ⟨rfl, rfl⟩
  · calc
      N ≤ 2 * 2 ^ m := by
        have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      _ ≤ 2 * (K * A.card) := Nat.mul_le_mul_left 2 hAcard
      _ = (2 * K) * A.card := by ring
