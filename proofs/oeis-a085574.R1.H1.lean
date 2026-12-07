import OMAReductions.R_oeis_a085574_R1

open OMA.S_oeis_a085574

private def dig10Aux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, m => if m == 0 then [] else (m % 10) :: dig10Aux fuel (m / 10)

private theorem dig10Aux_eq : ∀ (fuel m : ℕ), m < 10 ^ fuel → dig10Aux fuel m = Nat.digits 10 m
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this
    rfl
  | fuel + 1, m, hm => by
    by_cases h0 : m = 0
    · subst h0
      rfl
    · have hbeq : (m == 0) = false := beq_false_of_ne h0
      simp only [dig10Aux, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hdiv : m / 10 < 10 ^ fuel := by
        rw [pow_succ] at hm
        omega
      rw [Nat.digits_def' (by omega) (by omega), dig10Aux_eq fuel (m / 10) hdiv]

private def notPal10 (m : ℕ) : Bool :=
  let ds := dig10Aux 12 m
  ds != ds.reverse

private def notPalProd (n : ℕ) : Bool :=
  let m := n * (n + 1) * (n + 2)
  notPal10 m && notPal10 (m + 1)

private def checkTree : ℕ → ℕ → Bool
  | 0, n => notPalProd n
  | d + 1, n => checkTree d n && checkTree d (n + 2 ^ d)

private theorem checkTree_spec :
    ∀ (d n : ℕ), checkTree d n = true → ∀ m : ℕ, n ≤ m → m < n + 2 ^ d → notPalProd m = true
  | 0, n, hc, m, h1, h2 => by
    have : m = n := by omega
    subst this
    exact hc
  | d + 1, n, hc, m, h1, h2 => by
    simp only [checkTree, Bool.and_eq_true] at hc
    rw [pow_succ'] at h2
    by_cases hlt : m < n + 2 ^ d
    · exact checkTree_spec d n hc.1 m h1 hlt
    · exact checkTree_spec d (n + 2 ^ d) hc.2 m (by omega) (by omega)

private theorem not_isPalindrome_of_notPal10 {m : ℕ} (hm : m < 10 ^ 12) (h : notPal10 m = true) :
    ¬ IsPalindrome m := by
  intro hpal
  have heq : dig10Aux 12 m = Nat.digits 10 m := dig10Aux_eq 12 m hm
  simp only [notPal10, bne_iff_ne, ne_eq, heq] at h
  exact h hpal.symm

private theorem pal_999999999999 : IsPalindrome 999999999999 := by
  have h1 : dig10Aux 12 999999999999 = (dig10Aux 12 999999999999).reverse := rfl
  have h2 : dig10Aux 12 999999999999 = Nat.digits 10 999999999999 :=
    dig10Aux_eq 12 999999999999 (by norm_num)
  rw [h2] at h1
  exact h1.symm

private theorem chk_00 : checkTree 8 109 = true := rfl
private theorem chk_01 : checkTree 8 365 = true := rfl
private theorem chk_02 : checkTree 8 621 = true := rfl
private theorem chk_03 : checkTree 8 877 = true := rfl
private theorem chk_04 : checkTree 8 1133 = true := rfl
private theorem chk_05 : checkTree 8 1389 = true := rfl
private theorem chk_06 : checkTree 8 1645 = true := rfl
private theorem chk_07 : checkTree 8 1901 = true := rfl
private theorem chk_08 : checkTree 8 2157 = true := rfl
private theorem chk_09 : checkTree 8 2413 = true := rfl
private theorem chk_10 : checkTree 8 2669 = true := rfl
private theorem chk_11 : checkTree 8 2925 = true := rfl
private theorem chk_12 : checkTree 8 3181 = true := rfl
private theorem chk_13 : checkTree 8 3437 = true := rfl
private theorem chk_14 : checkTree 8 3693 = true := rfl
private theorem chk_15 : checkTree 8 3949 = true := rfl
private theorem chk_16 : checkTree 8 4205 = true := rfl
private theorem chk_17 : checkTree 8 4461 = true := rfl
private theorem chk_18 : checkTree 8 4717 = true := rfl
private theorem chk_19 : checkTree 5 4973 = true := rfl

private theorem notPalProd_range (n : ℕ) (h1 : 108 < n) (h2 : n ≤ 5000) :
    notPalProd n = true := by
  by_cases b00 : n < 365; · exact checkTree_spec 8 109 chk_00 n (by omega) (by norm_num; omega)
  by_cases b01 : n < 621; · exact checkTree_spec 8 365 chk_01 n (by omega) (by norm_num; omega)
  by_cases b02 : n < 877; · exact checkTree_spec 8 621 chk_02 n (by omega) (by norm_num; omega)
  by_cases b03 : n < 1133; · exact checkTree_spec 8 877 chk_03 n (by omega) (by norm_num; omega)
  by_cases b04 : n < 1389; · exact checkTree_spec 8 1133 chk_04 n (by omega) (by norm_num; omega)
  by_cases b05 : n < 1645; · exact checkTree_spec 8 1389 chk_05 n (by omega) (by norm_num; omega)
  by_cases b06 : n < 1901; · exact checkTree_spec 8 1645 chk_06 n (by omega) (by norm_num; omega)
  by_cases b07 : n < 2157; · exact checkTree_spec 8 1901 chk_07 n (by omega) (by norm_num; omega)
  by_cases b08 : n < 2413; · exact checkTree_spec 8 2157 chk_08 n (by omega) (by norm_num; omega)
  by_cases b09 : n < 2669; · exact checkTree_spec 8 2413 chk_09 n (by omega) (by norm_num; omega)
  by_cases b10 : n < 2925; · exact checkTree_spec 8 2669 chk_10 n (by omega) (by norm_num; omega)
  by_cases b11 : n < 3181; · exact checkTree_spec 8 2925 chk_11 n (by omega) (by norm_num; omega)
  by_cases b12 : n < 3437; · exact checkTree_spec 8 3181 chk_12 n (by omega) (by norm_num; omega)
  by_cases b13 : n < 3693; · exact checkTree_spec 8 3437 chk_13 n (by omega) (by norm_num; omega)
  by_cases b14 : n < 3949; · exact checkTree_spec 8 3693 chk_14 n (by omega) (by norm_num; omega)
  by_cases b15 : n < 4205; · exact checkTree_spec 8 3949 chk_15 n (by omega) (by norm_num; omega)
  by_cases b16 : n < 4461; · exact checkTree_spec 8 4205 chk_16 n (by omega) (by norm_num; omega)
  by_cases b17 : n < 4717; · exact checkTree_spec 8 4461 chk_17 n (by omega) (by norm_num; omega)
  by_cases b18 : n < 4973; · exact checkTree_spec 8 4717 chk_18 n (by omega) (by norm_num; omega)
  exact checkTree_spec 5 4973 chk_19 n (by omega) (by norm_num; omega)

theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
  intro n h1 h2
  let m := n * (n + 1) * (n + 2)
  have hm_le : m ≤ 5000 * 5001 * 5002 :=
    Nat.mul_le_mul (Nat.mul_le_mul h2 (by omega)) (by omega)
  have hm_lt9 : m < 999999999999 := by omega
  have hm_lt12 : m < 10 ^ 12 := by omega
  have hm1_lt12 : m + 1 < 10 ^ 12 := by omega
  have hprod := notPalProd_range n h1 h2
  simp only [notPalProd, Bool.and_eq_true] at hprod
  have hnot0 : ¬ IsPalindrome m := not_isPalindrome_of_notPal10 hm_lt12 hprod.1
  have hnot1 : ¬ IsPalindrome (m + 1) := not_isPalindrome_of_notPal10 hm1_lt12 hprod.2
  have hne : {k : ℕ | IsPalindrome (m + k)}.Nonempty := by
    refine ⟨999999999999 - m, ?_⟩
    change IsPalindrome (m + (999999999999 - m))
    have hadd : m + (999999999999 - m) = 999999999999 := by omega
    rw [hadd]
    exact pal_999999999999
  have hle2 : 2 ≤ a n := by
    refine le_csInf hne (fun k hk => ?_)
    match k with
    | 0 => exact False.elim (hnot0 (by simpa using hk))
    | 1 => exact False.elim (hnot1 hk)
    | _ + 2 => omega
  omega
