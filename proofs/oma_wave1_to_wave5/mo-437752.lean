import OMAStatements.S_mo_437752
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-437752
- discovered_by_model: flagship_phys_150m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>range=21;exact_filter=1</ACT><EOS>
-/

open OMA.S_mo_437752

theorem OMA.solution : type_of% @OMA.S_mo_437752.main := by
  have hEq :
      ((Finset.range 21).product (Finset.range 21) |>.filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 ≤ pq.2 ∧
          Nat.Prime (2 * pq.1 * pq.2 - 1) ∧ Nat.Prime (2 * pq.1 * pq.2 + 1))) =
      {(2, 3), (3, 3), (3, 5), (3, 7), (3, 17)} := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hpq_mem, hp, hq, hpq, hm, hp1⟩
      have hp21 : p < 21 := Finset.mem_range.mp (Finset.mem_product.mp hpq_mem).1
      have hq21 : q < 21 := Finset.mem_range.mp (Finset.mem_product.mp hpq_mem).2
      have h3 : p = 3 ∨ q = 3 := by
        by_contra hne
        rcases not_or.mp hne with ⟨hne1, hne2⟩
        have h3p : ¬ 3 ∣ p := fun h => hne1 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by norm_num)).symm
        have h3q : ¬ 3 ∣ q := fun h => hne2 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by norm_num)).symm
        have h2pq_ge : 8 ≤ 2 * p * q := by
          have := hp.two_le; have := hq.two_le; nlinarith
        have hmod0 : (2 * p * q) % 3 ≠ 0 := by
          intro h0
          have hdvd : 3 ∣ 2 * p * q := Nat.dvd_of_mod_eq_zero h0
          have h3prime : Nat.Prime 3 := by norm_num
          rcases h3prime.dvd_mul.mp hdvd with h2p | hq3
          · rcases h3prime.dvd_mul.mp h2p with h2 | hp3
            · omega
            · exact h3p hp3
          · exact h3q hq3
        have hmod : (2 * p * q) % 3 = 1 ∨ (2 * p * q) % 3 = 2 := by omega
        rcases hmod with h1 | h2
        · have hdvd : 3 ∣ 2 * p * q - 1 := by omega
          have := (hm.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by norm_num)
          omega
        · have hdvd : 3 ∣ 2 * p * q + 1 := by omega
          have := (hp1.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by norm_num)
          omega
      rcases h3 with rfl | rfl
      · interval_cases q <;> (try norm_num at hq) <;> (try norm_num at hpq) <;> (try norm_num at hm) <;> (try norm_num at hp1) <;> (try decide)
      · interval_cases p <;> (try norm_num at hp) <;> (try norm_num at hpq) <;> (try norm_num at hm) <;> (try norm_num at hp1) <;> (try decide)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩, ?_⟩ <;>
        norm_num
  rw [hEq]
  decide
