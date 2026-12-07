import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# Erdos 396, step R2.H2.R2.H2.R2.H2.R1.H2: express the carry existence via centralBinom divisibility

By Kummer's theorem, a prime p divides m.centralBinom if and only if adding m to m in base p
produces at least one carry, i.e., there exists j >= 1 with p ^ j <= 2 * (m % p ^ j) (H1).
Applying H1 to both the medium-prime range (on n) and the large-prime range (on the cofactor
(n - i) / p) simplifies both carry clauses in H2 to centralBinom divisibility.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3

/-- If a prime p divides m.centralBinom, then m has at least one base-p Kummer carry. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → p ∣ m.centralBinom → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (m % p ^ j)

/-- The core with both carry existence clauses stated as centralBinom divisibility. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          p ∣ (M * (t + 1) - 1).centralBinom) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hsm, hbg⟩ := hgood t ht htE p hp hBp
  exact ⟨fun hp2k i hi hdvd => h1 p _ hp (hsm hp2k i hi hdvd),
    fun hkp i hi hdvd => h1 p _ hp (hbg hkp i hi hdvd)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3
