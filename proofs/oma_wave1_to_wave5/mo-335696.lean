import OMAStatements.S_mo_335696
import Mathlib

open OMA.S_mo_335696

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab hl1 hl2 hl3 hc1 hc2 hc3
  have elim_y : b ≠ 0 → (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = x₃ ∧ y₁ = y₃) ∨ (x₂ = x₃ ∧ y₂ = y₃) := by
    intro hb
    have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
    have q1 : (a ^ 2 + b ^ 2) * x₁ ^ 2 - 2 * a * c * x₁ + (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
      linear_combination b ^ 2 * hc1 - (b * y₁ + c - a * x₁) * hl1
    have q2 : (a ^ 2 + b ^ 2) * x₂ ^ 2 - 2 * a * c * x₂ + (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
      linear_combination b ^ 2 * hc2 - (b * y₂ + c - a * x₂) * hl2
    have q3 : (a ^ 2 + b ^ 2) * x₃ ^ 2 - 2 * a * c * x₃ + (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
      linear_combination b ^ 2 * hc3 - (b * y₃ + c - a * x₃) * hl3
    by_cases h12 : x₁ = x₂
    · left
      refine ⟨h12, ?_⟩
      have : b * (y₁ - y₂) = 0 := by linear_combination hl1 - hl2 - a * h12
      have : y₁ - y₂ = 0 := (mul_eq_zero.mp this).resolve_left hb
      linarith
    · by_cases h13 : x₁ = x₃
      · right; left
        refine ⟨h13, ?_⟩
        have : b * (y₁ - y₃) = 0 := by linear_combination hl1 - hl3 - a * h13
        have : y₁ - y₃ = 0 := (mul_eq_zero.mp this).resolve_left hb
        linarith
      · right; right
        have d12 : (x₁ - x₂) * ((a ^ 2 + b ^ 2) * (x₁ + x₂) - 2 * a * c) = 0 := by
          linear_combination q1 - q2
        have d13 : (x₁ - x₃) * ((a ^ 2 + b ^ 2) * (x₁ + x₃) - 2 * a * c) = 0 := by
          linear_combination q1 - q3
        have e12 : (a ^ 2 + b ^ 2) * (x₁ + x₂) - 2 * a * c = 0 :=
          (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
        have e13 : (a ^ 2 + b ^ 2) * (x₁ + x₃) - 2 * a * c = 0 :=
          (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
        have h23 : x₂ = x₃ := by
          have : (a ^ 2 + b ^ 2) * (x₂ - x₃) = 0 := by linear_combination e12 - e13
          have : x₂ - x₃ = 0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt hpos)
          linarith
        refine ⟨h23, ?_⟩
        have : b * (y₂ - y₃) = 0 := by linear_combination hl2 - hl3 - a * h23
        have : y₂ - y₃ = 0 := (mul_eq_zero.mp this).resolve_left hb
        linarith
  have elim_x : a ≠ 0 → (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = x₃ ∧ y₁ = y₃) ∨ (x₂ = x₃ ∧ y₂ = y₃) := by
    intro ha
    have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
    have q1 : (a ^ 2 + b ^ 2) * y₁ ^ 2 - 2 * b * c * y₁ + (c ^ 2 - a ^ 2 * r ^ 2) = 0 := by
      linear_combination a ^ 2 * hc1 - (a * x₁ + c - b * y₁) * hl1
    have q2 : (a ^ 2 + b ^ 2) * y₂ ^ 2 - 2 * b * c * y₂ + (c ^ 2 - a ^ 2 * r ^ 2) = 0 := by
      linear_combination a ^ 2 * hc2 - (a * x₂ + c - b * y₂) * hl2
    have q3 : (a ^ 2 + b ^ 2) * y₃ ^ 2 - 2 * b * c * y₃ + (c ^ 2 - a ^ 2 * r ^ 2) = 0 := by
      linear_combination a ^ 2 * hc3 - (a * x₃ + c - b * y₃) * hl3
    by_cases h12 : y₁ = y₂
    · left
      refine ⟨?_, h12⟩
      have : a * (x₁ - x₂) = 0 := by linear_combination hl1 - hl2 - b * h12
      have : x₁ - x₂ = 0 := (mul_eq_zero.mp this).resolve_left ha
      linarith
    · by_cases h13 : y₁ = y₃
      · right; left
        refine ⟨?_, h13⟩
        have : a * (x₁ - x₃) = 0 := by linear_combination hl1 - hl3 - b * h13
        have : x₁ - x₃ = 0 := (mul_eq_zero.mp this).resolve_left ha
        linarith
      · right; right
        have d12 : (y₁ - y₂) * ((a ^ 2 + b ^ 2) * (y₁ + y₂) - 2 * b * c) = 0 := by
          linear_combination q1 - q2
        have d13 : (y₁ - y₃) * ((a ^ 2 + b ^ 2) * (y₁ + y₃) - 2 * b * c) = 0 := by
          linear_combination q1 - q3
        have e12 : (a ^ 2 + b ^ 2) * (y₁ + y₂) - 2 * b * c = 0 :=
          (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
        have e13 : (a ^ 2 + b ^ 2) * (y₁ + y₃) - 2 * b * c = 0 :=
          (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
        have h23 : y₂ = y₃ := by
          have : (a ^ 2 + b ^ 2) * (y₂ - y₃) = 0 := by linear_combination e12 - e13
          have : y₂ - y₃ = 0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt hpos)
          linarith
        refine ⟨?_, h23⟩
        have : a * (x₂ - x₃) = 0 := by linear_combination hl2 - hl3 - b * h23
        have : x₂ - x₃ = 0 := (mul_eq_zero.mp this).resolve_left ha
        linarith
  rcases hab with ha | hb
  · exact elim_x ha
  · exact elim_y hb
