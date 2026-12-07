import FormalConjectures.ErdosProblems.«233»

/-!
# Erdős Problem 233 (unconditional upper bound): an integer core for `∑ d_n² = O(N log⁴ N)`

The target is a real `IsBigO` bound involving `Real.log`. `H2` is the integer core with the
binary integer logarithm: natural `C, N₀` with `∑_{n<N} d_n² ≤ C · N · ⌊log₂ N⌋⁴` for all
`N ≥ N₀`. `H1` is the bridge: `2^{⌊log₂ N⌋} ≤ N` gives `⌊log₂ N⌋ · log 2 ≤ log N`, hence
`⌊log₂ N⌋ ≤ 2 log N` and `⌊log₂ N⌋⁴ ≤ 16 log⁴ N`, so the bound holds with constant `16 C`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2

open Filter Real

/-- Bridge: an eventual integer bound with `⌊log₂ N⌋⁴` gives the real `O(N log⁴ N)` bound. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, ∀ N ≥ N₀,
      ∑ n ∈ Finset.range N, (primeGap n) ^ 2 ≤ C * N * (Nat.log 2 N) ^ 4) →
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (log N) ^ 4

/-- Integer core: the squared prime gaps sum to at most `C N ⌊log₂ N⌋⁴`. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, ∀ N ≥ N₀,
    ∑ n ∈ Finset.range N, (primeGap n) ^ 2 ≤ C * N * (Nat.log 2 N) ^ 4

theorem main : H1 → H2 → type_of% @Erdos233.erdos_233.variants.upper_bound_unconditional :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2
