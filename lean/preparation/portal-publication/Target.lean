import Mathlib

open Filter
open scoped BigOperators Topology

def erdos468PrefixSum (n t : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d ≤ t), d

def erdos468SmallWitness (N : ℕ) (ε : ℝ) : Prop :=
  ∃ n t : ℕ, 2 ≤ n ∧ t ∈ n.divisors ∧ 1 < t ∧
    erdos468PrefixSum n t = N ∧ (n : ℝ) ≤ ε * (N : ℝ)

def wishpool_target_prop : Prop :=
  ∃ A : Set ℕ,
    Tendsto (fun X : ℕ => ((A ∩ Set.Iio X).ncard : ℝ) / (X : ℝ)) atTop (𝓝 (1 : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → N ∈ A → erdos468SmallWitness N ε
