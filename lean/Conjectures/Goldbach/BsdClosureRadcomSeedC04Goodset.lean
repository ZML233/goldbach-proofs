import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedC04Goodset : (by classical exact ∀ (s : Set Nat.Primes), sᶜ.Finite → ∃ p ∈ s, ∃ q ∈ s, p ≠ q) := by
  intro s hs
  have : Infinite Nat.Primes := Nat.infinite_setOfPred_prime.to_subtype
  exact (Set.infinite_of_finite_compl hs).nontrivial
