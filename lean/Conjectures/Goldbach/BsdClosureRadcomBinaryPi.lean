import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomBinaryPi : (
by classical exact ∀ {α : Type*} {β : α → Type*} [Finite α], (∀ i, ∃ n : ℕ, Nat.card (β i) = 2 ^ n) → ∃ n : ℕ, Nat.card (∀ i, β i) = 2 ^ n) := by
  intro α β _ h
  classical
  letI := Fintype.ofFinite α
  choose n hn using h
  refine ⟨∑ i, n i, ?_⟩
  rw [Nat.card_pi]
  simp_rw [hn]
  rw [Finset.prod_pow_eq_pow_sum]
