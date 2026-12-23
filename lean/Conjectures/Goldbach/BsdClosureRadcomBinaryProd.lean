import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomBinaryProd : (by classical exact ∀ {α β : Type*}, (∃ n : ℕ, Nat.card α = 2 ^ n) → (∃ n : ℕ, Nat.card β = 2 ^ n) → ∃ n : ℕ, Nat.card (α × β) = 2 ^ n) := by
  intro α β hα hβ
  obtain ⟨n, hn⟩ := hα
  obtain ⟨m, hm⟩ := hβ
  refine ⟨n + m, ?_⟩
  rw [Nat.card_prod, hn, hm, ← pow_add]
