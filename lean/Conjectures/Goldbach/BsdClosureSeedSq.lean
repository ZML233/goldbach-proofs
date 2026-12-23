import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedSq : (by classical exact ∀ (s : Finset Nat.Primes) {x : ℝ}, 0 ≤ x → (∀ p ∈ s, (p.val : ℝ) ≤ x) → (s.card : ℝ) ≤ x + 1) := by
  intro s x hx h
  have hsub : s.map (⟨Subtype.val, Subtype.val_injective⟩ : Nat.Primes ↪ ℕ) ⊆ Finset.range (⌊x⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_map] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_floor (h p hp))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_range] at h1
  have h2 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx
  have h3 : (s.card : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h3
  linarith
