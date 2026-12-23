import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedRailsActivate : (by classical exact ∀ {ι α : Type*} [DecidableEq α] (s : Finset ι) (c : ι → Finset α) {n : ℕ}, (∀ i ∈ s, (c i).card ≤ n) → (s.biUnion c).card ≤ s.card * n) := by
  intro ι α _ s c n h
  calc
    (s.biUnion c).card ≤ ∑ i ∈ s, (c i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, n := Finset.sum_le_sum h
    _ = s.card * n := by simp
