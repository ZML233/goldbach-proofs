import Mathlib

theorem Conjectures.Goldbach.Hpz33sPrice : (by
  classical
  exact
    ∀ (J P : Finset ℕ) (A : ℕ → Finset ℕ) (e : ℕ → ℕ → ℕ)
        (b w q : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℕ),
      (∀ j ∈ J, ∀ h : ℕ, (∑ p ∈ P, a p j h) ≤ w j) →
      (∀ p ∈ P, ∀ i ∈ A p, q p ≤ ∑ j ∈ J, ∑ h ∈ Finset.range (e i j), a p j h) →
      (∀ p ∈ P, ∃ i ∈ A p, ∀ j ∈ J, e i j ≤ b j) →
      (∑ p ∈ P, q p) ≤ ∑ j ∈ J, b j * w j) := by
  classical
  intro J P A e b w q a hw hq hb
  calc
    _ ≤ ∑ p ∈ P, ∑ j ∈ J, ∑ h ∈ Finset.range (b j), a p j h := by
      refine Finset.sum_le_sum ?_
      intro p hp
      obtain ⟨i,hi,he⟩ := hb p hp
      refine (hq p hp i hi).trans (Finset.sum_le_sum ?_)
      intro j hj
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (he j hj))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro j hj
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _h ∈ Finset.range (b j), w j := Finset.sum_le_sum fun h _ => hw j hj h
        _ = _ := by simp
