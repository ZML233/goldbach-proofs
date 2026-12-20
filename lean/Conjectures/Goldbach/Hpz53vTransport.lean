import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz53vTransport : (by
  classical
  exact
    ∀ (n m : ℕ) (S : ℕ → Finset (Fin n)) (σ g : ℕ → Equiv.Perm (Fin n)),
      S m = S 0 → (∀ x, g 0 x = x) →
      (∀ i < m, ∀ x, g (i+1) x = σ i (g i x)) →
      ((S 0).image (g m) \ S 0).card ≤
        ∑ i ∈ Finset.range m, ((S i).image (σ i) \ S (i+1)).card) := by
  classical
  intro n m S σ g hS h0 hg
  let U := fun i => (S 0).image (g i)
  have bound (k : ℕ) (hk : k ≤ m) : (U k \ S k).card ≤
      ∑ i ∈ range k, ((S i).image (σ i) \ S (i+1)).card := by
    induction k with
    | zero =>
      have he : (g 0 : Fin n → Fin n) = id := funext h0
      simp [U,he]
    | succ k ih =>
      have hs : U (k+1) \ S (k+1) ⊆
          (U k \ S k).image (σ k) ∪ ((S k).image (σ k) \ S (k+1)) := by
        intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        rw [hg k hk a] at hn ⊢
        by_cases h : g k a ∈ S k
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ h,hn⟩)
        · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_image_of_mem _ ha,h⟩))
      rw [sum_range_succ]
      exact (card_le_card hs).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans (ih (by omega))) _))
  have h := bound m le_rfl
  rw [hS] at h
  exact h
