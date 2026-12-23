import Mathlib

theorem Conjectures.Goldbach.ExplorepGCycleProduct : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ S : Finset ℕ, S ⊆ V → S.image f = S → (∏ p ∈ S, p) ∣ ∏ p ∈ S, (N - p)) := by
  classical
  intro N _ _ V f S _ hs
  have hi : Set.InjOn f (↑S : Set ℕ) := Finset.card_image_iff.mp (by rw [hs])
  have he : (∏ p ∈ S, p) = ∏ p ∈ S, f p := by
    calc
      _ = ∏ p ∈ S.image f, p := by rw [hs]
      _ = _ := Finset.prod_image hi
  rw [he]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.minFac_dvd (N-p))
