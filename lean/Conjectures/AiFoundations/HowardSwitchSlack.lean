import Mathlib

theorem Conjectures.AiFoundations.HowardSwitchSlack : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ p v, E p v → ∀ i, H p v i ≠ p i → v i < B v i (H p v i)) := by
  intro n f r d hd hu B E H p v hv i h
  by_cases hs : B v i (!(p i)) > v i
  · simpa only [H, if_pos hs] using hs
  · exact False.elim (h (by simp only [H, if_neg hs]))
