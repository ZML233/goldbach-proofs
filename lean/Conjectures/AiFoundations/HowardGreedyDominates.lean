import Mathlib

theorem Conjectures.AiFoundations.HowardGreedyDominates : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ p v, E p v → ∀ i a, B v i a ≤ B v i (H p v i)) := by
  intro n f r d hd hu B E H p v hv i a
  have ha : a = p i ∨ a = !(p i) := by cases a <;> cases p i <;> decide
  by_cases hs : B v i (!(p i)) > v i
  · simp only [H, if_pos hs]
    rcases ha with rfl | rfl
    · exact (hv i).symm.le.trans (le_of_lt hs)
    · exact le_rfl
  · simp only [H, if_neg hs]
    rcases ha with rfl | rfl
    · exact le_rfl
    · exact (le_of_not_gt hs).trans (hv i).le
