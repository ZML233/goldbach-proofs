import Mathlib

theorem Conjectures.AiFoundations.HowardSuccessorDifference : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ p v w, E p v → E p w → ∀ i, v i - w i = d * (v (f i (p i)) - w (f i (p i)))) := by
  intro n f r d hd hu B E H p v w hv hw i
  calc
    _ = B v i (p i) - B w i (p i) := congrArg₂ (· - ·) (hv i) (hw i)
    _ = _ := by dsimp [B]; ring
