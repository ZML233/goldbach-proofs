import Mathlib

theorem Conjectures.AiFoundations.HowardCounterDecode : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ (P : ℕ → Fin n → Bool) (V : ℕ → Fin n → ℚ),
    (∀ t, E (P t) (V t)) → (∀ t, P (t+1) = H (P t) (V t)) →
    ∀ m : ℕ, ∀ decode : (Fin n → Bool) → ℕ,
    (∀ t : ℕ, t ≤ 2^m → decode (P t) = t) → ∀ t : ℕ, t < 2^m → P (t+1) ≠ P t) := by
  intro n f r d hd hu B E H P V he hp m decode hc t ht h
  have a := hc (t+1) ht
  rw [h, hc t ht.le] at a
  omega
