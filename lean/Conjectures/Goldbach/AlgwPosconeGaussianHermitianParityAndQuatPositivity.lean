import Mathlib

theorem Conjectures.Goldbach.AlgwPosconeGaussianHermitianParityAndQuatPositivity : (by
  classical
  exact
    (∀ a₁ x₁ y₁ d₁ a₂ x₂ y₂ d₂ : ℤ,
      Odd (a₁ * d₁ - x₁ ^ 2 - y₁ ^ 2) → Odd (a₂ * d₂ - x₂ ^ 2 - y₂ ^ 2) →
      ¬ (Even (a₁ + a₂) ∧ Even (d₁ + d₂) ∧ Odd (x₁ + x₂ + y₁ + y₂))) ∧
    (∀ α β w x y z : ℤ, Odd α → Odd β →
      (Odd (w ^ 2 + α * x ^ 2 + β * y ^ 2 + α * β * z ^ 2) ↔ Odd (w + x + y + z)))) := by
  constructor
  · intro a x y d b u v e h₁ h₂
    simp only [pow_two, Int.odd_sub, Int.odd_mul, Int.odd_add, ← Int.not_odd_iff_even, and_self] at *
    grind only
  · intro a b w x y z ha hb
    simp only [pow_two, Int.odd_add, Int.odd_mul, ← Int.not_odd_iff_even, ha, hb, true_and, and_self]
