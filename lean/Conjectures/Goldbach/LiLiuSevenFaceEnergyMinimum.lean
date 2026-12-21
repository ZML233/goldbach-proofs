import Mathlib
import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.FrozenWindow
import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.SupplyCriterion

theorem Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum : (∀ m₁ m₂ m₃ m₄ m₅ m₆ m₇ : ℝ,
  0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < m₄ → 0 < m₅ → 0 < m₆ → 0 < m₇ →
    let k := (1/m₁ + 1/m₂ + 1/m₃ + 1/m₄ + 1/m₅ + 1/m₆ + 1/m₇)⁻¹
    let E := fun (a b c d e f : ℝ) =>
      m₁*(1+a)^2 + m₂*(1+b)^2 + m₃*(1+c)^2 + m₄*(1+a+b+d)^2 +
      m₅*(1+a+c+e)^2 + m₆*(1+b+c+f)^2 + m₇*(1+a+b+c+d+e+f)^2
    (∀ a b c d e f : ℝ, k ≤ E a b c d e f) ∧ ∃ a b c d e f : ℝ, E a b c d e f = k) := by
  intro m₁ m₂ m₃ m₄ m₅ m₆ m₇ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let m : GoldbachSevenFaces.Seven := ⟨m₁,m₂,m₃,m₄,m₅,m₆,m₇⟩
  have hm : GoldbachSevenFaces.Positive m := ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have hr : 0 < GoldbachSevenFaces.reciprocalMass m := by
    change 0 < 1/m₁ + 1/m₂ + 1/m₃ + 1/m₄ + 1/m₅ + 1/m₆ + 1/m₇
    positivity
  simpa only [GoldbachSevenFaces.ExactMinimum, GoldbachSevenFaces.energy,
    GoldbachSevenFaces.divisorRows, GoldbachSevenFaces.reciprocalMass, m, add_zero] using
    GoldbachSevenFaces.exactMinimum m (GoldbachSevenFaces.reciprocalMass m)⁻¹ hm
      (inv_mul_cancel₀ hr.ne')
