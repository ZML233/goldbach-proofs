import Mathlib
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.ButheTable1
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.PsiBethe
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.ApPsiBmor
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.BklnwTable8
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.ApPsiBmorSqrt
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.BmorPerQ

theorem Conjectures.Goldbach.RousongNumericalBoundsToolkit : (∀ q a n : ℕ,
  (∑ k ∈ Finset.range (⌊(n : ℝ)⌋₊ + 1),
    if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0) =
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k) := by
  intro q a n
  exact GoldbachRousongNumerics.psiAP_nat_filter q a n
