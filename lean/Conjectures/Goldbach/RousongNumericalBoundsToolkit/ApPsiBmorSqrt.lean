import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.ApPsiBmor

/- Adapted from rousong010, goldbach-proofs PR 8253, revision 02aeabcce67d. -/

namespace GoldbachRousongNumerics

def BmobrThm19Blanket : Prop :=
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx1 : (1 : ℝ) ≤ x) (hx : x ≤ (10 : ℝ) ^ (13 : ℕ))
    (hqx : q ≤ 100 ∨ x ≤ (10 : ℝ) ^ (12 : ℕ)),
        |psiAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x

end GoldbachRousongNumerics
