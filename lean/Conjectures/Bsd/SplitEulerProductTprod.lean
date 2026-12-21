import Mathlib

theorem Conjectures.Bsd.SplitEulerProductTprod : (by classical exact ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → Summable (fun n => ‖f n‖) → (∏' p : Nat.Primes, ∑' e, f (p ^ e)) = ∑' n, f n) := by
  intro f hmul hsum
  exact EulerProduct.eulerProduct_tprod hmul.1 (fun h => hmul.2 h) hsum f.map_zero
