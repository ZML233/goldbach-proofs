import Mathlib

theorem Conjectures.Bsd.SplitEulerProductHasProd : (by classical exact ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → Summable (fun n => ‖f n‖) → HasProd (fun p : Nat.Primes => ∑' e, f (p ^ e)) (∑' n, f n)) := by
  classical
  intro f hf hsum
  exact hf.eulerProduct_hasProd hsum
