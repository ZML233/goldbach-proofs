import Mathlib

theorem Conjectures.Bsd.SplitEulerProductCompletelyMultiplicative : (by classical exact ∀ (f : ℕ →*₀ ℂ), Summable (fun n => ‖f n‖) → HasProd (fun p : Nat.Primes => (1 - f p)⁻¹) (∑' n, f n)) := by
  intro f hf
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd hf
