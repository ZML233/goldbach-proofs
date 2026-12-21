import Mathlib

theorem Conjectures.Bsd.SplitEulerProductGeneralTprod : (by classical exact ∀ (f : ℕ → ℂ), f 1 = 1 → (∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n) → Summable (fun n => ‖f n‖) → f 0 = 0 → (∏' p : Nat.Primes, ∑' e, f (p ^ e)) = ∑' n, f n) := by
  classical
  intro f hOne hMul hSum hZero
  exact EulerProduct.eulerProduct_tprod hOne hMul hSum hZero
