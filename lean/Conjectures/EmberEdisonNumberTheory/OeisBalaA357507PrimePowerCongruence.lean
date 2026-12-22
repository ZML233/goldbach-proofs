import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisBalaA357507PrimePowerCongruence.BalaA357507PrimePowers

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://oeis.org/A357507
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaA357507PrimePowerCongruence : 
  let W : ℕ → ℕ := fun n => (Finset.range (n + 1)).sum
      (fun k => (Nat.choose n k * Nat.choose (n + k) k) ^ 2)
    let a : ℕ → ℕ := fun n => W n ^ 5 * W (n - 1) ^ 7
    ∀ (p r : ℕ), p.Prime → 5 ≤ p → 2 ≤ r →
      Nat.ModEq (p ^ (3 * r + 3)) (a (p ^ r)) (a (p ^ (r - 1))) := by
  dsimp only
  intro p r hp h5 hr
  exact Oeis.Bala.a357507_prime_power_congruence hp h5 hr
