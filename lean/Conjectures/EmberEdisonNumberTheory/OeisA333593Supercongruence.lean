import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593Supercongruence

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://oeis.org/A333593
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence : (∀ (p A B m r : ℕ), p.Prime → 5 ≤ p → 0 < r →
      let S : ℕ → ℤ := fun n => (Finset.range (A * n + 1)).sum
        (fun k => (-1 : ℤ) ^ (n + k) * (Nat.choose (B * n + k - 1) k : ℤ) ^ 2)
      Int.ModEq ((p ^ (3 * r) : ℕ) : ℤ) (S (m * p ^ r)) (S (m * p ^ (r - 1)))) := by
  intro p A B m r hp hp5 hr
  exact Oeis.A333593.sequence_supercongruence hp hp5 A B m r hr
