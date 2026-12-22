import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiArithmeticGroupsCongruenceTorsion.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ArithmeticGroups/Congruence.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiArithmeticGroupsCongruenceTorsion : (∀ (M : Type) [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M]
      [Module.IsTorsionFree ℤ M] (f : Module.End ℤ M) (N k : ℕ),
      3 ≤ N → (∀ x : M, ∃ y : M, f x - x = N • y) → 0 < k →
      f ^ k = 1 → f = 1) := by
  intro M _ _ _ _ f N k hN hcong hk hpow
  exact OAI.NumberTheory.ArithmeticGroups.Congruence.Level.finite_lattice_congruence_torsion
    f N hN hcong k hk hpow
