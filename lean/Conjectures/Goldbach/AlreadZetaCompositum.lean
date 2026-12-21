import Mathlib
import Conjectures.Goldbach.AlreadZetaCompositumC4

/-
SPDX-License-Identifier: Apache-2.0
Consequence of Conjectures.Goldbach.AlreadZetaCompositumC4 (verified by yuukiyuri-code): the joint theorem
Goldbach.Carry.Cyc.Fiber.joint_of_net_lower of that module has this statement as one of its components.
-/

theorem Conjectures.Goldbach.AlreadZetaCompositum : (by
  classical
  exact
    ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
        [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
          ∀ s : ℂ, 1 < s.re →
            g s * (NumberField.dedekindZeta K s * NumberField.dedekindZeta M s) = NumberField.dedekindZeta ↥(K ⊔ M) s * NumberField.dedekindZeta ↥(K ⊓ M) s) := by
  exact (Goldbach.Carry.Cyc.Fiber.joint_of_net_lower
    (Goldbach.Carry.Cyc.Fiber.Assembly.grid_lower Goldbach.Arithmetic.Diagonal.grid_paid)).2.1
