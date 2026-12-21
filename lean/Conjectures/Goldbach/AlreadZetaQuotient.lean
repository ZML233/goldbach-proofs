import Mathlib
import Conjectures.Goldbach.AlreadZetaCompositumC4

/-
SPDX-License-Identifier: Apache-2.0
Consequence of Conjectures.Goldbach.AlreadZetaCompositumC4 (verified by yuukiyuri-code): the joint theorem
Goldbach.Carry.Cyc.Fiber.joint_of_net_lower of that module has this statement as one of its components.
-/

theorem Conjectures.Goldbach.AlreadZetaQuotient : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
          ∀ s : ℂ, 1 < s.re → g s * NumberField.dedekindZeta k s = NumberField.dedekindZeta K s) := by
  exact (Goldbach.Carry.Cyc.Fiber.joint_of_net_lower
    (Goldbach.Carry.Cyc.Fiber.Assembly.grid_lower Goldbach.Arithmetic.Diagonal.grid_paid)).2.2
