import Conjectures.Goldbach.FcxValues.EightP15
import Conjectures.Goldbach.FcxValues.EightP16
import Conjectures.Goldbach.FcxValues.EightP23

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Goldbach.FctCube8.
-/

/- FctCube8FinalDirect -/
section Bundled_FctCube8FinalDirect

theorem CombinedBound.eight : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 8) := by
  classical
  have h7 := @FctCube8.K12.ranks_given_three _ (@FctCube8.C31.ThreeOps.via_ops) _
    (Or.inl rfl) (@FctCube8.K12.primary_cut7) (@FctCube8.K12.dual_cut7)
  have h9 := @FctCube8.K12.ranks_given_three _ (@FctCube8.C31.ThreeOps.via_ops) _
    (Or.inr rfl) (@FctCube8.K12.primary_cut9) (@FctCube8.K12.dual_cut9)
  exact FctCube8.cube8_of_cross_ranks ⟨h7.1,h7.2.1⟩ ⟨h9.1,h9.2.1⟩

end Bundled_FctCube8FinalDirect
