import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A012StepDrop
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A013Vertical

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.StepDrop.Top
/-! # A top quotient with a controlled adapted basis -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module

namespace ArrayChowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)

theorem top_model {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (f : ℕ) (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s+1)) s f),
      Q.filtration = D.filtration.quotientTop ∧
      Q.lattice = D.lattice.map
        (D.filtration.quotientStepHom (D.filtration.layerIdeal (s+1)) le_rfl) ∧
      Q.GeometryComplexityLE ((p+3)^11) ∧
      MatrixBound D Q (topProjection D.filtration).toLinearMap ((p+3)^11) ∧
      ∃ w : Fin f → ℕ, ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i}) := by
  classical
  obtain ⟨A⟩ := ArrayChowla.Adapted.exists_control D hp hD
  let I := D.filtration.layerIdeal (s+1)
  let S := {i | s+1 ≤ A.weight i}
  have hspan : I.toSubmodule = Submodule.span ℚ (A.basis '' S) := A.layers (s+1)
  let Q := D.filtration.coordinateQuotientModel A.basis A.weight A.layers I
    (t := s) le_rfl S hspan D.lattice A.grid A.grid_pos A.inner A.outer
  refine ⟨_,Q,rfl,rfl,?_,?_,quotientFinWeight A.weight S,?_⟩
  · exact D.filtration.coordinateQuotientModel_geometry A.basis A.weight A.layers I
      (t := s) le_rfl S hspan D.lattice A.grid A.grid_pos A.inner A.outer
      (by positivity) (by simpa only [Fintype.card_fin] using A.geometry.1)
      A.geometry.2.1 A.bracket
  · intro i j
    change rationalLogHeight ((quotientFinBasis A.basis I S hspan).repr
      (I.toSubmodule.mkQ (D.basis i)) j) ≤ _
    rw [quotientFinBasis, Basis.repr_reindex_apply,
      supportedQuotientBasis_repr_mk A.basis I.toSubmodule S hspan]
    exact (A.backward_height i _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  · exact D.filtration.quotientFinBasis_layers A.basis A.weight A.layers I le_rfl S hspan

end ArrayChowla.StepDrop
end
end
