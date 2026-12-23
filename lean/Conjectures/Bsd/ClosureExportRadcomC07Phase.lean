import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase.Base
import Conjectures.Bsd.ClosureExportRadcomC07Phase.KernelDefs
import Conjectures.Bsd.ClosureExportRadcomC07Phase.Ops

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd

/-- BSD-desk C07Phase export carrier (fresh Mathlib-only statement):
multiplicativity of the quaternion norm form. Helper modules export the
C07/D/Base PhaseRF structure with Base axioms and RF morphisms, the
C07/E/KernelDefs slot/tape kernels, costs, regularity, test, separator,
interpolation and Haar predicates with their basic lemmas, and the
C07/D/Ops relabeling of Relabel/Intensity/PhaseRF. -/
theorem ClosureExportRadcomC07Phase :
    ∀ x y : Quaternion ℝ, Quaternion.normSq (x * y) = Quaternion.normSq x * Quaternion.normSq y := by
  intro x y
  exact map_mul Quaternion.normSq x y

end Conjectures.Bsd
