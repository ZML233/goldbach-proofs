import Conjectures.Goldbach.Ogp15Cyclic.CycPeriod
import Conjectures.Goldbach.Ogp15Cyclic.CycTransport
import Conjectures.Goldbach.Ogp15Cyclic.MatScalar
import Conjectures.Goldbach.Ogp15Cyclic.CycScalar
import Conjectures.Goldbach.Ogp15Cyclic.FullTransfer

namespace Cyc

theorem full_geometric : FullGeometricBound := by
  intro g d
  obtain ⟨B, bound⟩ := controlled_bound g d
  refine ⟨B, ?_⟩
  intro K _ _ degree A dim h P torsion stable
  let : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toAlgebra
  have ctrl (hn : Nontrivial A.PeriodIndex) : Controlled A.periodMap.complexStructure :=
    (mat_scalar A (point_scalar A h)).controlled
  exact RealCyclic.descend A (bound K degree A dim ctrl) P torsion stable

theorem full_target : Target := target_of_bound full_geometric
theorem strong_target : StrongTarget := strong_of_bound full_geometric

end Cyc
