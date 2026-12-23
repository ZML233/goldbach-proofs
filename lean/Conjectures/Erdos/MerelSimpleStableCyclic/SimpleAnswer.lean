import Conjectures.Erdos.MerelSimpleStableCyclic.CycSimpleLow
import Conjectures.Goldbach.Ogp15Cyclic.CycPeriod
import Conjectures.Goldbach.Ogp15Cyclic.CycTransport
import Conjectures.Erdos.MerelSimpleStableCyclic.CycDiv
import Conjectures.Erdos.MerelSimpleStableCyclic.MatSimple
import Conjectures.Erdos.MerelSimpleStableCyclic.PointSmall
import Conjectures.Erdos.MerelSimpleStableCyclic.SimpleTransfer

namespace Cyc

theorem simple_geometric : SimpleGeometricBound := by
  intro g d
  obtain ⟨B, bound⟩ := controlled_bound g d
  refine ⟨B, ?_⟩
  intro K _ _ degree A dim h h' P torsion stable
  let : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toAlgebra
  have ctrl (hn : Nontrivial A.PeriodIndex) : Controlled A.periodMap.complexStructure :=
    controlled_simple (mat_div A (point_div A h)) (mat_small A (point_small A h'))
  exact RealCyclic.descend A (bound K degree A dim ctrl) P torsion stable

theorem simple_target : SimpleTarget := simple_of_bound simple_geometric

end Cyc
