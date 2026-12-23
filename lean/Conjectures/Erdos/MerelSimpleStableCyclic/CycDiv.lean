import Conjectures.Erdos.MerelSimpleStableCyclic.CycSimpleCrit
import Conjectures.Erdos.MerelSimpleStableCyclic.GroupImage

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj

variable {K : Type} [Field K]

theorem no_small_change (A : AbelianVariety K) (h : GeoSimple A) :
    DivCase.NoSmall (changeField A (AlgebraicClosure K)) := by
  rintro ⟨Y,i,hp,hs,hc,h1,h2,hm,hi⟩
  exact no_small_witness A h Y i hp hs hc h1 h2 hm hi

theorem point_div [NumberField K] [Algebra K ℂ] (A : AbelianVariety K) (h : GeoSimple A) :
    PointDiv A := by
  let j : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) ℂ := j.toAlgebra
  let _ : IsScalarTower K (AlgebraicClosure K) ℂ :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  apply point_div_criterion A
  intro B w hw
  exact DivCase.zero_or_surjective B (no_small_change A h) w (algebraMap (AlgebraicClosure K) ℂ)

end Cyc
end
