import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Quaternion

namespace Conjectures.Bsd.SeedC07

namespace Z
variable {G : QGroup}

lemma continuous_t : Continuous (t : Z G → ℝ) :=
  Z.equivProd.continuous.fst

lemma continuous_g : Continuous (g : Z G → G) :=
  Z.equivProd.continuous.snd

lemma measurable_t : Measurable (t : Z G → ℝ) := continuous_t.measurable

lemma measurable_g : Measurable (g : Z G → G) := continuous_g.measurable

end Z

variable (G : QGroup)

lemma kappa_fromProd :
    MeasurePreserving Z.equivProd.symm ((volume : Measure ℝ).prod (QGroup.haar G)) (kappa G) :=
  ⟨Z.equivProd.symm.continuous.measurable, rfl⟩

lemma kappa_toProd :
    MeasurePreserving Z.equivProd (kappa G) ((volume : Measure ℝ).prod (QGroup.haar G)) :=
  MeasurePreserving.symm (Z.equivProd (G := G)).symm.toHomeomorph.toMeasurableEquiv (kappa_fromProd G)

lemma kappa_time :
    MeasurePreserving Z.t (kappa G) (volume : Measure ℝ) := by
  have h := measurePreserving_fst.comp (kappa_toProd G)
  convert h using 1
  funext z
  rfl

end Conjectures.Bsd.SeedC07
