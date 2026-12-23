import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08

open MeasureTheory Conjectures.Bsd.SeedC07

theorem Conjectures.Bsd.ClosureC07RotationPreserveWindow : (∀ {B : Conjectures.Bsd.SeedC07.EvalBase} {G : Conjectures.Bsd.SeedC07.QGroup} (R : Conjectures.Bsd.SeedC07.Rotation B G) (n : ℝ), MeasureTheory.MeasurePreserving (R.θ n) B.β (R.window n)) := by
  intro B G R n
  have hθ : Measurable (R.θ n) := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro p
    have hm : Measurable (fun w : B.Ω p => R.θ n ⟨p,w⟩) :=
      (Z.equivProd (G := G)).symm.continuous.measurable.comp
        ((measurable_const (a := logPrime p.val - n)).prodMk (R.measurable p))
    exact hm hs
  exact ⟨hθ, rfl⟩
