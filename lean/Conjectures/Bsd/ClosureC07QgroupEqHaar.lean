import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08

open MeasureTheory Conjectures.Bsd.SeedC07

theorem Conjectures.Bsd.ClosureC07QgroupEqHaar : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} (μ : MeasureTheory.Measure G) [μ.IsMulLeftInvariant] [MeasureTheory.IsProbabilityMeasure μ], μ = G.haar) := by
  intro G μ _ _
  unfold QGroup.haar
  simpa using Measure.haarMeasure_unique μ
    (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)
