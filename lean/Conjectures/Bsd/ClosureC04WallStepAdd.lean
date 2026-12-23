import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full

-- Direct specialization of the verified BSD seed in Conjectures.Bsd.ClosureExportRadcomC04Full.
-- The seed supplies the complete proof of Conjectures.Bsd.SeedC04.WallDom.Closed.step_add.

theorem Conjectures.Bsd.ClosureC04WallStepAdd : (∀ {D : Conjectures.Bsd.SeedC04.WallDom} {J : Type} {p q : Conjectures.Bsd.SeedC04.Wall J}, D.Closed → D.Step p → D.Step q → D.Step (p + q)) := by
  exact @Conjectures.Bsd.SeedC04.WallDom.Closed.step_add
