import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

-- Direct specialization of the verified BSD seed in Conjectures.Bsd.ClosureExportRadcomC04Exact3.
-- The seed supplies the complete proof of Conjectures.Bsd.SeedC03.Coh.Strong.mult_table.

theorem Conjectures.Bsd.ClosureC04StrongMultTable : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] (F : W.Strong V) (X : W.C.Radial), (F.c.table X).mult = Conjectures.Bsd.SeedC03.Sheet.Table.mult X) := by
  exact @Conjectures.Bsd.SeedC03.Coh.Strong.mult_table
