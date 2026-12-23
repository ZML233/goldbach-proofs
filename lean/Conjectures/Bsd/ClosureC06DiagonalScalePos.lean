import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext4

theorem Conjectures.Bsd.ClosureC06DiagonalScalePos : (∀ (l : Finset ℕ) (i : ℕ), 0 < Conjectures.Bsd.SeedC06.Diagonal.scale l i) := by
  exact Conjectures.Bsd.SeedC06.Diagonal.scale_pos
