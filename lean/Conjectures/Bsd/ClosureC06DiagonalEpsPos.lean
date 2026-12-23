import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext4

theorem Conjectures.Bsd.ClosureC06DiagonalEpsPos : (∀ (i : ℕ), 0 < Conjectures.Bsd.SeedC06.Diagonal.eps i) := by
  exact Conjectures.Bsd.SeedC06.Diagonal.eps_pos
