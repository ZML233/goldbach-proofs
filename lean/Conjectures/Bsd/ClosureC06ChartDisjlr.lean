import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext2

theorem Conjectures.Bsd.ClosureC06ChartDisjlr : (∀ (g : Conjectures.Bsd.SeedC06.Diagonal.Chart), Disjoint g.l g.r) := by
  intro g
  exact g.disjLR
