import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext4

theorem Conjectures.Bsd.ClosureC06HmatDetpNonneg : (∀ {ι : Type} [Finite ι] (A : Conjectures.Bsd.SeedC03.HMat ι), 0 ≤ A.detP) := by
  exact fun A => Conjectures.Bsd.SeedC03.HMat.detP_nonneg A
