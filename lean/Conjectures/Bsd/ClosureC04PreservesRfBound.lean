import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureC04PreservesRfBound : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} {z : ℝ}, Conjectures.Bsd.SeedC03.Coh.PreservesRF F z → ∀ {Y : W.C.RF} {K : ℝ}, Conjectures.Bsd.SeedC03.Sheet.Table.Bound Y K → (F.table Y).Bound K) := by
  intro W V hW hV F z H Y K h
  exact Conjectures.Bsd.SeedC03.Coh.PreservesRF.bound H h
