import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC05Ext

theorem Conjectures.Bsd.ClosureC05PermSignvalMulSelf : (∀ (x : ZMod 2), Conjectures.Bsd.SeedC05.PermCharge.signVal x * Conjectures.Bsd.SeedC05.PermCharge.signVal x = 1) := by
  exact Conjectures.Bsd.SeedC05.PermCharge.signVal_mul_self
