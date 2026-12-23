import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full2b

theorem Conjectures.Bsd.ClosureC04BoxAllowanceMono : (∀ {A B : Conjectures.Bsd.SeedC04.Box}, A.h ≤ B.h → B.ell ≤ A.ell → A.allowance ≤ B.allowance) := by
  intro A B h g
  exact Conjectures.Bsd.SeedC04.Box.allowance_mono h g
