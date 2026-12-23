import Mathlib
import Conjectures.Bsd.ClosureExportRadcomBook2

-- Direct specialization of the verified BSD seed in Conjectures.Bsd.ClosureExportRadcomBook2.
-- The seed supplies the complete proof of Conjectures.Bsd.SeedC02.BookData.wire_eq.

theorem Conjectures.Bsd.ClosureP20WireEq : (∀ {n m : ℕ} (g : Conjectures.Bsd.SeedC02.BookData.Wire n ≃ Conjectures.Bsd.SeedC02.BookData.Wire m), n = m) := by
  exact @Conjectures.Bsd.SeedC02.BookData.wire_eq
