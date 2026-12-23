import Mathlib
import Conjectures.Bsd.ClosureExportRadcomBook2

-- Direct specialization of the verified BSD seed in Conjectures.Bsd.ClosureExportRadcomBook2.
-- The seed supplies the complete proof of Conjectures.Bsd.SeedC02.BookData.Binary.pi.

theorem Conjectures.Bsd.ClosureP20BinaryPi : (∀ {α : Type*} {β : α → Type*} [Finite α], (∀ (i : α), Conjectures.Bsd.SeedC02.BookData.Binary (β i)) → Conjectures.Bsd.SeedC02.BookData.Binary ((i : α) → β i)) := by
  exact @Conjectures.Bsd.SeedC02.BookData.Binary.pi
