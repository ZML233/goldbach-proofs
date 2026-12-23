import Mathlib
import Conjectures.Bsd.ClosureExportRadcomBook2

-- Direct specialization of the verified BSD seed in Conjectures.Bsd.ClosureExportRadcomBook2.
-- The seed supplies the complete proof of Conjectures.Bsd.SeedC02.BookData.Binary.prod.

theorem Conjectures.Bsd.ClosureP20BinaryProd : (∀ {α : Type*} {β : Type*}, Conjectures.Bsd.SeedC02.BookData.Binary α → Conjectures.Bsd.SeedC02.BookData.Binary β → Conjectures.Bsd.SeedC02.BookData.Binary (α × β)) := by
  exact @Conjectures.Bsd.SeedC02.BookData.Binary.prod
