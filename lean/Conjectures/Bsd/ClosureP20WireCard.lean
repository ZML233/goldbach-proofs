import Mathlib
import Conjectures.Bsd.ClosureExportRadcomBook2

theorem Conjectures.Bsd.ClosureP20WireCard : (∀ (n : ℕ), Nat.card (Conjectures.Bsd.SeedC02.BookData.Wire n) = 2 ^ n) := by
  exact Conjectures.Bsd.SeedC02.BookData.wire_card
