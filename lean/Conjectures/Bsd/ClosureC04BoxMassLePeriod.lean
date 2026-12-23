import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full2b

-- Direct specialization of the verified BSD seed in Conjectures.Bsd.ClosureExportRadcomC04Full2b.
-- The seed supplies the complete proof of Conjectures.Bsd.SeedC04.Box.mass_le_period.

theorem Conjectures.Bsd.ClosureC04BoxMassLePeriod : (∀ {B : Conjectures.Bsd.SeedC04.Box} (p : Nat.Primes), B.mass ≤ B.h * Conjectures.Bsd.SeedC07.logPrime p) := by
  exact @Conjectures.Bsd.SeedC04.Box.mass_le_period
