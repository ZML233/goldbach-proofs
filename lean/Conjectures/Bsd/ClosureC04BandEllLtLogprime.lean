import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full2b

theorem Conjectures.Bsd.ClosureC04BandEllLtLogprime : (∀ (I : Conjectures.Bsd.SeedC04.Band) (p : Nat.Primes), I.ell < Conjectures.Bsd.SeedC07.logPrime p) := by
  intro I p
  exact Conjectures.Bsd.SeedC04.Band.ell_lt_logPrime I p
