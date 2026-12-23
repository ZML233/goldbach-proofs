import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNormLeOne
import Conjectures.Bsd.ClosurePlaceCpNormUnit

noncomputable section

open Conjectures.Bsd.SeedPlace
open NumberField

namespace Conjectures.Bsd

theorem ClosurePlaceCpNormLeOneLt :
    (by
      classical
      exact
        ∀ (p : Nat.Primes) (z : ℤ),
          ‖(z : Conjectures.Bsd.SeedPlace.Cp p)‖ < 1 ↔ (p.val : ℤ) ∣ z) := by
  intro p z
  rw [lt_iff_le_and_ne, eq_true (Conjectures.Bsd.ClosurePlaceCpNormLeOne p z), true_and,
    ne_eq, Conjectures.Bsd.ClosurePlaceCpNormUnit, not_not]

end Conjectures.Bsd
