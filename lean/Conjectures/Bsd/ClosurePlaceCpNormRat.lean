import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

noncomputable section

open Conjectures.Bsd.SeedPlace

namespace Conjectures.Bsd

theorem ClosurePlaceCpNormRat :
    (by
      classical
      exact
        ∀ (p : Nat.Primes) (x : ℚ),
          ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(x : Padic p.val)‖) := by
  intro p x
  simpa using norm_algebraMap (Conjectures.Bsd.SeedPlace.Cp p) (x : Padic p.val)

end Conjectures.Bsd
