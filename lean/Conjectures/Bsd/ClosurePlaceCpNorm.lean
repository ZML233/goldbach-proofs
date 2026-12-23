import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

noncomputable section

namespace Conjectures.Bsd

theorem ClosurePlaceCpNorm :
    (by
      classical
      exact
        ∀ (p : Nat.Primes) (x : ℤ),
          ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(x : Padic p.val)‖) := by
  intro p x
  simpa using norm_algebraMap (Conjectures.Bsd.SeedPlace.Cp p) (x : Padic p.val)

end Conjectures.Bsd
