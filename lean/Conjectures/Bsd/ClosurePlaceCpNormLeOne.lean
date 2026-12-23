import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNorm

noncomputable section

namespace Conjectures.Bsd

theorem ClosurePlaceCpNormLeOne :
    (by
      classical
      exact
        ∀ (p : Nat.Primes) (z : ℤ),
          ‖(z : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) := by
  intro p z
  rw [Conjectures.Bsd.ClosurePlaceCpNorm p z]
  exact Padic.norm_int_le_one _

end Conjectures.Bsd
