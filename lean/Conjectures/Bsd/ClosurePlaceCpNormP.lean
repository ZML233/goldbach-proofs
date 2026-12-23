import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

noncomputable section

open Conjectures.Bsd.SeedPlace

namespace Conjectures.Bsd

theorem ClosurePlaceCpNormP :
    (by
      classical
      exact
        ∀ (p : Nat.Primes),
          ‖((p.val : ℕ) : Conjectures.Bsd.SeedPlace.Cp p)‖ = (p.val : ℝ)⁻¹) := by
  intro p
  rw [show ‖((p.val : ℕ) : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(p.val : Padic p.val)‖ from by
        simpa using norm_algebraMap (Conjectures.Bsd.SeedPlace.Cp p) (p.val : Padic p.val)]
  exact Padic.norm_p

end Conjectures.Bsd
