import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

noncomputable section

open Conjectures.Bsd.SeedPlace

namespace Conjectures.Bsd

theorem ClosurePlaceCpNormNatUnit :
    (by
      classical
      exact
        ∀ (p : Nat.Primes) (x : ℕ),
          ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = 1 ↔ ¬ p.val ∣ x) := by
  intro p x
  rw [show ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(x : Padic p.val)‖ from by
        simpa using norm_algebraMap (Conjectures.Bsd.SeedPlace.Cp p) (x : Padic p.val),
    Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

end Conjectures.Bsd
