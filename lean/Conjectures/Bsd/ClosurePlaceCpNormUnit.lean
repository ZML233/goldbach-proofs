import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNorm

noncomputable section

namespace Conjectures.Bsd

theorem ClosurePlaceCpNormUnit :
    (by
      classical
      exact
        ∀ {p : Nat.Primes} {x : ℤ},
          ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x) := by
  intro p x
  rw [show ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(x : Padic p.val)‖ from
        Conjectures.Bsd.ClosurePlaceCpNorm p x,
    Padic.norm_intCast_eq_one_iff, isCoprime_comm,
    (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]

end Conjectures.Bsd
