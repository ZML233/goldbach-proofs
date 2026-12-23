import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNorm

noncomputable section

open Conjectures.Bsd.SeedPlace
open NumberField Real

namespace Conjectures.Bsd

theorem ClosurePlaceDiffLogNonneg :
    (by
      classical
      exact
        ∀ (K : Type*) [Field K] [NumberField K] (p : Nat.Primes),
          0 ≤ Conjectures.Bsd.SeedPlace.diffLog K p) := by
  intro K _ _ p
  rw [Conjectures.Bsd.SeedPlace.diffLog]
  have hnorm : ‖(discr K : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(discr K : Padic p.val)‖ :=
    Conjectures.Bsd.ClosurePlaceCpNorm p (discr K)
  rw [hnorm]
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _))) (by positivity)

end Conjectures.Bsd
