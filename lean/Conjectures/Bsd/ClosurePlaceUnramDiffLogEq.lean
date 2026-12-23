import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNormUnit

noncomputable section

open Conjectures.Bsd.SeedPlace
open NumberField

namespace Conjectures.Bsd

theorem ClosurePlaceUnramDiffLogEq :
    (by
      classical
      exact
        ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes},
          Conjectures.Bsd.SeedPlace.Unram K p →
          Conjectures.Bsd.SeedPlace.diffLog K p = 0) := by
  intro K _ _ p h
  rw [Conjectures.Bsd.SeedPlace.diffLog]
  have hnorm : ‖(discr K : Conjectures.Bsd.SeedPlace.Cp p)‖ = 1 := by
    rw [Conjectures.Bsd.ClosurePlaceCpNormUnit (p := p) (x := discr K)]
    exact h
  rw [hnorm]
  simp

end Conjectures.Bsd
