import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceFinAbs : (by classical exact ∀ {K : Type*} [Field K] (e : Conjectures.Bsd.SeedPlace.FinPlace K) (x : K), (Conjectures.Bsd.SeedPlace.Place.fin e).abs x = ‖e.2 x‖) := by
  intro K _ e x
  rfl
