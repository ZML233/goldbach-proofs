import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceArchAbs : (by classical exact ∀ {K : Type*} [Field K] (σ : Conjectures.Bsd.SeedPlace.Arch K) (x : K), (Conjectures.Bsd.SeedPlace.Place.arch σ).abs x = ‖σ x‖) := by
  intro K _ σ x
  rfl
