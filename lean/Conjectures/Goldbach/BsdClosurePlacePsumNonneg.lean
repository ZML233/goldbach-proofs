import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlacePsumNonneg : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {f : Conjectures.Bsd.SeedPlace.Place K → ℝ}, (∀ v, 0 ≤ f v) → 0 ≤ Conjectures.Bsd.SeedPlace.psum f) := by
  classical
  intro K _ _ f hf
  unfold Conjectures.Bsd.SeedPlace.psum
  exact div_nonneg (finsum_nonneg (fun v => hf v)) (by positivity)
