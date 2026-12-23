import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlacePsumAdd : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {f g : Conjectures.Bsd.SeedPlace.Place K → ℝ}, (∀ᶠ v in Filter.cofinite, f v = 0) → (∀ᶠ v in Filter.cofinite, g v = 0) → Conjectures.Bsd.SeedPlace.psum (fun v => f v + g v) = Conjectures.Bsd.SeedPlace.psum f + Conjectures.Bsd.SeedPlace.psum g) := by
  classical
  intro K _ _ f g hf hg
  rw [Conjectures.Bsd.SeedPlace.psum, finsum_add_distrib hf hg, add_div]
  rfl
