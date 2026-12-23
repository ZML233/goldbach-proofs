import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceCofinitePlace : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (P : Conjectures.Bsd.SeedPlace.Place K → Prop), (∀ᶠ v in Filter.cofinite, P v) ↔ ∀ᶠ v in Filter.cofinite, P (Conjectures.Bsd.SeedPlace.Place.fin v)) := by
  intro K _ _ P
  constructor
  · intro h
    have hinj : Function.Injective (Conjectures.Bsd.SeedPlace.Place.fin (K := K)) := by
      intro a b hab
      cases hab
      rfl
    exact hinj.tendsto_cofinite.eventually h
  · intro h
    rw [Filter.eventually_cofinite] at h ⊢
    refine ((Set.finite_range (Conjectures.Bsd.SeedPlace.Place.arch (K := K))).union
      (h.image Conjectures.Bsd.SeedPlace.Place.fin)).subset ?_
    intro w hw
    cases w with
    | arch σ => exact Or.inl ⟨σ, rfl⟩
    | fin v => exact Or.inr ⟨v, hw, rfl⟩
