import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

open Conjectures.Bsd.SeedPlace in
theorem Conjectures.Goldbach.BsdClosurePlaceCofiniteFinPlace : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (P : Conjectures.Bsd.SeedPlace.FinPlace K → Prop), (∀ᶠ v in Filter.cofinite, P v) ↔ ∀ᶠ p in Filter.cofinite, ∀ v : Conjectures.Bsd.SeedPlace.FinEmb K p, P ⟨p, v⟩) := by
  classical
  intro K _ _ P
  rw [Filter.eventually_cofinite, Filter.eventually_cofinite]
  constructor
  · intro h
    refine (h.image Sigma.fst).subset ?_
    intro p hp
    simp only [Set.mem_setOf_eq, not_forall] at hp
    rcases hp with ⟨v, hv⟩
    exact ⟨⟨p, v⟩, hv, rfl⟩
  · intro h
    refine (h.biUnion fun p _ =>
      Set.finite_range (fun v : FinEmb K p => (⟨p, v⟩ : FinPlace K))).subset ?_
    rintro ⟨p, v⟩ hpv
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨p, fun hall => hpv (hall v), v, rfl⟩
