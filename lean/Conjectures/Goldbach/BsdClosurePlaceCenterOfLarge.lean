import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePsumLog
import Conjectures.Goldbach.BsdClosurePlaceCofiniteLog
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Split.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace
namespace PlaceBalance

/-- A large place forces a small one, outside every prescribed family
    of places where the absolute value is at least one. -/
theorem small_outside {K : Type*} [Field K] [NumberField K] (x : K)
    (hfin : ∀ᶠ v : Place K in Filter.cofinite, Real.log (v.abs x) = 0)
    (hp : psum (fun v => Real.log (v.abs x)) = 0)
    (h : ∃ v : Place K, 1 < v.abs x) (T : Set (Place K))
    (ht : ∀ v ∈ T, 1 ≤ v.abs x) :
    ∃ v : Place K, v ∉ T ∧ v.abs x < 1 := by
  by_contra! hn
  obtain ⟨w,hw⟩ := h
  have pos : 0 < ∑ᶠ v : Place K, Real.log (v.abs x) :=
    finsum_pos (fun v => Real.log_nonneg (by
      by_cases hv : v ∈ T
      · exact ht v hv
      · exact hn v hv)) ⟨w,Real.log_pos hw⟩ (Filter.eventually_cofinite.mp hfin)
  have hm : (0 : ℝ) < Module.finrank ℚ K :=
    by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  exact (div_pos pos hm).ne hp.symm

end PlaceBalance

theorem Conjectures.Goldbach.BsdClosurePlaceCenterOfLarge : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (x : NumberField.RingOfIntegers K), (∀ σ : Conjectures.Bsd.SeedPlace.Arch K, 1 < ‖σ x‖) → ∃ (p : Nat.Primes) (v : Conjectures.Bsd.SeedPlace.FinEmb K p), ‖v x‖ < 1) := by
  intro K _ _ x hx
  have ha : Nonempty (Arch K) := inferInstance
  obtain ⟨σ⟩ := ha
  obtain ⟨v,hv,h⟩ := PlaceBalance.small_outside (x : K)
    (Conjectures.Goldbach.BsdClosurePlaceCofiniteLog (x : K))
    (Conjectures.Goldbach.BsdClosurePlacePsumLog (x : K))
    ⟨Place.arch σ, hx σ⟩ (Set.range Place.arch) (by
      rintro _ ⟨τ,rfl⟩
      exact (hx τ).le)
  cases v with
  | arch τ => exact False.elim (hv ⟨τ,rfl⟩)
  | fin e =>
    rcases e with ⟨p,v⟩
    change ‖v (x : K)‖ < 1 at h
    exact ⟨p,v,h⟩
