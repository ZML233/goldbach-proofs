import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

open Conjectures.Bsd.SeedPlace in
theorem Conjectures.Goldbach.BsdClosurePlacePsumFiniteBasic : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {f : Conjectures.Bsd.SeedPlace.Place K → ℝ} (s : Finset (Conjectures.Bsd.SeedPlace.FinPlace K)), (∀ v, v ∉ s → f (Conjectures.Bsd.SeedPlace.Place.fin v) = 0) → Conjectures.Bsd.SeedPlace.psum f = ((∑ σ : Conjectures.Bsd.SeedPlace.Arch K, f (Conjectures.Bsd.SeedPlace.Place.arch σ)) + ∑ v ∈ s, f (Conjectures.Bsd.SeedPlace.Place.fin v)) / (Module.finrank ℚ K : ℝ)) := by
  classical
  intro K _ _ f s hs
  unfold Conjectures.Bsd.SeedPlace.psum
  congr 1
  let A : Finset (Place K) := (Finset.univ : Finset (Arch K)).image Place.arch
  let B : Finset (Place K) := s.image Place.fin
  have hsupp : Function.support f ⊆ ((A ∪ B : Finset (Place K)) : Set (Place K)) := by
    intro w hw
    rw [Function.mem_support] at hw
    rw [Finset.mem_coe, Finset.mem_union]
    cases w with
    | arch σ =>
      exact Or.inl (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)
    | fin v =>
      have hvs : v ∈ s := by
        by_contra hnot
        exact hw (hs v hnot)
      exact Or.inr (Finset.mem_image.mpr ⟨v, hvs, rfl⟩)
  rw [finsum_eq_sum_of_support_subset f hsupp]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rcases Finset.mem_image.mp hwA with ⟨σ, _, rfl⟩
    rcases Finset.mem_image.mp hwB with ⟨v, _, heq⟩
    cases heq
  rw [Finset.sum_union hdisj]
  have hsumA : (∑ w ∈ A, f w) = ∑ σ : Arch K, f (Place.arch σ) := by
    dsimp [A]
    refine Finset.sum_image fun σ₁ _ σ₂ _ h => ?_
    cases h
    rfl
  have hsumB : (∑ w ∈ B, f w) = ∑ v ∈ s, f (Place.fin v) := by
    dsimp [B]
    refine Finset.sum_image fun v₁ _ v₂ _ h => ?_
    cases h
    rfl
  rw [hsumA, hsumB]
