import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

open Conjectures.Bsd.SeedPlace in
theorem Conjectures.Goldbach.BsdClosurePlacePsumSplit : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {f : Conjectures.Bsd.SeedPlace.Place K → ℝ}, (∀ᶠ v in Filter.cofinite, f v = 0) → Conjectures.Bsd.SeedPlace.psum f = ((∑ σ : Conjectures.Bsd.SeedPlace.Arch K, f (Conjectures.Bsd.SeedPlace.Place.arch σ)) + ∑ᶠ p : Nat.Primes, ∑ v : Conjectures.Bsd.SeedPlace.FinEmb K p, f (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v⟩)) / (Module.finrank ℚ K : ℝ)) := by
  classical
  intro K _ _ f hf
  unfold Conjectures.Bsd.SeedPlace.psum
  congr 1
  have hinj_fin : Function.Injective (Place.fin (K := K)) := by
    intro a b h
    cases h
    rfl
  have hf_fin : ({v : FinPlace K | ¬ f (Place.fin v) = 0} : Set (FinPlace K)).Finite :=
    Filter.eventually_cofinite.mp (hinj_fin.tendsto_cofinite.eventually hf)
  have hf_p : ({p : Nat.Primes | ∃ v : FinEmb K p, f (Place.fin ⟨p, v⟩) ≠ 0} : Set Nat.Primes).Finite := by
    refine (hf_fin.image Sigma.fst).subset ?_
    intro p ⟨v, hv⟩
    exact ⟨⟨p, v⟩, hv, rfl⟩
  let sp : Finset Nat.Primes := hf_p.toFinset
  let s : Finset (FinPlace K) := sp.sigma fun p => (Finset.univ : Finset (FinEmb K p))
  have hs_zero : ∀ v : FinPlace K, v ∉ s → f (Place.fin v) = 0 := by
    rintro ⟨p, v⟩ hnot
    have hpnot : p ∉ sp := by
      intro hps
      exact hnot (Finset.mem_sigma.mpr ⟨hps, Finset.mem_univ v⟩)
    have hp_all : ¬ ∃ w : FinEmb K p, f (Place.fin ⟨p, w⟩) ≠ 0 := by
      simpa [sp] using hpnot
    push_neg at hp_all
    exact hp_all v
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
        exact hw (hs_zero v hnot)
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
    exact Finset.sum_image fun σ₁ _ σ₂ _ h => by cases h; rfl
  have hsumB : (∑ w ∈ B, f w) =
      ∑ p ∈ sp, ∑ v : FinEmb K p, f (Place.fin ⟨p, v⟩) := by
    dsimp [B]
    rw [Finset.sum_image fun v₁ _ v₂ _ h => by cases h; rfl]
    dsimp [s]
    exact Finset.sum_sigma sp (fun p => (Finset.univ : Finset (FinEmb K p)))
      (fun x => f (Place.fin x))
  have hsumP : (∑ᶠ p : Nat.Primes, ∑ v : FinEmb K p, f (Place.fin ⟨p, v⟩)) =
      ∑ p ∈ sp, ∑ v : FinEmb K p, f (Place.fin ⟨p, v⟩) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro p hp
    rw [Function.mem_support] at hp
    rw [Finset.mem_coe]
    by_contra hpnot
    apply hp
    refine Finset.sum_eq_zero fun v _ => ?_
    exact hs_zero ⟨p, v⟩ fun hmem => hpnot (Finset.mem_sigma.mp hmem).1
  rw [hsumA, hsumB, hsumP]
