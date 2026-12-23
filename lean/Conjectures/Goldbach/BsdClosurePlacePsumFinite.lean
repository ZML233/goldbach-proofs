import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Basic.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace
namespace PlaceDecomposition

lemma grouped {K : Type*} [Field K] [NumberField K] {M : Type*} [AddCommMonoid M]
    (f : Place K → M) (s : Finset Nat.Primes)
    (hz : ∀ p, p ∉ s → ∀ v : FinEmb K p, f (.fin ⟨p,v⟩) = 0) :
    (∑ᶠ v, f v) = (∑ σ : Arch K, f (.arch σ)) +
      ∑ p ∈ s, ∑ v : FinEmb K p, f (.fin ⟨p,v⟩) := by
  classical
  let a : Arch K ↪ Place K := ⟨Place.arch, fun _ _ => Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨Place.fin, fun _ _ => Place.fin.inj⟩
  let A := Finset.univ.map a
  let B := (s.sigma (fun p => (Finset.univ : Finset (FinEmb K p)))).map b
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro q hq hb
    obtain ⟨σ, _, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp hb
    change Place.fin e = Place.arch σ at he
    contradiction
  have hs : Function.support f ⊆ (↑(A ∪ B) : Set (Place K)) := by
    intro q hq
    apply Finset.mem_union.mpr
    cases q with
    | arch σ => exact .inl (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩)
    | fin e =>
      obtain ⟨p,v⟩ := e
      have hp : p ∈ s := by
        by_contra h
        exact hq (hz p h v)
      exact .inr (Finset.mem_map.mpr ⟨⟨p,v⟩, Finset.mem_sigma.mpr ⟨hp,Finset.mem_univ _⟩,rfl⟩)
  rw [finsum_eq_sum_of_support_subset f hs, Finset.sum_union hd]
  unfold A B
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_sigma]
  rfl

end PlaceDecomposition


theorem Conjectures.Goldbach.BsdClosurePlacePsumFinite : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {f : Conjectures.Bsd.SeedPlace.Place K → ℝ} (s : Finset Nat.Primes), (∀ p, p ∉ s → ∀ v : Conjectures.Bsd.SeedPlace.FinEmb K p, f (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v⟩) = 0) → Conjectures.Bsd.SeedPlace.psum f = ((∑ σ : Conjectures.Bsd.SeedPlace.Arch K, f (Conjectures.Bsd.SeedPlace.Place.arch σ)) + ∑ p ∈ s, ∑ v : Conjectures.Bsd.SeedPlace.FinEmb K p, f (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v⟩)) / (Module.finrank ℚ K : ℝ)) := by
  intro K _ _ f s hs
  unfold psum
  rw [PlaceDecomposition.grouped f s hs]
