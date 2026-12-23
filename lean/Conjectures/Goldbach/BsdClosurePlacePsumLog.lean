import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePsumFinite
import Conjectures.Goldbach.BsdClosurePlaceCofiniteLog
import Conjectures.Goldbach.BsdClosurePlaceRatProductFormula
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Product.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

namespace AdelicTransfer

theorem collapse {ι : Type*} {M : ι → Type*} [∀ i, Fintype (M i)]
    (s : Finset ι) (f : ∀ i, M i → ℝ) (hz : ∀ i, i ∉ s → ∀ t, f i t = 0)
    (g : ι → ℝ) (he : ∀ i, (∑ t, f i t) = g i) :
    (∑ i ∈ s, ∑ t, f i t) = ∑ᶠ i, g i := by
  have hs : Function.support g ⊆ (↑s : Set ι) := by
    intro p hp
    by_contra h
    exact hp ((he p).symm.trans (Finset.sum_eq_zero (fun v _ => hz p h v)))
  exact (Finset.sum_congr rfl (fun i _ => he i)).trans
    (finsum_eq_sum_of_support_subset g hs).symm

end AdelicTransfer

open Conjectures.Bsd.SeedPlace
namespace PlaceDecomposition


lemma log_at_arch {K : Type*} [Field K] [NumberField K] (x : K) :
    (∑ σ : Arch K, Real.log ((Place.arch σ).abs x)) =
      Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  change (∑ σ : K →+* ℂ, Real.log ‖σ x‖) = _
  rw [Conjectures.Bsd.ClosureSeedPlace K ℂ x]
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

end PlaceDecomposition

open Conjectures.Bsd.SeedPlace
namespace PlaceDecomposition

lemma log_at_fin₂ {K : Type*} [Field K] [NumberField K] (x : K) (p : Nat.Primes) :
    (∑ v : FinEmb K p, Real.log ‖v x‖) =
      Real.log ‖((Algebra.norm ℚ x : ℚ) : Cp p)‖ := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  have hn : ∀ v ∈ (Finset.univ : Finset (FinEmb K p)), ‖v x‖ ≠ 0 :=
    fun v _ => norm_ne_zero_iff.mpr ((map_ne_zero v).mpr hx)
  rw [← Real.log_prod hn, ← norm_prod, prod_embeddings K (Cp p) x]

end PlaceDecomposition


theorem Conjectures.Goldbach.BsdClosurePlacePsumLog : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (x : K), Conjectures.Bsd.SeedPlace.psum (fun v => Real.log ((Conjectures.Bsd.SeedPlace.Place.abs v) x)) = 0) := by
  classical
  intro K _ _ x
  obtain ⟨s,hs⟩ := PlaceDecomposition.zero_above x
  let f : Place K → ℝ := fun v => Real.log (v.abs x)
  have hi := AdelicTransfer.collapse (M := FinEmb K) s
    (fun p v => Real.log ‖v x‖) hs
    (fun p => Real.log ‖((Algebra.norm ℚ x : ℚ) : Cp p)‖)
    (PlaceDecomposition.log_at_fin₂ x)
  have hz : (∑ᶠ v, f v) = 0 :=
    (PlaceDecomposition.grouped f s hs).trans
      ((congrArg₂ (· + ·) (PlaceDecomposition.log_at_arch x) hi).trans (Conjectures.Goldbach.BsdClosurePlaceRatProductFormula _))
  change (∑ᶠ v, f v) / (Module.finrank ℚ K : ℝ) = 0
  rw [hz, zero_div]
