import Mathlib
import Conjectures.Goldbach.BsdClosurePlaceRatProductFormula
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Wild.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace

namespace LogMass

theorem budget {ι : Type*} (f : ι → ℝ) {M : ℝ} (hM : 0 < M)
    (h : ∀ i, f i ≤ 0) (ht : M + ∑ᶠ i, f i = 0) (s : Finset ι) :
    -(∑ i ∈ s, f i) ≤ M := by
  classical
  have hf : (Function.support f).Finite := by
    by_contra hinf
    rw [finsum_of_infinite_support hinf, add_zero] at ht
    exact hM.ne' ht
  let t := s ∪ hf.toFinset
  have he : Function.support f ⊆ ↑t := by
    intro i hi
    exact Finset.mem_union.mpr (.inr (hf.mem_toFinset.mpr hi))
  rw [finsum_eq_sum_of_support_subset f he] at ht
  have hle : (∑ i ∈ t, f i) ≤ ∑ i ∈ s, f i :=
    Finset.sum_le_sum_of_subset_of_nonpos Finset.subset_union_left (fun i _ _ => h i)
  linarith

end LogMass

theorem Conjectures.Goldbach.BsdClosurePlaceNatLogSum : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {n : ℕ}, n ≠ 0 → ∀ (s : Finset Nat.Primes), - (∑ p ∈ s, Real.log ‖(n : Conjectures.Bsd.SeedPlace.Cp p)‖) ≤ Real.log n) := by
  intro K _ _ n hn s
  by_cases he : n = 1
  · subst n
    simp
  have hp : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  apply LogMass.budget _ (Real.log_pos hp) _ _ s
  · intro p
    exact Real.log_nonpos (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one (Cp p) n)
  · have h := Conjectures.Goldbach.BsdClosurePlaceRatProductFormula (n : ℚ)
    simpa only [Rat.cast_natCast, Nat.abs_cast] using h
