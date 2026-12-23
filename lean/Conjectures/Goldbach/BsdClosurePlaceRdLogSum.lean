import Mathlib
import Conjectures.Goldbach.BsdClosurePlaceRatProductFormula
import Conjectures.Bsd.ClosurePlaceUnramDiffLogEq
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/API.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceRdLogSum : (by classical exact ∀ (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes), (∀ p, p ∉ s → Conjectures.Bsd.SeedPlace.Unram K p) → Conjectures.Bsd.SeedPlace.rdLog K = ∑ p ∈ s, Conjectures.Bsd.SeedPlace.diffLog K p) := by
  intro K _ _ s hs
  let d := NumberField.discr K
  have hf : Function.support (fun p : Nat.Primes => Real.log ‖(d : Cp p)‖) ⊆ s := by
    intro p hp
    by_contra he
    apply hp
    have h := Conjectures.Bsd.ClosurePlaceUnramDiffLogEq (K := K) (p := p) (hs p he)
    unfold diffLog at h
    have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hn)
  have h := Conjectures.Goldbach.BsdClosurePlaceRatProductFormula (d : ℚ)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ hf] at h
  unfold rdLog diffLog
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  exact congrArg (fun t : ℝ => t / (Module.finrank ℚ K : ℝ)) (eq_neg_of_add_eq_zero_left h)
