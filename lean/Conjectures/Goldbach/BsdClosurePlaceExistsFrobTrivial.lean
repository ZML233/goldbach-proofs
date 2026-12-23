import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePadFrobUnique
import Conjectures.Goldbach.BsdClosurePlacePadExistsSplit
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Split.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace NumberField
namespace FrobeniusTransport
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

/-- It is enough to check compatibility with the residue labelling on integers,
    with values in an arbitrary commutative ring. -/
theorem identify {R : Type*} [CommRing R] (h : Unram K p) (v : FinEmb K p)
    (ρ : 𝓞 K →+* R) (repr : R → Cp p)
    (close : ∀ x : 𝓞 K, ‖v x - repr (ρ x)‖ < 1) (σ : Gal(K/ℚ))
    (act : ∀ x : 𝓞 K, ρ (σ • x) = (ρ x) ^ p.val) :
    frobeniusAt v = σ := by
  symm
  apply Conjectures.Goldbach.BsdClosurePlacePadFrobUnique h
  apply padCongr_ext (w := v.comp σ) (v := v) p.property.ne_zero
  intro x
  have hi := close (σ • x)
  have hj := close (x ^ p.val)
  rw [act] at hi
  rw [map_pow] at hj
  change ‖v ((x : K) ^ p.val) - repr (ρ x ^ p.val)‖ < 1 at hj
  rw [map_pow] at hj
  change ‖v (↑(σ • x : 𝓞 K)) - v x ^ p.val‖ < 1
  rw [← sub_add_sub_cancel _ (repr (ρ x ^ p.val)) _]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hi ?_)
  rwa [norm_sub_rev]

end FrobeniusTransport


theorem Conjectures.Goldbach.BsdClosurePlaceExistsFrobTrivial : (by classical exact ∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ), ∃ p : Nat.Primes, n < p.val ∧ ∃ v : Conjectures.Bsd.SeedPlace.FinEmb K p, Conjectures.Bsd.SeedPlace.frobeniusAt v = 1) := by
  intro K _ _ _ n
  obtain ⟨p,hp,v,ρ,hρ⟩ := Conjectures.Goldbach.BsdClosurePlacePadExistsSplit K
    (max n (NumberField.discr K).natAbs)
  obtain ⟨hn,hd⟩ := max_lt_iff.mp hp
  have hu : Unram K p := by
    intro hdiv
    have hl := Int.natAbs_le_of_dvd_ne_zero hdiv (NumberField.discr_ne_zero K)
    rw [Int.natAbs_natCast] at hl
    exact hd.not_ge hl
  refine ⟨p,hn,v,FrobeniusTransport.identify hu v ρ (fun t => (t.val : Cp p)) hρ 1 ?_⟩
  intro x
  rw [one_smul, ZMod.pow_card]
