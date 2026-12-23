import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePadExistsSplit
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Split.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open NumberField
namespace SplitApproximation
open OAI.NumberTheory.RankCircuits

/-- Simultaneous nonvanishing and inversion by ordinary integers at one prime. -/
theorem simultaneous {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
    (t : ι → 𝓞 K) (h : ∀ i, (t i : K) ≠ 0) (s : Finset Nat.Primes) :
    ∃ p : Nat.Primes, p ∉ s ∧ ∃ v : Conjectures.Bsd.SeedPlace.FinEmb K p,
      ∀ i, ∃ m : ℤ, ‖v (((m : 𝓞 K) * t i) - 1)‖ < 1 := by
  classical
  have good : ∀ᶠ p : Nat.Primes in Filter.cofinite,
      ∀ i, ∀ w : FinEmb K p, ‖w (t i)‖ = 1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (cofinite_finPlace _).mp ((cofinite_place _).mp (cofinite_abs_eq_one (h i)))
  obtain ⟨u,hu⟩ := out_finset good
  obtain ⟨p,hp,v,ρ,hρ⟩ := Conjectures.Goldbach.BsdClosurePlacePadExistsSplit K
    ((s ∪ u).sup (fun p => p.val))
  have hm : p ∉ s ∪ u := fun hx => hp.not_ge (Finset.le_sup (f:=fun p : Nat.Primes => p.val) hx)
  rw [Finset.mem_union, not_or] at hm
  refine ⟨p,hm.1,v,fun i => ?_⟩
  have hn : ρ (t i) ≠ 0 := by
    intro hz
    have hh := hρ (t i)
    rw [hz, ZMod.val_zero, Nat.cast_zero, sub_zero, hu p hm.2 i v] at hh
    exact hh.false
  let m := (ρ (t i))⁻¹.val
  have he : ρ (((m:ℤ) : 𝓞 K) * t i - 1) = 0 := by
    rw [map_sub, map_one, map_mul, map_intCast, Int.cast_natCast]
    exact sub_eq_zero.mpr ((congrArg (· * ρ (t i)) (ZMod.natCast_zmod_val _)).trans
      (inv_mul_cancel₀ hn))
  refine ⟨m,?_⟩
  have hc := hρ (((m:ℤ) : 𝓞 K) * t i - 1)
  rw [he, ZMod.val_zero, Nat.cast_zero, sub_zero] at hc
  simpa using hc

end SplitApproximation


theorem Conjectures.Goldbach.BsdClosurePlaceCenterOutside : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (t : NumberField.RingOfIntegers K), (t : K) ≠ 0 → ∀ (s : Finset Nat.Primes), ∃ p : Nat.Primes, p ∉ s ∧ ∃ (v : Conjectures.Bsd.SeedPlace.FinEmb K p) (m : ℤ), ‖v (((m : NumberField.RingOfIntegers K) * t) - 1)‖ < 1) := by
  intro K _ _ t ht s
  obtain ⟨p,hp,v,hv⟩ := SplitApproximation.simultaneous (fun _ : Unit => t) (fun _ => ht) s
  exact ⟨p,hp,v,hv ()⟩
