import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Basic.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace
namespace PlaceDecomposition

lemma integer_unit {p : Nat.Primes} {d : ℤ} (h : d ≠ 0)
    (hp : d.natAbs < p.val) : ‖(d : Cp p)‖ = 1 := by
  have hm : ¬ (p.val : ℤ) ∣ d := by
    intro hd
    have hv := Int.natAbs_le_of_dvd_ne_zero hd h
    simp only [Int.natAbs_natCast] at hv
    omega
  have ht := (Nat.prime_iff_prime_int.mp p.property).coprime_iff_not_dvd.mpr hm
  have hn : ‖(d : Padic p.val)‖ = 1 := Padic.norm_intCast_eq_one_iff.mpr ht.symm
  have hc := (PadicComplex.norm_extends' p.val (d : Padic p.val)).trans hn
  simpa only [map_intCast, PadicComplex.coe_eq] using hc

lemma almost_bounded {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ N : ℕ, ∀ p : Nat.Primes, N < p.val → ∀ v : FinEmb K p, ‖v x‖ ≤ 1 := by
  have ha : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨d,hd,hi⟩ := ha.exists_integral_multiple
  refine ⟨d.natAbs, fun p hp v => ?_⟩
  have h : ‖v (d • x)‖ ≤ 1 := by
    let w : Valuation (Cp p) NNReal := NormedField.toValued.v
    have ht : IsIntegral w.valuationSubring (v (d • x)) :=
      IsIntegral.map_of_comp_eq (algebraMap ℤ w.valuationSubring) v (Subsingleton.elim _ _) hi
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
    exact NNReal.coe_le_coe.mpr ((w.mem_valuationSubring_iff _).mp
      (show v (d • x) ∈ w.valuationSubring by rw [← hz]; exact z.property))
  rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul, integer_unit hd hp, one_mul] at h
  exact h

end PlaceDecomposition

open Conjectures.Bsd.SeedPlace
namespace PlaceDecomposition

lemma zero_above {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ s : Finset Nat.Primes, ∀ p, p ∉ s → ∀ v : FinEmb K p, Real.log ‖v x‖ = 0 := by
  classical
  obtain ⟨M,hM⟩ := almost_bounded x
  obtain ⟨N,hN⟩ := almost_bounded x⁻¹
  let i : Nat.Primes → ℕ := Subtype.val
  have hf : (i ⁻¹' Set.Iic (max M N)).Finite :=
    (Set.finite_Iic _).preimage (Subtype.val_injective.injOn)
  refine ⟨hf.toFinset, ?_⟩
  intro p hp v
  have hm : max M N < p.val := lt_of_not_ge fun h => hp (hf.mem_toFinset.mpr h)
  by_cases h : x = 0
  · simp [h]
  have hx : 0 < ‖v x‖ := norm_pos_iff.mpr ((map_ne_zero v).mpr h)
  have hv := hN p ((le_max_right _ _).trans_lt hm) v
  rw [map_inv₀, norm_inv, inv_le_one₀ hx] at hv
  rw [le_antisymm (hM p ((le_max_left _ _).trans_lt hm) v) hv, Real.log_one]

lemma finite_except {K : Type*} [Field K] [NumberField K] (P : Place K → Prop)
    (s : Finset Nat.Primes) (h : ∀ p, p ∉ s → ∀ v : FinEmb K p, P (.fin ⟨p,v⟩)) :
    ∀ᶠ v in Filter.cofinite, P v := by
  classical
  let F := fun p (v : FinEmb K p) => Place.fin (K:=K) ⟨p,v⟩
  have hf : (⋃ p ∈ s, Set.range (F p)).Finite :=
    s.finite_toSet.biUnion (fun p _ => Set.finite_range (F p))
  apply Filter.eventually_cofinite.mpr
  apply ((Set.finite_range (Place.arch (K:=K))).union hf).subset
  rintro (σ | ⟨p,v⟩) hn
  · exact .inl ⟨σ,rfl⟩
  · have hp : p ∈ s := by
      by_contra hp
      exact hn (h p hp v)
    exact .inr (Set.mem_biUnion hp ⟨v,rfl⟩)

end PlaceDecomposition


theorem Conjectures.Goldbach.BsdClosurePlaceCofiniteLog : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (x : K), ∀ᶠ v in Filter.cofinite, Real.log ((Conjectures.Bsd.SeedPlace.Place.abs v) x) = 0) := by
  intro K _ _ x
  obtain ⟨s,hs⟩ := PlaceDecomposition.zero_above x
  exact PlaceDecomposition.finite_except (fun v : Place K => Real.log (v.abs x) = 0) s hs
