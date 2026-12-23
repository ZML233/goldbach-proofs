import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

open Conjectures.Bsd.SeedPlace Filter

private lemma integralBound {K : Type*} [Field K] {p : Nat.Primes} (v : FinEmb K p)
    {x : K} (hx : IsIntegral ℤ x) : ‖v x‖ ≤ 1 := by
  have hi : IsIntegral (PadicComplexInt p.val) (v x) :=
    hx.map_of_comp_eq (algebraMap ℤ (PadicComplexInt p.val)) v (Subsingleton.elim _ _)
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x := v x)).mpr
    ((PadicComplexInt.integers p.val).isIntegral_iff_v_le_one.mp hi)

private lemma eventuallyBound {K : Type*} [Field K] [NumberField K] (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  have : Algebra.IsAlgebraic ℤ K := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic ℚ K)
  have ha : IsAlgebraic ℤ x := Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨z,hz,hi⟩ := ha.exists_integral_multiple
  have hf : Set.Finite {p : Nat.Primes | p.val ≤ z.natAbs} :=
    (Set.finite_Iic z.natAbs).preimage Subtype.val_injective.injOn
  let F (p : Nat.Primes) : Set (Place K) := Set.range fun v : FinEmb K p => Place.fin ⟨p,v⟩
  have hF : (⋃ p ∈ {p : Nat.Primes | p.val ≤ z.natAbs}, F p).Finite :=
    hf.biUnion (fun p _ => Set.finite_range _)
  apply eventually_cofinite.mpr
  apply ((Set.finite_range (@Place.arch K _)).union hF).subset
  rintro (σ|⟨p,v⟩) h
  · exact Or.inl ⟨σ,rfl⟩
  right
  by_cases hp : p.val ≤ z.natAbs
  · exact Set.mem_biUnion (x := p) hp ⟨v,rfl⟩
  exfalso
  have hcop : p.val.Coprime z.natAbs := p.property.coprime_iff_not_dvd.mpr fun hd =>
    hp (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd)
  have hnorm : ‖(z : Cp p)‖ = 1 := by
    rw [← norm_natAbs, ← map_natCast (algebraMap (Padic p.val) (Cp p)) z.natAbs,
      norm_algebraMap',Padic.norm_natCast_eq_one_iff.mpr hcop]
  have hle := integralBound v hi
  rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul, hnorm, one_mul] at hle
  exact h hle

theorem Conjectures.Goldbach.BsdClosurePlaceCofiniteAbsEqOne : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {x : K}, x ≠ 0 → ∀ᶠ v : Conjectures.Bsd.SeedPlace.Place K in Filter.cofinite, v.abs x = 1) := by
  intro K _ _ x hx
  filter_upwards [eventuallyBound x, eventuallyBound x⁻¹] with v hv hi
  apply le_antisymm hv
  calc
    1 = v.abs x * v.abs x⁻¹ := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    _ ≤ v.abs x * 1 := mul_le_mul_of_nonneg_left hi (v.abs.nonneg _)
    _ = _ := mul_one _
