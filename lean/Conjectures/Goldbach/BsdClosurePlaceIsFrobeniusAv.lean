import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceIsFrobeniusAv : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {v : Conjectures.Bsd.SeedPlace.FinEmb K p} {σ : Gal(K/ℚ)}, Conjectures.Bsd.SeedPlace.IsFrobenius v σ → (Conjectures.Bsd.SeedPlace.Place.fin (⟨p, v.comp σ⟩ : Conjectures.Bsd.SeedPlace.FinPlace K)).abs = (Conjectures.Bsd.SeedPlace.Place.fin (⟨p, v⟩ : Conjectures.Bsd.SeedPlace.FinPlace K)).abs) := by
  intro K _ _ p v σ hf
  let V := (Conjectures.Bsd.SeedPlace.Place.fin (⟨p, v⟩ :
    Conjectures.Bsd.SeedPlace.FinPlace K)).abs
  let W := (Conjectures.Bsd.SeedPlace.Place.fin (⟨p, v.comp σ⟩ :
    Conjectures.Bsd.SeedPlace.FinPlace K)).abs
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hnorm : ‖(p.val : Conjectures.Bsd.SeedPlace.Cp p)‖ = (p.val : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap (Padic p.val) (Conjectures.Bsd.SeedPlace.Cp p)) p.val,
      norm_algebraMap', Padic.norm_p]
  have hv : V (p.val : K) = (p.val:ℝ)⁻¹ := by
    change ‖v (p.val : K)‖ = _
    rw [map_natCast, hnorm]
  have hw : W (p.val : K) = (p.val:ℝ)⁻¹ := by
    change ‖v (σ (p.val : K))‖ = _
    rw [map_natCast, map_natCast, hnorm]
  have hnt : V.IsNontrivial := by
    refine ⟨(p.val : K),Nat.cast_ne_zero.mpr p.property.ne_zero,?_⟩
    rw [hv]
    exact (inv_lt_one_of_one_lt₀ hp).ne
  have he : V.IsEquiv W := by
    apply AbsoluteValue.isEquiv_of_lt_one_imp hnt
    intro x hx
    change ‖v x‖ < 1 at hx
    change ‖v (σ x)‖ < 1
    have ha := hf x hx.le
    have hb : ‖v x ^ p.val‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx p.property.ne_zero
    have hc := IsUltrametricDist.norm_add_le_max (v (σ x) - v x ^ p.val) (v x ^ p.val)
    rw [sub_add_cancel] at hc
    exact hc.trans_lt (max_lt ha hb)
  obtain ⟨c,_,hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp he
  have hh : (V (p.val : K))^c = W (p.val : K) := congrFun hc _
  rw [hv,hw] at hh
  have heq := congrArg Real.log hh
  rw [Real.log_rpow (by positivity),Real.log_inv] at heq
  have h1 : c = 1 := by
    apply mul_right_cancel₀ (neg_ne_zero.mpr (Real.log_pos hp).ne')
    rwa [one_mul]
  subst c
  change W = V
  ext x
  simpa only [Real.rpow_one] using (congrFun hc x).symm
