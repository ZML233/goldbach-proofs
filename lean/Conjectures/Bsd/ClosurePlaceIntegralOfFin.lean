import Mathlib

open IntermediateField

private lemma rat_isInt_of_padic_norm_le_one (c : ℚ)
    (hc : ∀ (p : ℕ) [Fact p.Prime], ‖(c : PadicComplex p)‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = c := by
  by_cases hden : c.den = 1
  · refine ⟨c.num, ?_⟩
    exact (Rat.num_div_den c).symm ▸ by simp [hden]
  · exfalso
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hden
    have : Fact p.Prime := ⟨hp_prime⟩
    have hcop : Nat.Coprime c.num.natAbs c.den := c.reduced
    have hp_ndvd_num : ¬ (p ∣ c.num.natAbs) := fun h =>
      hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_dvd)
    have hnum_norm : ‖(c.num : PadicComplex p)‖ = 1 := by
      have h1 : algebraMap ℚ_[p] (PadicComplex p) (c.num : ℚ_[p]) = (c.num : PadicComplex p) := by simp
      rw [← h1, norm_algebraMap, norm_one, mul_one]
      have h2 : ‖(c.num.natAbs : ℚ_[p])‖ = 1 := by
        have hne : (c.num.natAbs : ℕ) ≠ 0 := by
          intro h0
          have hc0 : c.num = 0 := Int.natAbs_eq_zero.mp h0
          have hc_eq0 : c = 0 := Rat.num_eq_zero.mp hc0
          exact hden (by simp [hc_eq0])
        rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hne)]
        have hv0 : (c.num.natAbs : ℚ_[p]).valuation = 0 := by
          rw [Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd hp_ndvd_num]
          rfl
        rw [hv0, neg_zero, zpow_zero]
      rcases Int.natAbs_eq c.num with hpos | hneg
      · rw [hpos]; simpa using h2
      · rw [hneg]; simpa using h2
    have hden_norm : ‖(c.den : PadicComplex p)‖ ≤ (p : ℝ)⁻¹ := by
      obtain ⟨k, hk⟩ := hp_dvd
      have h1 : algebraMap ℚ_[p] (PadicComplex p) (c.den : ℚ_[p]) = (c.den : PadicComplex p) := by simp
      rw [← h1, norm_algebraMap, norm_one, mul_one, hk, Nat.cast_mul, norm_mul, Padic.norm_p]
      have hk_le : ‖(k : ℚ_[p])‖ ≤ 1 := by
        change ‖((k : ℤ_[p]) : ℚ_[p])‖ ≤ 1
        exact (k : ℤ_[p]).2
      calc (p : ℝ)⁻¹ * ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ = (p : ℝ)⁻¹ := mul_one _
    have hden_pos : 0 < ‖(c.den : PadicComplex p)‖ := by
      rw [norm_pos_iff]
      exact Nat.cast_ne_zero.mpr c.den_nz
    have hc_eq : (c : PadicComplex p) = (c.num : PadicComplex p) / (c.den : PadicComplex p) := by
      have hrat : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
      conv_lhs => rw [hrat]
      push_cast
      rfl
    have hc_norm : (p : ℝ) ≤ ‖(c : PadicComplex p)‖ := by
      rw [hc_eq, norm_div, hnum_norm]
      rw [le_div_iff₀ hden_pos]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      calc (p : ℝ) * ‖(c.den : PadicComplex p)‖ ≤ (p : ℝ) * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hden_norm hp_pos.le
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hp_pos)
    have hle1 := hc p
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_prime.one_lt
    linarith

private lemma prod_linear_norm_le_one {F : Type*} [NormedField F] [IsUltrametricDist F]
    (s : Multiset F) (hs : ∀ r ∈ s, ‖r‖ ≤ 1) :
    ∀ k : ℕ, ‖((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff k‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a t ih =>
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, ‖r‖ ≤ 1 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have iht := ih ht
    intro k
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    set P := (t.map (fun r => Polynomial.X - Polynomial.C r)).prod
    have h2 : ‖a * P.coeff k‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖a‖ * ‖P.coeff k‖ ≤ 1 * 1 := mul_le_mul ha (iht k) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    cases k with
    | zero =>
      simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, zero_sub, norm_neg]
      exact h2
    | succ k =>
      rw [Polynomial.coeff_X_mul, sub_eq_add_neg]
      have h3 : ‖-(a * P.coeff (k + 1))‖ ≤ 1 := by rw [norm_neg]; exact h2
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (iht k) h3)

theorem Conjectures.Bsd.ClosurePlaceIntegralOfFin : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {x : K}, (∀ (p : ℕ) [Fact p.Prime] (v : K →+* PadicComplex p), ‖v x‖ ≤ 1) → IsIntegral ℤ x) := by
  classical
  intro K _ _ x hx
  have hintQ : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  let m : Polynomial ℚ := minpoly ℚ x
  have hm_monic : m.Monic := minpoly.monic hintQ
  have hcoeff_int : ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = m.coeff k := by
    intro k
    refine rat_isInt_of_padic_norm_le_one (m.coeff k) fun p _ => ?_
    let f : Polynomial (PadicComplex p) := m.map (algebraMap ℚ (PadicComplex p))
    have hf_monic : f.Monic := hm_monic.map _
    have hroots_le : ∀ r ∈ f.roots, ‖r‖ ≤ 1 := by
      intro r hr
      have hroot : Polynomial.aeval r m = 0 := by
        have h1 : f.IsRoot r := (Polynomial.mem_roots hf_monic.ne_zero).mp hr
        simpa [f, Polynomial.aeval_def, Polynomial.eval_map] using h1
      -- Construct embedding ℚ(x) →+* PadicComplex p sending x ↦ r, then extend to K
      let pb := IntermediateField.adjoin.powerBasis hintQ
      let φ : ℚ⟮x⟯ →ₐ[ℚ] PadicComplex p :=
        pb.lift r (by
          have hmin : minpoly ℚ pb.gen = m := IntermediateField.minpoly_gen ℚ x
          rw [hmin]
          exact hroot)
      have halg : Algebra.IsAlgebraic ℚ⟮x⟯ K := Algebra.IsAlgebraic.of_finite ℚ⟮x⟯ K
      letI : Algebra ℚ⟮x⟯ (PadicComplex p) := φ.toRingHom.toAlgebra
      let ψ : K →ₐ[ℚ⟮x⟯] PadicComplex p :=
        Classical.choice <| IntermediateField.nonempty_algHom_of_adjoin_splits
          (fun y _ => ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩)
          (IntermediateField.adjoin_univ ℚ⟮x⟯ K)
      have hψx : ψ x = r := by
        have h1 : ψ (algebraMap ℚ⟮x⟯ K pb.gen) = algebraMap ℚ⟮x⟯ (PadicComplex p) pb.gen :=
          ψ.commutes pb.gen
        have h2 : algebraMap ℚ⟮x⟯ K pb.gen = x := by
          simp [pb, IntermediateField.adjoin.powerBasis_gen]
        have h3 : algebraMap ℚ⟮x⟯ (PadicComplex p) pb.gen = φ pb.gen := rfl
        rw [h2, h3, pb.lift_gen] at h1
        exact h1
      rw [← hψx]
      exact hx p ψ.toRingHom
    have hsplits : f.Splits := IsAlgClosed.splits f
    have hfeq : f = (f.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
      have h1 := Polynomial.Splits.eq_prod_roots_of_monic hsplits hf_monic
      simpa using h1
    have hcoeff_eq : (m.coeff k : PadicComplex p) = f.coeff k := by
      simp [f]
    rw [hcoeff_eq, hfeq]
    exact prod_linear_norm_le_one f.roots hroots_le k
  let mZ : Polynomial ℤ :=
    ∑ k ∈ Finset.range (m.natDegree + 1), Polynomial.C (Classical.choose (hcoeff_int k)) * Polynomial.X ^ k
  have hmZ_map : mZ.map (Int.castRingHom ℚ) = m := by
    ext k
    rw [Polynomial.coeff_map]
    have hcoeff_mZ : mZ.coeff k = ∑ b ∈ Finset.range (m.natDegree + 1),
        (Polynomial.C (Classical.choose (hcoeff_int b)) * Polynomial.X ^ b).coeff k := by
      simp only [mZ, ← Polynomial.lcoeff_apply, map_sum]
    rw [hcoeff_mZ]
    by_cases hk : k ≤ m.natDegree
    · rw [Finset.sum_eq_single k]
      · simp [Polynomial.coeff_C_mul_X_pow, Classical.choose_spec (hcoeff_int k)]
      · intro b _ hbk
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hbk)]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · rw [Finset.sum_eq_zero, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      intro b hb
      have hbk : k ≠ b := by
        have := Finset.mem_range.mp hb
        omega
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hbk]
  have hmZ_monic : mZ.Monic := by
    have hdeg : mZ.natDegree = m.natDegree := by
      rw [← hmZ_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Int.cast_injective (α := ℚ)
    have h1 : (Int.castRingHom ℚ) (mZ.coeff m.natDegree) = m.coeff m.natDegree := by
      rw [← Polynomial.coeff_map, hmZ_map]
    simpa [hm_monic.coeff_natDegree] using h1
  refine ⟨mZ, hmZ_monic, ?_⟩
  have h1 : Polynomial.aeval x (mZ.map (Int.castRingHom ℚ)) = 0 := by
    rw [hmZ_map]; exact minpoly.aeval ℚ x
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rwa [hcomp] at h1
