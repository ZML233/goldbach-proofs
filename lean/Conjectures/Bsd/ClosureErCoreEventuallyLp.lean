import Mathlib

namespace ClosureErCoreEventuallyLpAux

open Polynomial WeierstrassCurve

private lemma eq_of_variableChange_equation {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  rw [Affine.equation_iff, Affine.equation_iff]
  change y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y =
      x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆ ↔
    (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * (C.u ^ 2 * x + C.r) * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) +
        W.a₃ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) =
      (C.u ^ 2 * x + C.r) ^ 3 + W.a₂ * (C.u ^ 2 * x + C.r) ^ 2 +
        W.a₄ * (C.u ^ 2 * x + C.r) + W.a₆
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  have hmul :
      ((C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * (C.u ^ 2 * x + C.r) * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) +
        W.a₃ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
        ((C.u ^ 2 * x + C.r) ^ 3 + W.a₂ * (C.u ^ 2 * x + C.r) ^ 2 +
          W.a₄ * (C.u ^ 2 * x + C.r) + W.a₆)) =
      (C.u : F) ^ 6 *
        (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
          (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
          (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
            (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
              (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) * x +
            (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
              C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁))) := by
    field_simp [hu]
    ring
  constructor
  · intro h
    have h0 := sub_eq_zero.mpr h
    rw [h0, mul_zero] at hmul
    exact sub_eq_zero.mp hmul
  · intro h
    have h0 := sub_eq_zero.mpr h
    rw [h0] at hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_left hu6)

private noncomputable def coordEquiv {F : Type*} [Field F] (C : VariableChange F) :
    F × F ≃ F × F where
  toFun p := (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.u ^ 2 * C.s * p.1 + C.t)
  invFun q := (C.u⁻¹ ^ 2 * (q.1 - C.r), C.u⁻¹ ^ 3 * (q.2 - C.s * (q.1 - C.r) - C.t))
  left_inv p := by
    ext <;> dsimp
    · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
    · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
  right_inv q := by
    ext <;> dsimp
    · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
    · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring

private noncomputable def pointEquivOfVariableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (hΔ : W.Δ ≠ 0) :
    (C • W).toAffine.Point ≃ W.toAffine.Point := by
  have hΔC : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔ
  refine (C • W).toAffine.nonsingularPointEquiv.trans ?_
  refine (Equiv.optionCongr ?_).trans W.toAffine.nonsingularPointEquiv.symm
  refine Equiv.subtypeEquiv (coordEquiv C) ?_
  intro p
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero (W := (C • W).toAffine) hΔC,
    ← Affine.equation_iff_nonsingular_of_Δ_ne_zero (W := W.toAffine) hΔ]
  exact eq_of_variableChange_equation W C p.1 p.2

private noncomputable def pointEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (W : WeierstrassCurve F₁) (e : F₁ ≃+* F₂) :
    W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point := by
  refine W.toAffine.nonsingularPointEquiv.trans ?_
  refine (Equiv.optionCongr ?_).trans (W.map e.toRingHom).toAffine.nonsingularPointEquiv.symm
  refine Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) ?_
  intro p
  exact (Affine.map_nonsingular (W := W.toAffine) (f := e.toRingHom) e.injective p.1 p.2).symm

private lemma pow_twelve_eq_one_withZero {x : WithZero (Multiplicative ℤ)} (hx : x ^ 12 = 1) :
    x = 1 := by
  cases x with
  | zero =>
    exfalso
    rw [zero_pow (by norm_num : 12 ≠ 0)] at hx
    exact zero_ne_one hx
  | coe a =>
    change WithZero.coe (a ^ 12) = WithZero.coe (1 : Multiplicative ℤ) at hx
    have ha : a ^ 12 = 1 := WithZero.coe_inj.mp hx
    have hto : (12 : ℤ) * Multiplicative.toAdd a = 0 := by
      have h1 := congr_arg Multiplicative.toAdd ha
      simpa [toAdd_pow, toAdd_one, zsmul_eq_mul] using h1
    have hzero : Multiplicative.toAdd a = 0 := by omega
    have ha1 : a = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using hzero
    rw [ha1]
    rfl

private lemma exists_unit_of_valuation_eq_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {u : K} (hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K u = 1) :
    ∃ uR : Rˣ, algebraMap R K uR = u := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) u
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbm : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb0
  obtain ⟨c, hcab | hcba⟩ := ValuationRing.cond a b
  · subst hcab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hb0
    have hc0 : c ≠ 0 := right_ne_zero_of_mul hb0
    have ham : algebraMap R K a ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha0
    have hcm : algebraMap R K c ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hc0
    have huc : u * algebraMap R K c = 1 := by
      rw [← hab, map_mul]
      field_simp [ham, hcm]
    have hvc : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K c) = 1 := by
      have h1 := congr_arg ((IsDiscreteValuationRing.maximalIdeal R).valuation K) huc
      simp only [map_mul, map_one, hu, one_mul] at h1
      exact h1
    have hnotmem : c ∉ IsLocalRing.maximalIdeal R := by
      exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem
        (v := IsDiscreteValuationRing.maximalIdeal R) (K := K)).mp hvc
    have hunit : IsUnit c := IsLocalRing.notMem_maximalIdeal.mp hnotmem
    refine ⟨hunit.unit⁻¹, ?_⟩
    have hinv : algebraMap R K (hunit.unit⁻¹ : Rˣ) * algebraMap R K c = 1 := by
      rw [← map_mul]
      have : ((hunit.unit⁻¹ : Rˣ) : R) * c = 1 := by
        simp
      rw [this, map_one]
    exact mul_right_cancel₀ hcm (hinv.trans huc.symm)
  · subst hcba
    have huc : algebraMap R K c = u := by
      rw [← hab, map_mul]
      field_simp [hbm]
    have hvc : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K c) = 1 := by
      rwa [huc]
    have hnotmem : c ∉ IsLocalRing.maximalIdeal R := by
      exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem
        (v := IsDiscreteValuationRing.maximalIdeal R) (K := K)).mp hvc
    have hunit : IsUnit c := IsLocalRing.notMem_maximalIdeal.mp hnotmem
    exact ⟨hunit.unit, by simpa [IsUnit.unit_spec] using huc⟩

private lemma curve_eq_of_baseChange_eq {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {W₁ W₂ : WeierstrassCurve R} (h : W₁.baseChange K = W₂.baseChange K) : W₁ = W₂ := by
  have hinj := IsFractionRing.injective R K
  ext
  · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₁ h)
  · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₂ h)
  · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₃ h)
  · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₄ h)
  · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₆ h)

end ClosureErCoreEventuallyLpAux

theorem Conjectures.Bsd.ClosureErCoreEventuallyLp : (by
  classical
  exact
    ∀ {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ}, W.Δ ≠ 0 →
      ∀ (c : WeierstrassCurve.VariableChange ℚ), c • E = W.map (Int.castRingHom ℚ) →
        ∀ᶠ p : Nat.Primes in Filter.cofinite,
          letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
          (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ)) =
            1 - Polynomial.C (((p.val : ℤ) + 1 -
                Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)) : ℤ) * Polynomial.X
              + Polynomial.C (p.val : ℤ) * Polynomial.X ^ 2) := by
  classical
  intro E W hΔ c hc
  have hfin : {p : Nat.Primes | ¬ ¬ ((p : ℕ) : ℤ) ∣ W.Δ}.Finite := by
    simp only [not_not]
    have hnat : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (W.Δ.natAbs.divisors.finite_toSet).subset ?_
    rintro n ⟨p, hp, rfl⟩
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp hp, hnat⟩
  filter_upwards [Filter.eventually_cofinite.mpr hfin] with p hp
  have hndvd : ¬ ((p : ℕ) : ℤ) ∣ W.Δ := hp
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let R := PadicInt (p : ℕ)
  let K := Padic (p : ℕ)
  let W_R : WeierstrassCurve R := W.map (Int.castRingHom R)
  let Wp : WeierstrassCurve K := W_R.baseChange K
  have hWR_Δ_notmem : W_R.Δ ∉ IsLocalRing.maximalIdeal R := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    have hmap : W_R.Δ = ((W.Δ : ℤ) : R) := by
      simp [W_R, WeierstrassCurve.map_Δ]
    rw [hmap, map_intCast]
    intro hz
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p.val).mp hz)
  have hWp_int : Wp.IsIntegral R := ⟨⟨W_R, rfl⟩⟩
  have hWp_val : (IsDiscreteValuationRing.maximalIdeal R).valuation K Wp.Δ = 1 := by
    have hΔp : Wp.Δ = algebraMap R K W_R.Δ := by
      simp [Wp, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [hΔp]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem
      (v := IsDiscreteValuationRing.maximalIdeal R) (K := K)).mpr hWR_Δ_notmem
  let cK : WeierstrassCurve.VariableChange K := c.baseChange K
  let Ep : WeierstrassCurve K := E.baseChange K
  have hcK : cK • Ep = Wp := by
    have h1 : cK • Ep = (c • E).baseChange K := by
      simpa [cK, Ep, WeierstrassCurve.baseChange, WeierstrassCurve.VariableChange.baseChange] using
        WeierstrassCurve.map_variableChange (φ := algebraMap ℚ K) (C := c) (W := E)
    rw [h1, hc]
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) =
        (algebraMap R K).comp (Int.castRingHom R) := Subsingleton.elim _ _
    change (W.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) =
      (W.map (Int.castRingHom R)).map (algebraMap R K)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, hcomp]
  let Cmin : WeierstrassCurve.VariableChange K := (Ep.exists_isMinimal R).choose
  let W' : WeierstrassCurve K := Ep.minimal R
  have hW'_eq : W' = Cmin • Ep := rfl
  let CK : WeierstrassCurve.VariableChange K := Cmin * cK⁻¹
  have hCK : CK • Wp = W' := by
    rw [hW'_eq, ← hcK]
    simp [CK, mul_smul]
  have hCK_inv : CK⁻¹ • W' = Wp := by
    rw [← hCK, inv_smul_smul]
  have hval_W' : (IsDiscreteValuationRing.maximalIdeal R).valuation K W'.Δ = 1 := by
    have hle : (IsDiscreteValuationRing.maximalIdeal R).valuation K W'.Δ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_Δ_eq R W']
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    have hge : (1 : WithZero (Multiplicative ℤ)) ≤
        (IsDiscreteValuationRing.maximalIdeal R).valuation K W'.Δ := by
      have hWp_int' : WeierstrassCurve.IsIntegral R (CK⁻¹ • W') := by
        rw [hCK_inv]
        exact hWp_int
      have hmax := (WeierstrassCurve.IsMinimal.val_Δ_maximal (R := R) (W := W')).2 hWp_int'
      have hle_aux : (WeierstrassCurve.valuation_Δ_aux R (CK⁻¹ • W') : WithZero (Multiplicative ℤ)) ≤
          (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W') :
            WithZero (Multiplicative ℤ)) := by
        rcases le_total
          (WeierstrassCurve.valuation_Δ_aux R (CK⁻¹ • W'))
          (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W')) with
          h | h
        · exact h
        · exact hmax h
      rw [hCK_inv, one_smul] at hle_aux
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R := R) (W := Wp),
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R := R) (W := W')] at hle_aux
      rwa [hWp_val] at hle_aux
    exact le_antisymm hle hge
  have hgood : W'.HasGoodReduction R :=
    { toIsMinimal := inferInstance, goodReduction := hval_W' }
  have hval_u : (IsDiscreteValuationRing.maximalIdeal R).valuation K (CK.u : K) = 1 := by
    have hΔrel := congr_arg WeierstrassCurve.Δ hCK
    rw [WeierstrassCurve.variableChange_Δ] at hΔrel
    have hv := congr_arg ((IsDiscreteValuationRing.maximalIdeal R).valuation K) hΔrel
    rw [hval_W', map_mul, map_pow, hWp_val, mul_one] at hv
    have hv_inv : (IsDiscreteValuationRing.maximalIdeal R).valuation K ((CK.u⁻¹ : Kˣ) : K) = 1 :=
      ClosureErCoreEventuallyLpAux.pow_twelve_eq_one_withZero hv
    have hmul1 : ((CK.u⁻¹ : Kˣ) : K) * (CK.u : K) = 1 := by simp
    have hv_mul := congr_arg ((IsDiscreteValuationRing.maximalIdeal R).valuation K) hmul1
    rw [map_mul, map_one, hv_inv, one_mul] at hv_mul
    exact hv_mul
  obtain ⟨uR, huR⟩ := ClosureErCoreEventuallyLpAux.exists_unit_of_valuation_eq_one hval_u
  obtain ⟨CR, hCR⟩ := WeierstrassCurve.variableChange_integral_of_u_integral hCK huR
  have hmodel : CR • W_R = W'.integralModel R := by
    apply ClosureErCoreEventuallyLpAux.curve_eq_of_baseChange_eq (K := K)
    have h1 : (CR • W_R).baseChange K = (CR.baseChange K) • (W_R.baseChange K) := by
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.VariableChange.baseChange] using
        (WeierstrassCurve.map_variableChange (φ := algebraMap R K) (C := CR) (W := W_R)).symm
    rw [h1, hCR, WeierstrassCurve.baseChange_integralModel_eq]
    exact hCK
  let res := IsLocalRing.residue R
  have hred : W'.reduction R = (CR.map res) • (W_R.map res) := by
    unfold WeierstrassCurve.reduction
    rw [← hmodel]
    exact (WeierstrassCurve.map_variableChange (φ := res) (C := CR) (W := W_R)).symm
  have hΔ_res : (W_R.map res).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro hz
    exact hWR_Δ_notmem (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have heq_pts1 : (W'.reduction R).toAffine.Point ≃ (W_R.map res).toAffine.Point := by
    rw [hred]
    exact ClosureErCoreEventuallyLpAux.pointEquivOfVariableChange (W_R.map res) (CR.map res) hΔ_res
  let eRes : IsLocalRing.ResidueField R ≃+* ZMod (p : ℕ) := PadicInt.residueField
  have hmap_zmod : (W_R.map res).map eRes.toRingHom = W.map (Int.castRingHom (ZMod (p : ℕ))) := by
    simp only [W_R, WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have heq_pts2 : (W_R.map res).toAffine.Point ≃
      (W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point := by
    rw [← hmap_zmod]
    exact ClosureErCoreEventuallyLpAux.pointEquivOfRingEquiv (W_R.map res) eRes
  have hcard_pts : Nat.card (W'.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point :=
    Nat.card_congr (heq_pts1.trans heq_pts2)
  have hcard_res : Nat.card (IsLocalRing.ResidueField R) = (p : ℕ) := by
    rw [Nat.card_congr eRes.toEquiv, Nat.card_zmod]
  have hlp : Ep.localPolynomial R =
      1 - Polynomial.C (((p.val : ℤ) + 1 -
          Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)) : ℤ) * Polynomial.X
        + Polynomial.C (p.val : ℤ) * Polynomial.X ^ 2 := by
    rw [WeierstrassCurve.localPolynomial]
    change (if W'.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
            (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W'.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W'.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) = _
    simp only [hgood, ↓reduceIte, hcard_res, hcard_pts]
  exact hlp
