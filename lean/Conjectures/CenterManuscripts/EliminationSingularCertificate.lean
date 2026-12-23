import Mathlib

namespace SingularCoordinates
private theorem witness : (by
  classical
  exact let A := MvPolynomial (Fin 2) ℚ; ∀ (p q : A), Module.Finite ℚ (A ⧸ Ideal.span ({p,q} : Set A)) → ∀ i : Fin 2, ∃ (f : Polynomial ℤ) (a b : A), f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i : A) f = a * p + b * q) := by
  classical
  intro A p q h i
  let I := Ideal.span ({p,q} : Set A)
  let π := Ideal.Quotient.mkₐ ℤ I
  let x := (MvPolynomial.X i : A)
  have ha : IsAlgebraic ℚ (π x) := isAlgebraic_iff_isIntegral.mpr
    (Algebra.IsIntegral.isIntegral _)
  obtain ⟨f, hf, he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ (A ⧸ I)).mpr ha
  rw [Polynomial.aeval_algHom_apply] at he
  have hmem : Polynomial.aeval x f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp he
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hmem
  exact ⟨f,a,b,hf,hab.symm⟩

private theorem finiteQuotient : (by
  classical
  exact let A := MvPolynomial (Fin 2) ℚ; ∀ p q : A, Irreducible p → (¬ p ∣ q) → Module.Finite ℚ (A ⧸ Ideal.span ({p,q} : Set A))) := by
  classical
  intro A p q hp hq
  let I := Ideal.span ({p} : Set A)
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hq' : Ideal.Quotient.mk I q ≠ 0 :=
    fun e => hq (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))
  have hpdim := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero)
  have hqdim := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hq')
  have deq := ringKrullDim_eq_of_ringEquiv
    (R := (A ⧸ I) ⧸ (Ideal.span ({q} : Set A)).map (Ideal.Quotient.mk I))
    (S := A ⧸ (I ⊔ Ideal.span ({q} : Set A)))
    (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span ({q} : Set A)))
  rw [Ideal.map_span, Set.image_singleton] at deq
  rw [Module.finite_iff_krullDimLE_zero, Ring.krullDimLE_iff, Nat.cast_zero,
    Ideal.span_insert]
  change ringKrullDim (A ⧸ (I ⊔ Ideal.span ({q} : Set A))) ≤ 0
  rw [← deq]
  apply (WithBot.add_le_add_iff_right' (c := 1) (by simp) (by exact fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
  apply (WithBot.add_le_add_iff_right' (c := 1) (by simp) (by exact fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
  refine (add_le_add hqdim (le_refl 1)).trans (hpdim.trans ?_)
  have h0 : ringKrullDim ℚ = 0 :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  unfold A
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, h0]
  norm_num [Nat.card_eq_fintype_card]
  exact le_rfl


open Polynomial in
private theorem rationalBox : (by
  classical
  exact ∀ (f : Polynomial ℤ) (x : ℚ), f ≠ 0 → Polynomial.aeval x f = 0 → x.num.natAbs ≤ f.trailingCoeff.natAbs ∧ x.den ≤ f.leadingCoeff.natAbs) := by
  classical
  intro f x hf hx
  constructor
  · by_cases h : x = 0
    · simp [h]
    obtain ⟨g, hg⟩ := X_pow_dvd_iff.mpr
      (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree (p := f) hd :
        ∀ d < f.natTrailingDegree, f.coeff d = 0)
    have hc : f.trailingCoeff = g.coeff 0 := by
      change f.coeff f.natTrailingDegree = _
      conv => lhs; arg 1; rw [hg]
      simpa using coeff_X_pow_mul g f.natTrailingDegree 0
    rw [hg, map_mul, map_pow, aeval_X] at hx
    have hr := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ h)
    apply Int.natAbs_le_of_dvd_ne_zero _ (trailingCoeff_ne_zero.mpr hf)
    rw [hc]
    exact (Rat.isFractionRingNum x).symm.dvd.trans (num_dvd_of_is_root hr)
  · rw [← Rat.isFractionRingDen x]
    exact Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root hx) (leadingCoeff_ne_zero.mpr hf)

open MvPolynomial in
private theorem transverse : (by
  classical
  exact let A := MvPolynomial (Fin 2) ℚ; ∀ p : A, Irreducible p → ∃ i : Fin 2, ¬ p ∣ MvPolynomial.pderiv i p) := by
  classical
  intro A p hp
  have ex : ∃ m : Fin 2 →₀ ℕ, m ≠ 0 ∧ p.coeff m ≠ 0 := by
    by_contra! h
    have he : p = C (p.coeff 0) := by
      ext m
      by_cases e : m = 0
      · simp [e]
      rw [h m e, coeff_C_of_ne_zero e]
    have hne : p.coeff 0 ≠ 0 := fun he0 => hp.ne_zero (by rw [he,he0,map_zero])
    exact hp.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hne).map C)
  obtain ⟨m, hm, hc⟩ := ex
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (Finsupp.ext h)
  let n := m - Finsupp.single i 1
  have hn : n + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hnz : pderiv i p ≠ 0 := by
    have h : (pderiv i p).coeff n ≠ 0 := by
      rw [coeff_pderiv, hn]
      exact mul_ne_zero hc (by positivity)
    exact fun e => h (by simp [e])
  have hd : 0 < degreeOf i p := lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (degreeOf_le_iff.mp le_rfl m (mem_support_iff.mpr hc))
  have hlt : degreeOf i (pderiv i p) < degreeOf i p := by
    apply (degreeOf_lt_iff hd).mpr
    intro u hu
    have h := mem_support_iff.mp hu
    rw [coeff_pderiv] at h
    have le := degreeOf_le_iff.mp (le_refl (degreeOf i p)) _
      (mem_support_iff.mpr (left_ne_zero_of_mul h))
    simpa using le
  refine ⟨i, ?_⟩
  rintro ⟨q,hq⟩
  have hqn : q ≠ 0 := fun he => hnz (by rw [hq,he,mul_zero])
  rw [hq, degreeOf_mul_eq hp.ne_zero hqn] at hlt
  omega

end SingularCoordinates
open SingularCoordinates in
theorem Conjectures.CenterManuscripts.EliminationSingularCertificate : (by
  classical
  exact let A := MvPolynomial (Fin 2) ℚ; ∀ p : A, Irreducible p → ∃ i : Fin 2, ∀ j : Fin 2, ∃ (f : Polynomial ℤ) (a b : A), f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X j : A) f = a * p + b * MvPolynomial.pderiv i p ∧ ∀ u : Fin 2 → ℚ, MvPolynomial.eval u p = 0 → (∀ k, MvPolynomial.eval u (MvPolynomial.pderiv k p) = 0) → (let x := u j; x.num.natAbs ≤ f.trailingCoeff.natAbs ∧ x.den ≤ f.leadingCoeff.natAbs)) := by
  classical
  intro A p hp
  obtain ⟨i, hi⟩ := transverse p hp
  refine ⟨i, fun j => ?_⟩
  obtain ⟨f,a,b,hf,he⟩ := witness p (MvPolynomial.pderiv i p) (finiteQuotient _ _ hp hi) j
  refine ⟨f,a,b,hf,he,?_⟩
  intro u hu hd
  apply rationalBox f (u j) hf
  let φ : A →ₐ[ℤ] ℚ := (MvPolynomial.aeval u : A →ₐ[ℚ] ℚ).restrictScalars ℤ
  have hx : φ (MvPolynomial.X j) = u j := MvPolynomial.aeval_X u j
  have hh := congrArg φ he
  rw [← Polynomial.aeval_algHom_apply, hx, map_add, map_mul, map_mul,
    show φ p = 0 from hu, show φ (MvPolynomial.pderiv i p) = 0 from hd i,
    mul_zero, mul_zero, add_zero] at hh
  exact hh
