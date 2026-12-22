import Mathlib

theorem Conjectures.Bsd.ClosureTrace : (by
  classical
  exact
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {r n : ℕ} {D δ ε q K : ℝ}
        {F : Type*} (FinReg : F → Prop) (fd : F → E) (F₀ : F)
        (tr : E →ₗ[ℝ] ℝ) (size : E → ℝ) (one test : E)
        (hr : 0 < r)
        (hsize : ∀ X, 0 ≤ size X)
        (hinner : ∀ X, inner ℝ X one = tr X)
        (upper : ∀ F', FinReg F' → tr (fd F') ≤ 2 * (Real.sqrt δ * Real.sqrt r * size (fd F')))
        (cert : test = (2 * q * Real.sqrt r)⁻¹ • one)
        (hε : 0 < ε) (hq : 0 < q) (hD : 0 ≤ D) (hK : 0 ≤ K)
        (hδ : Real.sqrt δ / q ≤ ε),
      (∃ η : ℝ, 0 < η ∧ D * Real.sqrt η * (2*K+1) ≤ ε*q) ∧
        (∀ η : ℝ, 0 < η → D * Real.sqrt η * (2*K+1) ≤ ε*q →
          -(2 * (D * Real.sqrt r) * Real.sqrt η * (2*K+1) * Real.sqrt n) ≤ tr (fd F₀) →
          (∀ F', FinReg F' → inner ℝ test (fd F') ≤ ε * size (fd F')) ∧
          -(ε * Real.sqrt n) ≤ inner ℝ test (fd F₀))) := by
  intro E _ _ r n D δ ε q K F FinReg fd F₀ tr size one test hr hsize hinner upper cert hε hq hD hK hδ
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsqr : 0 < Real.sqrt r := Real.sqrt_pos_of_pos hrR
  have hcpos : 0 < (2 * q * Real.sqrt r)⁻¹ := by positivity
  constructor
  · by_cases hD0 : D = 0
    · refine ⟨1, one_pos, ?_⟩
      rw [hD0, zero_mul, zero_mul]
      linarith [mul_pos hε hq]
    · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
      have h2K : 0 < 2 * K + 1 := by linarith
      have hApos : 0 < 2 * D * (2 * K + 1) := by positivity
      set A : ℝ := 2 * D * (2 * K + 1) with hA
      have hApos' : 0 < A := hApos
      have hprod : 0 < ε * q := mul_pos hε hq
      refine ⟨(ε * q / A) ^ 2, by positivity, ?_⟩
      have hsqrt : Real.sqrt ((ε * q / A) ^ 2) = ε * q / A := by
        rw [Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
      rw [hsqrt]
      have hEq : D * (ε * q / A) * (2 * K + 1) = ε * q / 2 := by
        rw [hA]
        field_simp
        try ring
      rw [hEq]
      linarith
  · intro η hηpos hηb hbound
    have hcoef : (2 * q * Real.sqrt r)⁻¹ * (2 * (Real.sqrt δ * Real.sqrt r)) = Real.sqrt δ / q := by
      have hqne : q ≠ 0 := hq.ne'
      have hrne : Real.sqrt r ≠ 0 := hsqr.ne'
      field_simp
      try ring
    have hfactor : ∀ X : E, (2 * q * Real.sqrt r)⁻¹ * (2 * (Real.sqrt δ * Real.sqrt r * size X)) = (Real.sqrt δ / q) * size X := by
      intro X
      calc (2 * q * Real.sqrt r)⁻¹ * (2 * (Real.sqrt δ * Real.sqrt r * size X))
          = ((2 * q * Real.sqrt r)⁻¹ * (2 * (Real.sqrt δ * Real.sqrt r))) * size X := by ring
        _ = (Real.sqrt δ / q) * size X := by rw [hcoef]
    have hinner_test : ∀ X : E, inner ℝ test X = (2 * q * Real.sqrt r)⁻¹ * tr X := by
      intro X
      rw [cert, real_inner_smul_left, real_inner_comm X one, hinner X]
    constructor
    · intro F' hF'
      rw [hinner_test (fd F')]
      have hu := upper F' hF'
      calc (2 * q * Real.sqrt r)⁻¹ * tr (fd F')
          ≤ (2 * q * Real.sqrt r)⁻¹ * (2 * (Real.sqrt δ * Real.sqrt r * size (fd F'))) :=
            mul_le_mul_of_nonneg_left hu hcpos.le
        _ = (Real.sqrt δ / q) * size (fd F') := hfactor (fd F')
        _ ≤ ε * size (fd F') := mul_le_mul_of_nonneg_right hδ (hsize (fd F'))
    · rw [hinner_test (fd F₀)]
      have hc_neg : (2 * q * Real.sqrt r)⁻¹ * (-(2 * (D * Real.sqrt r) * Real.sqrt η * (2*K+1) * Real.sqrt n))
          = -((D * Real.sqrt η * (2 * K + 1)) / q * Real.sqrt n) := by
        have hqne : q ≠ 0 := hq.ne'
        have hrne : Real.sqrt r ≠ 0 := hsqr.ne'
        field_simp
        try ring
      have hb := mul_le_mul_of_nonneg_left hbound hcpos.le
      have hdiv : (D * Real.sqrt η * (2 * K + 1)) / q ≤ ε := by
        rw [div_le_iff₀ hq]
        exact hηb
      have hsqrtn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      have hmul : (D * Real.sqrt η * (2 * K + 1)) / q * Real.sqrt n ≤ ε * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hdiv hsqrtn
      rw [hc_neg] at hb
      linarith
