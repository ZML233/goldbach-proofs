import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.PNT5_ContourVerticalTail

open Set Function Filter Complex Real
open ComplexConjugate
open MeasureTheory

namespace Erdos970

lemma I9I1 {SmoothingF : ℝ → ℝ} {ε X T : ℝ} (Xpos : 0 < X) :
    I₉ SmoothingF ε X T = conj (I₁ SmoothingF ε X T) := by
  have hconj : conj (∫ t : ℝ in Set.Iic (-T),
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * Complex.I)) =
      ∫ t : ℝ in Set.Ici T,
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * Complex.I) := by
    rw [← integral_conj, ← integral_comp_neg_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← smoothedChebyshevIntegrand_conj Xpos]
    congr 1 <;> simp [map_add, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, neg_mul_neg] <;> ring
  have hpre : conj ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) := by
    rw [map_div₀, map_one, map_mul, map_mul, Complex.conj_ofNat, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, div_neg]
  have hpreI : conj ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * conj Complex.I =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I := by
    rw [hpre, Complex.conj_I, neg_mul_neg]
  unfold I₉ I₁
  rw [map_mul, map_mul, hconj, ← mul_assoc, ← mul_assoc, hpreI]

theorem I9Bound
    {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2) (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Set.Ioi 0, SmoothingF x / x = 1) :
    ∃ C > 0, ∀{ε : ℝ} (_ : 0 < ε)
    (_ : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (_ : 3 < T),
    ‖I₉ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T) := by
  obtain ⟨C, Cpos, bound⟩ := I1Bound suppSmoothingF ContDiffSmoothingF SmoothingFnonneg mass_one
  refine ⟨C, Cpos, ?_⟩
  intro ε εpos ε_lt_one X X_gt T T_gt
  have hXpos : 0 < X := lt_trans (by norm_num) X_gt
  rw [I9I1 hXpos, Complex.norm_conj]
  exact bound ε εpos ε_lt_one X X_gt (T := T) T_gt

lemma one_add_inv_log {X : ℝ} (X_ge : 3 ≤ X): (1 + (Real.log X)⁻¹) < 2 := by
  rw[← one_add_one_eq_two]
  refine (add_lt_add_iff_left 1).mpr ?_
  refine inv_lt_one_of_one_lt₀ ?_
  refine (Real.lt_log_iff_exp_lt ?_).mpr ?_ <;> linarith[Real.exp_one_lt_d9]

theorem log_pos (T : ℝ) (T_gt : 3 < T) : (Real.log T > 1) := by
    have T_pos : 0 < T := by linarith
    exact (Real.lt_log_iff_exp_lt T_pos).mpr (Real.exp_one_lt_three.trans T_gt)

lemma I2Bound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)

    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {A C₂ : ℝ} (has_bound: LogDerivZetaHasBound A C₂) (C₂pos : 0 < C₂) (A_in : A ∈ Set.Ioc 0 (1 / 2)) :
    ∃ (C : ℝ) (_ : 0 < C),
    ∀(X : ℝ) (_ : 3 < X) {ε : ℝ} (_ : 0 < ε)
    (_ : ε < 1) {T : ℝ} (_ : 3 < T),
    let σ₁ := sigma1Of A T
    ‖I₂ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T) := by
  have ⟨C₁, C₁pos, Mbd⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  have := (IBound_aux1 3 (by norm_num) 9)
  obtain ⟨C₃, ⟨C₃_gt, hC₃⟩⟩ := this

  let C' : ℝ := C₁ * C₂ * C₃ * Real.exp 1
  have : C' > 0 := by positivity
  use ‖1/(2*(Real.pi : ℂ)*Complex.I)‖ * (2 * C'), by
    refine Right.mul_pos ?_ ?_
    · rw[norm_pos_iff]
      simp[Real.pi_ne_zero]
    · simp[this]
  intro X X_gt ε ε_pos ε_lt_one T T_gt σ₁

  have Xpos : 0 < X := lt_trans (by simp only [Nat.ofNat_pos]) X_gt
  have Tpos : 0 < T := lt_trans (by norm_num) T_gt
  have log_big : 1 < Real.log T := by exact log_pos T (T_gt)
  unfold I₂
  rw[norm_mul, mul_assoc (c := X), ← mul_div]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have interval_length_nonneg : σ₁ ≤ 1 + (Real.log X)⁻¹ := by
    have : σ₁ = sigma1Of A T := rfl
    rw [this]
    unfold sigma1Of
    rw[sub_le_iff_le_add]
    nth_rw 1 [← add_zero 1]
    rw[add_assoc]
    apply add_le_add_right
    refine Left.add_nonneg ?_ ?_
    · rw[inv_nonneg, Real.log_nonneg_iff Xpos]
      exact le_trans (by norm_num) (le_of_lt X_gt)
    · refine div_nonneg ?_ ?_
      exact A_in.1.le
      rw[Real.log_nonneg_iff Tpos]
      exact le_trans (by norm_num) (le_of_lt T_gt)
  have : σ₁ = sigma1Of A T := rfl
  have σ₁pos : 0 < σ₁ := by
    have : σ₁ = sigma1Of A T := rfl
    rw [this]
    unfold sigma1Of
    rw[sub_pos]
    calc
      A / Real.log T ≤ 1 / 2 / Real.log T := by
        refine div_le_div_of_nonneg_right (A_in.2) ?_
        apply le_of_lt
        linarith

      _ ≤ 1 / 2 / 1 := by
        refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
        apply le_of_lt
        refine (Real.lt_log_iff_exp_lt ?_).mpr ?_ <;> linarith[Real.exp_one_lt_d9]
      _ < 1 := by norm_num
  suffices ∀ σ ∈ Set.Ioc σ₁ (1 + (Real.log X)⁻¹), ‖SmoothedChebyshevIntegrand SmoothingF ε X (↑σ - ↑T * Complex.I)‖ ≤ C' * X / (ε * T) by
    calc
      ‖∫ (σ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
          SmoothedChebyshevIntegrand SmoothingF ε X (↑σ - ↑T * Complex.I)‖ ≤
          C' * X / (ε * T) * |1 + (Real.log X)⁻¹ - σ₁| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        intro σ hσ
        exact this σ (by simpa only [Set.uIoc_of_le interval_length_nonneg] using hσ)
      _ ≤ C' * X / (ε * T) * 2 := by
        apply mul_le_mul_of_nonneg_left
        rw[abs_of_nonneg (sub_nonneg.mpr interval_length_nonneg)]
        calc
          1 + (Real.log X)⁻¹ - σ₁ ≤ 1 + (Real.log X)⁻¹ := by linarith
          _ ≤ 2 := (one_add_inv_log X_gt.le).le
        positivity
      _ = 2 * C' * X / (ε * T) := by ring

  intro σ hσ
  unfold SmoothedChebyshevIntegrand
  have log_deriv_zeta_bound : ‖(deriv riemannZeta) (σ - T * Complex.I) / riemannZeta (σ - T * Complex.I)‖ ≤ C₂ * (C₃ * T) := by
    calc
      ‖(deriv riemannZeta) (σ - (T : ℝ) * Complex.I) / riemannZeta (σ - (T : ℝ) * Complex.I)‖ = ‖(deriv riemannZeta) (σ + (-T : ℝ) * Complex.I) / riemannZeta (σ + (-T : ℝ) * Complex.I)‖ := by
        have Z : σ - (T : ℝ) * Complex.I = σ + (- T : ℝ) * Complex.I := by simp; ring_nf
        simp [Z]
      _ ≤ C₂ * Real.log |-T| ^ 9 := has_bound σ (-T) (by simp; rw [abs_of_pos Tpos]; exact T_gt) (by rw[this] at hσ; unfold sigma1Of at hσ; simp at hσ ⊢; replace hσ := hσ.1; linarith)
      _ ≤ C₂ * Real.log T ^ 9 := by simp
      _ ≤ C₂ * (C₃ * T) := by gcongr; exact hC₃ T (by linarith)

  calc
    ‖-(deriv riemannZeta) (σ - T * Complex.I) / riemannZeta (σ - T * Complex.I) * MellinTransform (fun x ↦ (Smooth1 SmoothingF ε x))
        (σ - T * Complex.I) * X ^ (σ - T * Complex.I)‖ =
        ‖-(deriv riemannZeta) (σ - T * Complex.I) / riemannZeta (σ - T * Complex.I)‖ * ‖MellinTransform (fun x ↦ (Smooth1 SmoothingF ε x))
        (σ - T * Complex.I)‖ * ‖(X : ℂ) ^ (σ - T * Complex.I)‖ := by
      repeat rw[norm_mul]
    _ ≤ C₂ * (C₃ * T) * (C₁ * (ε * ‖σ - T * Complex.I‖ ^ 2)⁻¹) * (Real.exp 1 * X) := by
      apply mul_le_mul₃
      · rw[neg_div, norm_neg]
        exact log_deriv_zeta_bound
      · have hσre : ((σ : ℂ) - (T : ℂ) * Complex.I).re = σ := by
          simp [Complex.mul_re]
        have hσlo : σ₁ ≤ σ := hσ.1.le
        have hσhi : σ ≤ (2 : ℝ) := hσ.2.trans (one_add_inv_log X_gt.le).le
        refine Mbd σ₁ σ₁pos _ ?_ ?_ ε ε_pos ε_lt_one
        · simpa only [hσre] using hσlo
        · simpa only [hσre] using hσhi
      · have hσre : ((σ : ℂ) - (T : ℂ) * Complex.I).re = σ := by
          simp [Complex.mul_re]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Xpos, hσre]
        have hX1 : 1 ≤ X := by linarith
        have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
        calc
          X ^ σ ≤ X ^ (1 + (Real.log X)⁻¹) := Real.rpow_le_rpow_of_exponent_le hX1 hσ.2
          _ = Real.exp 1 * X := by
            rw [Real.rpow_add Xpos, Real.rpow_one,
              Real.rpow_def_of_pos Xpos, mul_inv_cancel₀ hlogX.ne']
            exact mul_comm _ _
      · positivity
      · positivity
      · positivity
    _ = (C' * X * T) / (ε * ‖σ - T * Complex.I‖ ^ 2) := by ring
    _ ≤ C' * X / (ε * T) := by
      have : ‖σ - T * Complex.I‖ ^ 2 ≥ T ^ 2 := by
        calc
          ‖σ - T * Complex.I‖ ^ 2 = ‖σ + (-T : ℝ) * Complex.I‖ ^ 2 := by
            congr 2
            push_cast
            ring
          _ = Complex.normSq (σ + (-T : ℝ) * Complex.I) := Complex.sq_norm _
          _ = σ^2 + (-T)^2 := by
            rw[Complex.normSq_add_mul_I]
          _ ≥ T^2 := by
            rw[neg_sq]
            exact le_add_of_nonneg_left (sq_nonneg _)
      calc
        C' * X * T / (ε * ‖↑σ - ↑T * Complex.I‖ ^ 2) ≤ C' * X * T / (ε * T ^ 2) := by
          rw[div_le_div_iff_of_pos_left, mul_le_mul_iff_right₀]
          exact this
          exact ε_pos
          positivity
          apply mul_pos ε_pos
          exact lt_of_lt_of_le (pow_pos Tpos 2) this
          positivity
        _ = C' * X / (ε * T) := by
          field_simp

private lemma conj_one_div_two_pi_I :
    conj ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) := by
  rw [map_div₀, map_one, map_mul, map_mul, Complex.conj_ofNat, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, div_neg]

lemma I8I2 {SmoothingF : ℝ → ℝ}
    {X ε T σ₁ : ℝ} (T_gt : 3 < T) (Xpos : 0 < X) :
    I₈ SmoothingF ε T X σ₁ = -conj (I₂ SmoothingF ε T X σ₁) := by
  have hconjarg (σ : ℝ) : (σ + T * Complex.I) = conj (σ - T * Complex.I) := by
    have hsub : (σ : ℂ) - T * Complex.I = (σ : ℂ) + T * (-Complex.I) := by
      rw [sub_eq_add_neg, mul_neg]
    rw [hsub]
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_neg] <;> ring
  have hpoint (σ : ℝ) :
      SmoothedChebyshevIntegrand SmoothingF ε X (σ + T * Complex.I) =
        conj (SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * Complex.I)) := by
    calc
      SmoothedChebyshevIntegrand SmoothingF ε X (σ + T * Complex.I)
          = SmoothedChebyshevIntegrand SmoothingF ε X (conj (σ - T * Complex.I)) := by
            rw [hconjarg σ]
      _ = conj (SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * Complex.I)) :=
            smoothedChebyshevIntegrand_conj Xpos (σ - T * Complex.I)
  have hint : (∫ σ in σ₁..(1 + (Real.log X)⁻¹),
      SmoothedChebyshevIntegrand SmoothingF ε X (σ + T * Complex.I)) =
      conj (∫ σ in σ₁..(1 + (Real.log X)⁻¹),
      SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * Complex.I)) := by
    rw [← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    change SmoothedChebyshevIntegrand SmoothingF ε X (σ + T * Complex.I) =
      conj (SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * Complex.I))
    exact hpoint σ
  unfold I₂ I₈
  rw [map_mul, conj_one_div_two_pi_I, hint, neg_mul, neg_neg]

lemma I8Bound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {A C₂ : ℝ} (has_bound : LogDerivZetaHasBound A C₂) (C₂_pos : 0 < C₂) (A_in : A ∈ Set.Ioc 0 (1 / 2)) :

    ∃ (C : ℝ) (_ : 0 < C),
    ∀(X : ℝ) (_ : 3 < X) {ε : ℝ} (_: 0 < ε)
    (_ : ε < 1)
    {T : ℝ} (_ : 3 < T),
    let σ₁ : ℝ := 1 - A / (Real.log T)
    ‖I₈ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T) := by

  obtain ⟨C, hC, i2Bound⟩ := I2Bound suppSmoothingF ContDiffSmoothingF has_bound C₂_pos A_in
  refine Exists.intro C ?_
  refine Exists.intro hC ?_
  intro X hX ε hε0 hε1 T hT σ₁
  have hXpos : 0 < X := lt_trans (by norm_num) hX
  have hpoint := @I8I2 SmoothingF X ε T σ₁ hT hXpos
  have hnorm : ‖I₈ SmoothingF ε T X σ₁‖ = ‖I₂ SmoothingF ε T X σ₁‖ := by
    rw [hpoint, norm_neg, Complex.norm_conj]
  have hbound : ‖I₂ SmoothingF ε T X (1 - A / (Real.log T))‖ ≤ C * X / (ε * T) := by
    exact i2Bound X hX (ε := ε) hε0 hε1 (T := T) hT
  calc
    ‖I₈ SmoothingF ε T X σ₁‖ = ‖I₂ SmoothingF ε T X σ₁‖ := hnorm
    _ ≤ C * X / (ε * T) := hbound

end Erdos970
