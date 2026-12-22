import Mathlib

open MeasureTheory Set

private lemma gaussianFirstMoment (b : ℝ) (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2)) = (2 * b)⁻¹ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  exact integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) (by simpa using hb)

private lemma normalizerBound (k : ℕ) (D : ℝ) (hD : 0 < D) (hd : 1 ≤ D ^ 2) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((r / D) ^ (k + 1) *
      (D⁻¹ ^ (k + 1) * Real.exp (-((r / D) ^ 2 / 2))))).toReal ≤
        ((k : ℝ) + 1) ^ (k + 1 + 1) := by
  let m : ℝ := k + 1
  have hm : 1 ≤ m := by dsimp [m]; simp
  have hp : 0 < m := by linarith
  let b := 1 / (2 * m * D ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  let c := m ^ k / D ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpt (r : ℝ) (hr : 0 < r) :
      (r / D) ^ (k + 1) * (D⁻¹ ^ (k + 1) * Real.exp (-((r / D) ^ 2 / 2))) ≤
      c * (r * Real.exp (-b * r ^ 2)) := by
    have hbase : r / D ^ 2 ≤ m * Real.exp (b * r ^ 2) := by
      apply (div_le_iff₀ (by positivity : 0 < D ^ 2)).2
      calc
        r ≤ r ^ 2 / 2 + m * D ^ 2 := by
          nlinarith [sq_nonneg (r - 1), one_le_mul_of_one_le_of_one_le hm hd]
        _ = m * (b * r ^ 2 + 1) * D ^ 2 := by dsimp [b]; field_simp
        _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
    have hexp : (k : ℝ) * (b * r ^ 2) + -((r / D) ^ 2 / 2) = -b * r ^ 2 := by
      dsimp [b]
      field_simp
      dsimp [m]
      ring
    calc
      _ = (r / D ^ 2) ^ k * (r / D ^ 2 * Real.exp (-((r / D) ^ 2 / 2))) := by
          rw [← mul_assoc, ← mul_pow, show r / D * D⁻¹ = r / D ^ 2 by ring, pow_succ, mul_assoc]
      _ ≤ (m * Real.exp (b * r ^ 2)) ^ k * (r / D ^ 2 * Real.exp (-((r / D) ^ 2 / 2))) := by
          gcongr
      _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul, ← hexp, Real.exp_add]
          dsimp [c]
          ring
  have hInt : IntegrableOn (fun r => c * (r * Real.exp (-b * r ^ 2))) (Ioi (0 : ℝ)) :=
    ((integrable_mul_exp_neg_mul_sq hb).const_mul c).integrableOn
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun r => c * (r * Real.exp (-b * r ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 < r at hr
    change 0 ≤ c * (r * Real.exp (-b * r ^ 2))
    positivity
  have heq := ofReal_integral_eq_lintegral_ofReal hInt hnon
  rw [integral_const_mul, gaussianFirstMoment b hb] at heq
  calc
    _ ≤ (ENNReal.ofReal (c * (2 * b)⁻¹)).toReal := by
        apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
        rw [heq]
        apply setLIntegral_mono' measurableSet_Ioi
        intro r hr
        exact ENNReal.ofReal_le_ofReal (hpt r hr)
    _ = m ^ (k + 1) := by
        rw [ENNReal.toReal_ofReal (by positivity), pow_succ]
        dsimp [b, c]
        field_simp
    _ ≤ m ^ (k + 1 + 1) := pow_le_pow_right₀ hm (by omega)

theorem Conjectures.Bsd.ClosureErNormalizerUpper : (by
  classical
  exact
    let rootTau : ℝ := Real.sqrt (2 * Real.pi)
    let normalizer : ℕ → ℝ := fun n =>
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((r / rootTau) ^ n *
          ((rootTau⁻¹) ^ n * Real.exp (-((r / rootTau) ^ 2 / 2))))).toReal
    ∀ (ι : Type) [Fintype ι],
      let n : ℕ := Fintype.card (Option ι)
      normalizer n ≤ (n : ℝ) ^ (n + 1)) := by

  intro D normalizer ι inst
  dsimp only [normalizer]
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  apply normalizerBound
  · dsimp [D]; positivity
  · dsimp [D]
    rw [Real.sq_sqrt (by positivity)]
    linarith [Real.pi_gt_three]
