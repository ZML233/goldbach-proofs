import Mathlib

open Set MeasureTheory in
theorem Conjectures.Bsd.ClosureErNormalizerLower : (by classical exact
  let rootTau : ℝ := Real.sqrt (2 * Real.pi)
  let normalizer : ℕ → ℝ := fun n =>
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((r / rootTau) ^ n * ((rootTau⁻¹) ^ n * Real.exp (-((r / rootTau) ^ 2 / 2))))).toReal
  ∀ (n : ℕ), (1 / 10 : ℝ) ^ (n + 1) ≤ (normalizer n)) := by
  intro c normer n
  have cp : 0 < c := by unfold c; positivity
  have sq : c^2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have lo : 6 ≤ c^2 := by linarith [Real.pi_gt_three]
  have hi : c^2 ≤ 10 := by linarith [Real.pi_lt_four]
  let F := fun x : ℝ => (x/c)^n * (c⁻¹^n * Real.exp (-((x/c)^2/2)))
  have hf : IntegrableOn F (Ioi 0) := by
    have aux := integrableOn_rpow_mul_exp_neg_mul_sq
      (show 0 < 1/(2*c^2) by positivity) (show (-1:ℝ) < (n:ℝ) by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
    have he : F = fun x : ℝ => c⁻¹^n * c⁻¹^n *
        (x^(n:ℝ) * Real.exp (-(1/(2*c^2))*x^2)) := by
      funext x
      have hr : -((x/c)^2/2) = -(1/(2*c^2))*x^2 := by ring
      dsimp [F]
      rw [hr,Real.rpow_natCast,div_eq_mul_inv,mul_pow]
      ring
    rw [he]
    exact aux.const_mul _
  have nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] F := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    change 0 ≤ F x
    unfold F; positivity
  have sub : Icc (1:ℝ) 2 ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  change _ ≤ (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (F x)).toReal
  rw [← integral_eq_lintegral_of_nonneg_ae nn hf.aestronglyMeasurable]
  refine le_trans ?_ (setIntegral_mono_set hf nn (Filter.Eventually.of_forall sub))
  let b := (1/10:ℝ)^(n+1)
  have h : b = ∫ _ in Icc (1:ℝ) 2, b := by
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    norm_num
  change b ≤ _
  rw [h]
  refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) (hf.mono_set sub)
    measurableSet_Icc ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := hx
  have pw : 1/10 ≤ x/c^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have t : (x/c)^2 ≤ 1 := by
    rw [div_pow,div_le_one (by positivity)]
    nlinarith
  have bd : 1/10 ≤ Real.exp (-((x/c)^2/2)) := by
    linarith [Real.add_one_le_exp (-((x/c)^2/2))]
  dsimp [F,b]
  rw [← mul_assoc,← mul_pow,show (x/c)*c⁻¹ = x/c^2 by ring,pow_succ]
  gcongr
