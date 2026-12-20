import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.PNT5_MellinChebyshev

open Set Function Filter Complex Real
open ComplexConjugate
open MeasureTheory

namespace Erdos970

lemma interval_membership (r : ℝ)(a b: ℝ)(h1 : r ∈ Set.Icc (min a b) (max a b)) (h2 : a < b) :
  a ≤ r ∧ r ≤ b := by

  simpa only [min_eq_left h2.le, max_eq_right h2.le, Set.mem_Icc] using h1


private lemma horizontalIntegral_neg_three (f : ℂ → ℂ) (a b : ℝ) :
    HIntegral f a b (-3) = ∫ x in a..b, f (x - 3 * Complex.I) := by
  unfold HIntegral
  have harg (x : ℝ) : (x : ℂ) + (-3 : ℝ) * Complex.I = (x : ℂ) - 3 * Complex.I := by
    push_cast
    ring
  have hfun :
      (fun x : ℝ => f ((x : ℂ) + (-3 : ℝ) * Complex.I)) =
        (fun x : ℝ => f ((x : ℂ) - 3 * Complex.I)) := by
    funext x
    rw [harg]
  rw [hfun]

private lemma horizontalIntegral_pos_three (f : ℂ → ℂ) (a b : ℝ) :
    HIntegral f a b 3 = ∫ x in a..b, f (x + 3 * Complex.I) := by
  unfold HIntegral
  rfl

private lemma verticalIntegral_eq_mul (f : ℂ → ℂ) (x y₁ y₂ : ℝ) :
    VIntegral f x y₁ y₂ =
      Complex.I * (∫ y in y₁..y₂, f (x + y * Complex.I)) := by
  rw [VIntegral, smul_eq_mul]


lemma verticalIntegral_split_three_finite {s a b e σ : ℝ} {f : ℂ → ℂ}
    (hf : MeasureTheory.IntegrableOn (fun t : ℝ ↦ f (σ + t * Complex.I)) (Set.Icc s e))
    (hab: s < a ∧ a < b ∧ b < e):
    VIntegral f σ s e =
    VIntegral f σ s a +
    VIntegral f σ a b +
    VIntegral f σ b e := by
  dsimp [VIntegral]
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hf
  rw[← intervalIntegral.integral_add_adjacent_intervals (b := a), ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b)]
  · ring
  all_goals apply IntervalIntegrable.mono_set hf; apply Set.uIcc_subset_uIcc <;> apply Set.mem_uIcc_of_le <;> linarith

lemma verticalIntegral_split_three_finite' {s a b e σ : ℝ} {f : ℂ → ℂ}
    (hf : MeasureTheory.IntegrableOn (fun t : ℝ ↦ f (σ + t * Complex.I)) (Set.Icc s e))
    (hab: s < a ∧ a < b ∧ b < e):
    (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * (VIntegral f σ s e) =
    (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * (VIntegral f σ s a) +
    (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * (VIntegral f σ a b) +
    (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * (VIntegral f σ b e) := by
  have : (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * (VIntegral f σ s a) +
    (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * (VIntegral f σ a b) +
    (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * (VIntegral f σ b e) = (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * ((VIntegral f σ s a) +
    (VIntegral f σ a b) +
    (VIntegral f σ b e)) := by ring
  rw [this]
  clear this
  rw [← verticalIntegral_split_three_finite hf hab]

theorem SmoothedChebyshevPull2_aux1 {T σ₁ : ℝ} (σ₁lt : σ₁ < 1)
  (holoOn : HolomorphicOn ((deriv riemannZeta) / riemannZeta) (Set.Icc σ₁ 2 ×ℂ Set.Icc (-T) T \ {1})) :
  ContinuousOn (fun (t : ℝ) ↦ -(deriv riemannZeta) (σ₁ + t * Complex.I) / riemannZeta (σ₁ + t * Complex.I)) (Set.Icc (-T) T) := by
  rw [show (fun (t : ℝ) ↦ -(deriv riemannZeta) (↑σ₁ + ↑t * Complex.I) / riemannZeta (↑σ₁ + ↑t * Complex.I)) = -((deriv riemannZeta) / riemannZeta) ∘ (fun (t : ℝ) ↦ ↑σ₁ + ↑t * Complex.I) by ext; simp; ring_nf]
  apply ContinuousOn.neg
  apply holoOn.continuousOn.comp (by fun_prop)
  intro t ht
  have hre : ((σ₁ : ℂ) + (t : ℂ) * Complex.I).re = σ₁ := by
    simp [Complex.add_re, Complex.mul_re]
  have him : ((σ₁ : ℂ) + (t : ℂ) * Complex.I).im = t := by
    simp [Complex.add_im, Complex.mul_im]
  refine ⟨Complex.mem_reProdIm.mpr ?_, ?_⟩
  · rw [hre, him]
    exact ⟨⟨le_rfl, by linarith only [σ₁lt]⟩, ht⟩
  · intro h
    have hEq : (σ₁ : ℂ) + (t : ℂ) * Complex.I = 1 := h
    exact σ₁lt.ne (hre.symm.trans ((congrArg Complex.re hEq).trans Complex.one_re))


set_option maxHeartbeats 1500000 in
theorem SmoothedChebyshevPull2 {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos: 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (T_pos : 3 < T) {σ₁ σ₂ : ℝ}
    (σ₂_pos : 0 < σ₂) (σ₁_lt_one : σ₁ < 1)
    (σ₂_lt_σ₁ : σ₂ < σ₁)
    (holoOn : HolomorphicOn ((deriv riemannZeta) / riemannZeta) ((Set.Icc σ₁ 2)×ℂ (Set.Icc (-T) T) \ {1}))
    (holoOn2 : HolomorphicOn (SmoothedChebyshevIntegrand SmoothingF ε X)
      (Set.Icc σ₂ 2 ×ℂ Set.Icc (-3) 3 \ {1}))
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Set.Ioi 0, SmoothingF x / x = 1)
    (diff_SmoothingF : ContDiff ℝ 1 SmoothingF) :
    I₃₇ SmoothingF ε T X σ₁ =
      I₃ SmoothingF ε T X σ₁ -
      I₄ SmoothingF ε X σ₁ σ₂ +
      I₅ SmoothingF ε X σ₂ +
      I₆ SmoothingF ε X σ₁ σ₂ +
      I₇ SmoothingF ε T X σ₁ := by
  let z : ℂ := σ₂ - 3 * Complex.I
  let w : ℂ := σ₁ + 3 * Complex.I
  have σ₁_pos : 0 < σ₁ := by linarith

  have zre : z.re = σ₂ := by norm_num [z, Complex.sub_re, Complex.mul_re]
  have zim : z.im = -3 := by norm_num [z, Complex.sub_im, Complex.mul_im]
  have wre : w.re = σ₁ := by norm_num [w, Complex.add_re, Complex.mul_re]
  have wim : w.im = 3 := by norm_num [w, Complex.add_im, Complex.mul_im]
  have sub : z.Rectangle w ⊆ Set.Icc σ₂ 2 ×ℂ Set.Icc (-3) 3 \ {1} := by
    intro x hx
    change x ∈ Set.Icc (min z.re w.re) (max z.re w.re) ×ℂ
      Set.Icc (min z.im w.im) (max z.im w.im) at hx
    simp only [zre, zim, wre, wim, Complex.mem_reProdIm] at hx
    obtain ⟨hxre, hxim⟩ := hx
    have hR := interval_membership x.re σ₂ σ₁ hxre σ₂_lt_σ₁
    have hI := interval_membership x.im (-3) 3 hxim (by norm_num)
    refine ⟨Complex.mem_reProdIm.mpr ⟨⟨hR.1, hR.2.trans (by linarith)⟩, hI⟩, ?_⟩
    change x ≠ 1
    intro he
    have hre : x.re = 1 := by simpa only [Complex.one_re] using congrArg Complex.re he
    exact σ₁_lt_one.not_ge (hre ▸ hR.2)

  have zero_over_box := HolomorphicOn.vanishesOnRectangle holoOn2 sub
  have hI4 :
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im =
        I₄ SmoothingF ε X σ₁ σ₂ := by
    calc
      _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) σ₂ σ₁ (-3) := by
        rw [zre, wre, zim]
      _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ σ in σ₂..σ₁,
            SmoothedChebyshevIntegrand SmoothingF ε X (σ - 3 * Complex.I)) := by
        rw [horizontalIntegral_neg_three
          (SmoothedChebyshevIntegrand SmoothingF ε X) σ₂ σ₁]
      _ = I₄ SmoothingF ε X σ₁ σ₂ := rfl
  have hI6 :
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im =
        I₆ SmoothingF ε X σ₁ σ₂ := by
    calc
      _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) σ₂ σ₁ 3 := by
        rw [zre, wre, wim]
      _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ σ in σ₂..σ₁,
            SmoothedChebyshevIntegrand SmoothingF ε X (σ + 3 * Complex.I)) := by
        rw [horizontalIntegral_pos_three
          (SmoothedChebyshevIntegrand SmoothingF ε X) σ₂ σ₁]
      _ = I₆ SmoothingF ε X σ₁ σ₂ := rfl
  have hI5Right :
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im =
        I₅ SmoothingF ε X σ₁ := by
    calc
      _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) σ₁ (-3) 3 := by
        rw [wre, zim, wim]
      _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (Complex.I * (∫ t in (-3 : ℝ)..3,
            SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * Complex.I))) := by
        rw [verticalIntegral_eq_mul
          (SmoothedChebyshevIntegrand SmoothingF ε X) σ₁ (-3) 3]
      _ = I₅ SmoothingF ε X σ₁ := rfl
  have hI5Left :
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im =
        I₅ SmoothingF ε X σ₂ := by
    calc
      _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) σ₂ (-3) 3 := by
        rw [zre, zim, wim]
      _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (Complex.I * (∫ t in (-3 : ℝ)..3,
            SmoothedChebyshevIntegrand SmoothingF ε X (σ₂ + t * Complex.I))) := by
        rw [verticalIntegral_eq_mul
          (SmoothedChebyshevIntegrand SmoothingF ε X) σ₂ (-3) 3]
      _ = I₅ SmoothingF ε X σ₂ := rfl
  have splitting : I₃₇ SmoothingF ε T X σ₁ =
    I₃ SmoothingF ε T X σ₁ + I₅ SmoothingF ε X σ₁ + I₇ SmoothingF ε T X σ₁ := by
    unfold I₃₇ I₃ I₅ I₇
    apply verticalIntegral_split_three_finite'
    · apply ContinuousOn.integrableOn_Icc
      unfold SmoothedChebyshevIntegrand
      apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · apply SmoothedChebyshevPull2_aux1 σ₁_lt_one holoOn
        · apply continuousOn_of_forall_continuousAt
          intro t t_mem
          have := Smooth1MellinDifferentiable diff_SmoothingF suppSmoothingF  ⟨ε_pos, ε_lt_one⟩ SmoothingFnonneg mass_one (s := ↑σ₁ + ↑t * Complex.I) (by simpa)
          simpa using! realDiff_of_complexDiff _ this
      · apply continuousOn_of_forall_continuousAt
        intro t t_mem
        apply ContinuousAt.comp
        · refine continuousAt_const_cpow' ?_
          intro h
          have hre : ((σ₁ : ℂ) + (t : ℂ) * Complex.I).re = σ₁ := by
            simp [Complex.add_re, Complex.mul_re]
          have hzero : σ₁ = 0 :=
            hre.symm.trans ((congrArg Complex.re h).trans Complex.zero_re)
          linarith
        ·
          apply ContinuousAt.add
          · exact continuousAt_const
          · apply ContinuousAt.mul
            · exact Complex.continuous_ofReal.continuousAt
            · exact continuousAt_const
    · refine ⟨by linarith, by linarith, by linarith⟩
  calc I₃₇ SmoothingF ε T X σ₁ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (0 : ℂ) := by simp
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (RectangleIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z w) := by rw [← zero_over_box]
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im
    - HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
    + VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by simp [RectangleIntegral]
    _ = I₃₇ SmoothingF ε T X σ₁ - ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im
    - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
    + (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by ring
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
    + (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      rw [hI4]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      rw [hI6]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      rw [hI5Right]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂) := by
      rw [hI5Left]

    _ = I₃ SmoothingF ε T X σ₁
    + I₅ SmoothingF ε X σ₁
    + I₇ SmoothingF ε T X σ₁
    - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂) := by
      rw [splitting]
    _ = I₃ SmoothingF ε T X σ₁
    - I₄ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₂
    + I₆ SmoothingF ε X σ₁ σ₂
    + I₇ SmoothingF ε T X σ₁ := by
      ring

theorem ZetaBoxEval {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ x in Set.Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF) :
    ∃ C, ∀ᶠ ε in (nhdsWithin 0 (Set.Ioi 0)), ∀ X : ℝ, 0 ≤ X →
    ‖MellinTransform ((Smooth1 SmoothingF ε) ·) 1 * X - X‖ ≤ C * ε * X := by
  have := MellinOfSmooth1c ContDiffSmoothingF suppSmoothingF mass_one
  clear suppSmoothingF mass_one ContDiffSmoothingF
  rw[Asymptotics.isBigO_iff] at this
  obtain ⟨C, hC⟩ := this
  use C
  have εpos : ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ε > 0 :=
    self_mem_nhdsWithin
  filter_upwards [hC, εpos] with ε hC εpos
  have hε : 0 < ε := εpos
  change ‖MellinTransform ((Smooth1 SmoothingF ε) ·) 1 - 1‖ ≤ C * ‖ε‖ at hC
  rw [Real.norm_of_nonneg hε.le] at hC
  intro X hX
  have hfactor :
      MellinTransform ((Smooth1 SmoothingF ε) ·) 1 * (X : ℂ) - (X : ℂ) =
        (MellinTransform ((Smooth1 SmoothingF ε) ·) 1 - 1) * (X : ℂ) := by
    rw [sub_mul, one_mul]
  rw [hfactor, norm_mul, Complex.norm_of_nonneg hX]
  exact mul_le_mul_of_nonneg_right hC hX

theorem norm_reciprocal_inequality_1 (x : ℝ) (x₁ : ℝ) (hx₁ : x₁ ≥ 1) :
  ‖x^2 + x₁^2‖₊⁻¹ ≤ (‖x₁‖₊^2)⁻¹ := by

  have h1 : x₁^2 ≥ 1 := by
    have h_abs : |x₁| ≥ 1 := by
      rw [abs_of_pos]
      linarith
      positivity
    simp only [ge_iff_le, one_le_sq_iff_one_le_abs, h_abs]

  have h2 : x^2 + x₁^2 ≥ x₁^2 := by
    linarith [sq_nonneg x]

  have h3 : x₁^2 > 0 := by
    apply sq_pos_of_ne_zero
    linarith

  have h33 : 2 * x₁^2 > 0 := by
    simp [*]

  have h4 : x^2 + x₁^2 > 0 := by
    linarith [sq_nonneg x, h3]

  have h5 : x₁^2 ≤ x^2 + x₁^2 := h2

  have h6 : ‖x₁^2‖₊ = ‖x₁‖₊^2 := by
    rw [nnNorm_pow]

  have h7 : ‖x^2 + x₁^2‖₊ = x^2 + x₁^2 := by
    rw [Real.nnNorm_of_nonneg (le_of_lt h4)]
    norm_cast

  rw [← NNReal.coe_le_coe]
  push_cast
  simp [*]
  simp_all
  rw [abs_of_nonneg]
  · have U := inv_le_inv₀ h4 h3
    rw [U]
    simp [*]

  · positivity

theorem norm_reciprocal_inequality (x : ℝ) (x₁ : ℝ) (hx₁ : x₁ ≤ -1) :
  ‖x^2 + x₁^2‖₊⁻¹ ≤ (‖x₁‖₊^2)⁻¹ := by

  have h1 : x₁^2 ≥ 1 := by
    have h_abs : |x₁| ≥ 1 := by
      rw [abs_of_nonpos (le_of_lt (lt_of_le_of_lt hx₁ (by norm_num : (-1 : ℝ) < 0)))]
      linarith
    simp only [ge_iff_le, one_le_sq_iff_one_le_abs, h_abs]

  have h2 : x^2 + x₁^2 ≥ x₁^2 := by
    linarith [sq_nonneg x]

  have h3 : x₁^2 > 0 := by
    apply sq_pos_of_ne_zero
    linarith

  have h33 : 2 * x₁^2 > 0 := by
    simp [*]

  have h4 : x^2 + x₁^2 > 0 := by
    linarith [sq_nonneg x, h3]

  have h5 : x₁^2 ≤ x^2 + x₁^2 := h2

  have h6 : ‖x₁^2‖₊ = ‖x₁‖₊^2 := by
    rw [nnNorm_pow]

  have h7 : ‖x^2 + x₁^2‖₊ = x^2 + x₁^2 := by
    rw [Real.nnNorm_of_nonneg (le_of_lt h4)]
    norm_cast

  rw [← NNReal.coe_le_coe]
  push_cast
  simp [*]
  simp_all
  rw [abs_of_nonneg]
  · have U := inv_le_inv₀ h4 h3
    rw [U]
    simp [*]

  · positivity

end Erdos970
