import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.PNT5_MellinChebyshevFoundation

namespace Erdos970

open Set Function Filter Complex Real ComplexConjugate MeasureTheory Asymptotics

private theorem continuous_mellinLine (σ : ℝ) :
    Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem SmoothedChebyshevPull1_aux_integrable {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε)
    (ε_lt_one : ε < 1)
    {X : ℝ} (X_gt : 3 < X)
    {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) (σ₀_le_2 : σ₀ ≤ 2)
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ (x : ℝ) in Set.Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    :
    MeasureTheory.Integrable (fun (t : ℝ) ↦
      SmoothedChebyshevIntegrand SmoothingF ε X (σ₀ + (t : ℂ) * Complex.I)) MeasureTheory.volume := by
  obtain ⟨C, _, hC⟩ := dlog_riemannZeta_bdd_on_vertical_lines' σ₀_gt
  have hX : 0 < X := (by norm_num : (0 : ℝ) < 3).trans X_gt
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  let line : ℝ → ℂ := fun t => (σ₀ : ℂ) + (t : ℂ) * Complex.I
  let factor : ℝ → ℂ := fun t =>
    (-deriv riemannZeta (line t) / riemannZeta (line t)) * (X : ℂ) ^ (line t)
  have hre (t : ℝ) : (line t).re = σ₀ := by
    simp [line, Complex.add_re, Complex.mul_re]
  have hbound (t : ℝ) : ‖factor t‖ ≤ C * X ^ σ₀ := by
    simp only [factor, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX, hre]
    apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX.le _)
    simpa only [line, neg_div, norm_neg] using hC t
  have hcont : Continuous factor := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht : ContinuousAt line t := (continuous_mellinLine σ₀).continuousAt
    have h1 : 1 < (line t).re := by rwa [hre]
    have hs : line t ≠ 1 := by
      intro he
      have he' := congrArg Complex.re he
      rw [hre, Complex.one_re] at he'
      exact (ne_of_gt σ₀_gt) he'
    have hz := (differentiableAt_riemannZeta hs).continuousAt.comp' ht
    have hdz := (differentiableAt_deriv_riemannZeta hs).continuousAt.comp' ht
    have hpow := ht.const_cpow (b := (X : ℂ)) (Or.inl hXc)
    exact (hdz.neg.div hz (riemannZeta_ne_zero_of_one_lt_re h1)).mul hpow
  have hM : MeasureTheory.Integrable (fun t : ℝ =>
      MellinTransform (fun x => (Smooth1 SmoothingF ε x : ℂ)) (line t)) MeasureTheory.volume :=
    SmoothedChebyshevDirichlet_aux_integrable ContDiffSmoothingF SmoothingFnonneg
      suppSmoothingF mass_one ε_pos ε_lt_one σ₀_gt σ₀_le_2
  have he (t : ℝ) :
      MellinTransform (fun x => (Smooth1 SmoothingF ε x : ℂ)) (line t) * factor t =
        SmoothedChebyshevIntegrand SmoothingF ε X (σ₀ + (t : ℂ) * Complex.I) := by
    dsimp only [factor, line, SmoothedChebyshevIntegrand] <;> ring
  exact (hM.mul_bdd hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)).congr
    (Filter.Eventually.of_forall he)


lemma BddAboveOnRect {g : ℂ → ℂ} {z w : ℂ} (holoOn : HolomorphicOn g (z.Rectangle w)) :
    BddAbove (norm ∘ g '' (z.Rectangle w)) := by
  have compact_rect : IsCompact (z.Rectangle w) := by
    apply IsCompact.reProdIm <;> apply isCompact_uIcc
  refine IsCompact.bddAbove_image compact_rect ?_
  apply holoOn.continuousOn.norm

private lemma smoothedChebyshevPull1_algebra {c₁ c₂ a₁ a₂ b₁ b₂ b₃ b₄ m r : ℂ}
    (hc₁ : c₁ = 1 / (2 * ↑Real.pi * Complex.I))
    (hc₂ : c₂ = 1 / (2 * ↑Real.pi * Complex.I))
    (hkey : ((Complex.I * -b₄ + -b₁) + Complex.I * b₂) + b₃ = -1 * r)
    (h : r / (2 * ↑Real.pi * Complex.I) = m) :
    c₁ * (Complex.I * a₁ + Complex.I * b₄ + Complex.I * a₂) =
      c₂ * (Complex.I * a₁) - c₂ * b₁ + c₂ * (Complex.I * b₂) + c₂ * b₃ + c₂ * (Complex.I * a₂) +
        m := by
  calc c₁ * (Complex.I * a₁ + Complex.I * b₄ + Complex.I * a₂)
      = c₁ * (Complex.I * a₁) - c₁ * b₁ + c₁ * (Complex.I * b₂) + c₁ * b₃ + c₁ * (Complex.I * a₂)
          - c₁ * (((Complex.I * -b₄ + -b₁) + Complex.I * b₂) + b₃) := by ring
    _ = c₁ * (Complex.I * a₁) - c₁ * b₁ + c₁ * (Complex.I * b₂) + c₁ * b₃ + c₁ * (Complex.I * a₂)
          - c₁ * (-1 * r) := by rw [hkey]
    _ = c₁ * (Complex.I * a₁) - c₁ * b₁ + c₁ * (Complex.I * b₂) + c₁ * b₃ + c₁ * (Complex.I * a₂) +
          c₁ * r := by ring
    _ = c₂ * (Complex.I * a₁) - c₂ * b₁ + c₂ * (Complex.I * b₂) + c₂ * b₃ + c₂ * (Complex.I * a₂) +
          c₁ * r := by rw [hc₁, hc₂]
    _ = c₂ * (Complex.I * a₁) - c₂ * b₁ + c₂ * (Complex.I * b₂) + c₂ * b₃ + c₂ * (Complex.I * a₂) +
          r / (2 * ↑Real.pi * Complex.I) := by rw [hc₁]; ring
    _ = c₂ * (Complex.I * a₁) - c₂ * b₁ + c₂ * (Complex.I * b₂) + c₂ * b₃ + c₂ * (Complex.I * a₂) +
          m := by rw [h]

set_option maxHeartbeats 6400000 in
theorem SmoothedChebyshevPull1 {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos: 0 < ε)
    (ε_lt_one : ε < 1)
    (X : ℝ) (X_gt : 3 < X)
    {T : ℝ} (T_pos : 0 < T) {σ₁ : ℝ}
    (σ₁_pos : 0 < σ₁) (σ₁_lt_one : σ₁ < 1)
    (holoOn : HolomorphicOn ((deriv riemannZeta) / riemannZeta) ((Set.Icc σ₁ 2)×ℂ (Set.Icc (-T) T) \ {1}))
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Set.Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF) :
    SmoothedChebyshev SmoothingF ε X =
      I₁ SmoothingF ε X T -
      I₂ SmoothingF ε T X σ₁ +
      I₃₇ SmoothingF ε T X σ₁ +
      I₈ SmoothingF ε T X σ₁ +
      I₉ SmoothingF ε X T
      + MellinTransform ((Smooth1 SmoothingF ε) ·) 1 * X := by
  unfold SmoothedChebyshev
  unfold VerticalIntegral'
  have X_eq_gt_one : 1 < 1 + (Real.log X)⁻¹ := by
    nth_rewrite 1 [← add_zero 1]
    refine add_lt_add_of_le_of_lt ?_ ?_
    rfl
    rw[inv_pos, ← Real.log_one]
    apply Real.log_lt_log
    norm_num
    linarith
  have X_eq_lt_two : (1 + (Real.log X)⁻¹) < 2 := by
    rw[← one_add_one_eq_two]
    refine (add_lt_add_iff_left 1).mpr ?_
    refine inv_lt_one_of_one_lt₀ ?_
    apply (Real.lt_log_iff_exp_lt (by linarith : 0 < X)).mpr
    have he : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    exact he.trans X_gt
  have X_eq_le_two : 1 + (Real.log X)⁻¹ ≤ 2 := X_eq_lt_two.le
  rw [verticalIntegral_split_three (a := -T) (b := T)]
  swap
  ·
    exact Erdos970.SmoothedChebyshevPull1_aux_integrable ε_pos ε_lt_one X_gt X_eq_gt_one
      X_eq_le_two suppSmoothingF SmoothingFnonneg mass_one ContDiffSmoothingF
  ·
    have temp : ↑(1 + (Real.log X)⁻¹) = (1 : ℂ) + ↑(Real.log X)⁻¹ := by push_cast; rfl
    let fTempRR : ℝ → ℝ → ℂ := fun x ↦ fun y ↦
      SmoothedChebyshevIntegrand SmoothingF ε X ((x : ℝ) + (y : ℝ) * Complex.I)
    let fTempC : ℂ → ℂ := fun z ↦ fTempRR z.re z.im
    have hB₄ : ∫ (y : ℝ) in -T..T,
        SmoothedChebyshevIntegrand SmoothingF ε X (1 + ↑(Real.log X)⁻¹ + ↑y * Complex.I) =
      ∫ (y : ℝ) in -T..T, fTempRR (1 + (Real.log X)⁻¹) y := by
      unfold fTempRR
      rw[temp]
    have hB₁ : ∫ (σ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ - ↑T * Complex.I) =
      ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x (-T) := by
      unfold fTempRR
      rw[Complex.ofReal_neg, neg_mul]
      rfl
    have hB₂ : ∫ (t : ℝ) in -T..T, SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₁ + ↑t * Complex.I) =
      ∫ (y : ℝ) in -T..T, fTempRR σ₁ y := by rfl
    have hB₃ : ∫ (σ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ + ↑T * Complex.I) =
      ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x T := by rfl
    have hLeftRe : (σ₁ - ↑T * Complex.I).re = σ₁ := by
      simp [Complex.sub_re, Complex.mul_re]
    have hLeftIm : (σ₁ - ↑T * Complex.I).im = -T := by
      simp [Complex.sub_im, Complex.mul_im]
    have hRightRe : ((1 : ℝ) + (Real.log X)⁻¹ + T * Complex.I).re =
        1 + (Real.log X)⁻¹ := by
      simp [Complex.add_re, Complex.mul_re]
    have hRightIm : ((1 : ℝ) + (Real.log X)⁻¹ + T * Complex.I).im = T := by
      simp [Complex.add_im, Complex.mul_im]
    have hCoords (u v : ℝ) : fTempC ((u : ℂ) + (v : ℂ) * Complex.I) = fTempRR u v := by
      simp [fTempC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    have hkey : (((Complex.I * -∫ (y : ℝ) in -T..T, fTempRR (1 + (Real.log X)⁻¹) y) +
      -∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x (-T)) +
      Complex.I * ∫ (y : ℝ) in -T..T, fTempRR σ₁ y) +
      ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x T =
        -1 * RectangleIntegral fTempC ((1 : ℝ) + (Real.log X)⁻¹ + T * Complex.I) (σ₁ - T * Complex.I) := by
      simp only [RectangleIntegral, hRightRe, hRightIm, hLeftRe, hLeftIm]
      rw [HIntegral_symm (f := fTempC) (x₁ := 1 + (Real.log X)⁻¹) (x₂ := σ₁) (y := T),
        HIntegral_symm (f := fTempC) (x₁ := 1 + (Real.log X)⁻¹) (x₂ := σ₁) (y := -T),
        VIntegral_symm (f := fTempC) (x := σ₁) (y₁ := T) (y₂ := -T),
        VIntegral_symm (f := fTempC) (x := 1 + (Real.log X)⁻¹) (y₁ := T) (y₂ := -T)]
      simp only [HIntegral, VIntegral, smul_eq_mul, hCoords]
      ring
    unfold I₁ I₂ I₃₇ I₈ I₉ VIntegral
    simp only [smul_eq_mul]
    rw[temp, hB₄, hB₁, hB₂, hB₃]
    let a₁ : ℂ := ∫ y : ℝ in Set.Iic (-T),
      SmoothedChebyshevIntegrand SmoothingF ε X (1 + ↑(Real.log X)⁻¹ + ↑y * Complex.I)
    let a₂ : ℂ := ∫ y : ℝ in Set.Ici T,
      SmoothedChebyshevIntegrand SmoothingF ε X (1 + ↑(Real.log X)⁻¹ + ↑y * Complex.I)
    let m : ℂ := MellinTransform ((Smooth1 SmoothingF ε) ·) 1 * (X : ℂ)
    let r : ℂ := RectangleIntegral fTempC ((1 : ℝ) + (Real.log X)⁻¹ + T * Complex.I)
      (σ₁ - T * Complex.I)
    have hclose : r / (2 * ↑Real.pi * Complex.I) = m := by

      let holoMatch : ℂ → ℂ := fun z ↦
        (fTempC z - (MellinTransform (fun x ↦ ↑(Smooth1 SmoothingF ε x)) 1 * ↑X) / (z - 1))
      have inv_log_X_pos: 0 < (Real.log X)⁻¹ := by
        rw[inv_pos, ← Real.log_one]
        apply Real.log_lt_log (by positivity) (by linarith)
      have pInRectangleInterior :
          Complex.Rectangle (σ₁ - ↑T * Complex.I) (1 + (Real.log X)⁻¹ + T * Complex.I) ∈
            nhds 1 := by
        have him : -T < T := by linarith only [T_pos]
        have hre : σ₁ < 1 + (Real.log X)⁻¹ := σ₁_lt_one.trans X_eq_gt_one
        have hpos : (0 : ℝ) ∈ Set.Ioo (-T) T := ⟨neg_lt_zero.mpr T_pos, T_pos⟩
        have hone : (1 : ℝ) ∈ Set.Ioo σ₁ (1 + (Real.log X)⁻¹) :=
          ⟨σ₁_lt_one, X_eq_gt_one⟩
        exact rectangle_mem_nhds_iff.mpr (Complex.mem_reProdIm.mpr (by
          simpa only [Complex.one_re, Complex.one_im, ← Complex.ofReal_inv, Complex.add_re,
            Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero,
            mul_one, sub_zero, zero_sub, zero_add, add_zero, Set.uIoo_of_lt hre,
            Set.uIoo_of_lt him] using And.intro hone hpos))

      have holoMatchHoloOn : HolomorphicOn holoMatch
          (Complex.Rectangle (σ₁ - ↑T * Complex.I) (1 + (Real.log X)⁻¹ + T * Complex.I) \ {1}) := by
        unfold HolomorphicOn holoMatch
        refine DifferentiableOn.sub ?_ ?_
        · have : (fun z ↦ SmoothedChebyshevIntegrand SmoothingF ε X (↑z.re + ↑z.im * Complex.I)) =
            (fun z ↦ SmoothedChebyshevIntegrand SmoothingF ε X z) := by
            apply funext
            intro z
            have : (↑z.re + ↑z.im * Complex.I) = z := by exact Complex.re_add_im z
            rw[this]
          rw[this]
          refine DifferentiableOn.mul ?_ ?_
          · refine DifferentiableOn.mul ?_ ?_
            · have : (fun s ↦ -(deriv riemannZeta) s / riemannZeta s) = (fun s ↦ -((deriv riemannZeta) s / riemannZeta s)) := by
                refine funext ?_
                intro x
                exact neg_div (riemannZeta x) ((deriv riemannZeta) x)
              rw[this]
              refine DifferentiableOn.neg ?_
              unfold DifferentiableOn
              intro x x_location
              unfold Complex.Rectangle at x_location
              rw[Set.mem_sdiff, Complex.mem_reProdIm, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
                Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im] at x_location
              simp only [Complex.ofReal_re, mul_zero, Complex.ofReal_im, mul_one, sub_self, sub_zero, Complex.one_re,
                Complex.ofReal_inv, Complex.inv_re, Complex.normSq_ofReal, div_self_mul_self', add_zero, zero_sub, Complex.one_im,
                Complex.inv_im, neg_zero, zero_div, zero_add, Set.mem_singleton_iff] at x_location

              obtain ⟨⟨xReIn, xImIn⟩, xOut⟩ := x_location
              unfold Set.uIcc at xReIn xImIn
              have : min σ₁ (1 + (Real.log X)⁻¹) = σ₁ := by exact min_eq_left (by linarith)
              rw[this] at xReIn
              have : max σ₁ (1 + (Real.log X)⁻¹) = 1 + (Real.log X)⁻¹ := by exact max_eq_right (by linarith)
              rw[this] at xReIn
              have : min (-T) T = (-T) := by exact min_eq_left (by linarith)
              rw[this] at xImIn
              have : max (-T) T = T := by exact max_eq_right (by linarith)
              rw[this] at xImIn
              unfold HolomorphicOn DifferentiableOn at holoOn
              have temp : DifferentiableWithinAt ℂ ((deriv riemannZeta) / riemannZeta) (Set.Icc σ₁ 2 ×ℂ Set.Icc (-T) T \ {1}) x := by
                have : x ∈ Set.Icc σ₁ 2 ×ℂ Set.Icc (-T) T \ {1} := by
                  rw [Set.mem_sdiff, Complex.mem_reProdIm]
                  have xReTemp : x.re ∈ Set.Icc σ₁ 2 := by
                    have xReLb : σ₁ ≤ x.re := by exact xReIn.1
                    have xReUb : x.re ≤ 2 := by exact (lt_of_le_of_lt xReIn.2 X_eq_lt_two).le
                    exact ⟨xReLb, xReUb⟩
                  have xImTemp : x.im ∈ Set.Icc (-T) T := by exact ⟨xImIn.1, xImIn.2⟩
                  exact ⟨⟨xReTemp, xImTemp⟩, xOut⟩
                exact holoOn x this

              have : ((↑σ₁ - ↑T * Complex.I).Rectangle (1 + ↑(Real.log X)⁻¹ + ↑T * Complex.I) \ {1}) ⊆
                (Set.Icc σ₁ 2 ×ℂ Set.Icc (-T) T \ {1}) := by
                intro a a_location
                rw[Set.mem_sdiff, Complex.mem_reProdIm]
                rw[Set.mem_sdiff] at a_location
                obtain ⟨aIn, aOut⟩ := a_location
                unfold Complex.Rectangle Set.uIcc at aIn
                rw[Complex.sub_re, Complex.add_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_im, Complex.I_re, Complex.I_im] at aIn
                have : Complex.re 1 = 1 := Complex.one_re
                rw[this] at aIn
                have : Complex.im 1 = 0 := Complex.one_im
                rw[this] at aIn
                ring_nf at aIn
                have : min σ₁ (1 + (Real.log X)⁻¹) = σ₁ := by linarith
                rw[this] at aIn
                have : max σ₁ (1 + (Real.log X)⁻¹) = 1 + (Real.log X)⁻¹ := by linarith
                rw[this] at aIn
                have : min (-T) T = (-T) := by linarith
                rw[this] at aIn
                have : max (-T) T = T := by linarith
                rw[this] at aIn
                rw[Complex.mem_reProdIm] at aIn
                obtain ⟨aReIn, aImIn⟩ := aIn
                have aReInRedo : a.re ∈ Set.Icc σ₁ 2 := by
                  have : a.re ≤ 2 := by exact (lt_of_le_of_lt aReIn.2 X_eq_lt_two).le
                  exact ⟨aReIn.1, this⟩
                exact ⟨⟨aReInRedo, aImIn⟩, aOut⟩
              exact DifferentiableWithinAt.mono temp this
            · unfold DifferentiableOn
              intro x x_location
              refine DifferentiableAt.differentiableWithinAt ?_
              have hε : ε ∈ Set.Ioo 0 1 := by exact ⟨ε_pos, ε_lt_one⟩
              have xRePos : 0 < x.re := by
                unfold Complex.Rectangle at x_location
                rw[Set.mem_sdiff, Complex.mem_reProdIm] at x_location
                obtain ⟨⟨xReIn, _⟩, _⟩ := x_location
                unfold Set.uIcc at xReIn
                rw[Complex.sub_re, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] at xReIn
                repeat rw[Complex.ofReal_re] at xReIn
                repeat rw[Complex.ofReal_im] at xReIn
                ring_nf at xReIn
                have : Complex.re 1 = 1 := Complex.one_re
                rw[this] at xReIn
                have : min σ₁ (1 + (Real.log X)⁻¹) = σ₁ := by exact min_eq_left (by linarith)
                rw[this] at xReIn
                have : σ₁ ≤ x.re := by exact xReIn.1
                linarith
              exact Smooth1MellinDifferentiable ContDiffSmoothingF suppSmoothingF hε SmoothingFnonneg mass_one xRePos
          · unfold DifferentiableOn
            intro x x_location
            apply DifferentiableAt.differentiableWithinAt
            unfold HPow.hPow instHPow
            simp only
            apply DifferentiableAt.const_cpow
            · exact differentiableAt_fun_id
            · left
              exact Complex.ofReal_ne_zero.mpr (by linarith only [X_gt])
        · refine DifferentiableOn.mul ?_ ?_
          ·
            unfold DifferentiableOn
            intro x x_location
            rw[Set.mem_sdiff] at x_location
            obtain ⟨xInRect, xOut⟩ := x_location
            apply DifferentiableAt.differentiableWithinAt
            apply differentiableAt_const
          · unfold DifferentiableOn
            intro x x_location
            apply DifferentiableAt.differentiableWithinAt
            apply DifferentiableAt.inv
            · fun_prop
            · intro h
              rw [sub_eq_zero] at h
              have := x_location.2
              simp only [Set.mem_singleton_iff] at this
              exact this h

      have holoMatchBddAbove : BddAbove
          (norm ∘ holoMatch '' (Complex.Rectangle (σ₁ - ↑T * Complex.I) (1 + (Real.log X)⁻¹ + T * Complex.I) \ {1})) := by
        let U : Set ℂ := Complex.Rectangle (σ₁ - ↑T * Complex.I) (1 + (Real.log X)⁻¹ + T * Complex.I)
        let f : ℂ → ℂ := fun z ↦ -(deriv riemannZeta) z / riemannZeta z
        let g : ℂ → ℂ := fun z ↦ MellinTransform (fun x ↦ ↑(Smooth1 SmoothingF ε x)) z * ↑X ^ z
        have bigO_holoMatch : holoMatch =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
          unfold holoMatch fTempC fTempRR SmoothedChebyshevIntegrand
          simp only [Complex.re_add_im]
          have : (fun z ↦
              (-(deriv riemannZeta) z / riemannZeta z * MellinTransform (fun x ↦ ↑(Smooth1 SmoothingF ε x)) z * ↑X ^ z -
              MellinTransform (fun x ↦ ↑(Smooth1 SmoothingF ε x)) 1 * ↑X / (z - 1))) =
              (fun z ↦ (f z * g z - 1 * g 1 / (z - 1))) := by
            apply funext
            intro x
            simp[f, g]
            rw[mul_assoc]
          rw[this]
          have g_holc : HolomorphicOn g U := by
            unfold HolomorphicOn DifferentiableOn
            intro u uInU
            refine DifferentiableAt.differentiableWithinAt ?_
            simp[g]
            refine DifferentiableAt.mul ?_ ?_
            have hε : ε ∈ Set.Ioo 0 1 := by exact ⟨ε_pos, ε_lt_one⟩
            have hu : 0 < u.re := by
              simp[U] at uInU
              unfold Complex.Rectangle Set.uIcc at uInU
              rw[Complex.mem_reProdIm] at uInU
              obtain ⟨uReIn, uImIn⟩ := uInU
              have : min (↑σ₁ - ↑T * Complex.I).re (1 + (↑(Real.log X))⁻¹ + ↑T * Complex.I).re = σ₁ := by
                rw[Complex.sub_re, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
                repeat rw[Complex.ofReal_re]
                repeat rw[Complex.ofReal_im]
                simp
                linarith
              rw[this] at uReIn
              have : σ₁ ≤ u.re := by exact uReIn.1
              linarith
            exact Smooth1MellinDifferentiable ContDiffSmoothingF suppSmoothingF hε SmoothingFnonneg mass_one hu
            unfold HPow.hPow instHPow
            simp
            apply DifferentiableAt.const_cpow
            exact differentiableAt_fun_id
            refine Or.inl ?_
            exact Complex.ofReal_ne_zero.mpr (by linarith only [X_gt])
          have U_in_nhds : U ∈ nhds 1 := by
            simp only [U]
            exact pInRectangleInterior
          have f_near_p : (f - fun (z : ℂ) => 1 * (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
            simp[f]
            have : ((fun z ↦ -(deriv riemannZeta) z / riemannZeta z) - fun z ↦ (z - 1)⁻¹) =
              (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) := by
              apply funext
              intro z
              simp
            rw[this]
            exact riemannZetaLogDerivResidueBigO
          exact ResidueMult g_holc U_in_nhds f_near_p
        have : ∃ V ∈ nhds 1, BddAbove (norm ∘ holoMatch '' (V \ {1})) := by exact IsBigO_to_BddAbove bigO_holoMatch
        obtain ⟨V, VInNhds_one, BddAboveV⟩ := this
        have : ∃ W ⊆ V, 1 ∈ W ∧ IsOpen W ∧ BddAbove (norm ∘ holoMatch '' (W \ {1})) := by
          rw[mem_nhds_iff] at VInNhds_one
          obtain ⟨W, WSubset, WOpen, one_in_W⟩ := VInNhds_one
          use W
          have : BddAbove (Norm.norm ∘ holoMatch '' (W \ {1})) := by
            have : Norm.norm ∘ holoMatch '' (W \ {1}) ⊆
              Norm.norm ∘ holoMatch '' (V \ {1}) := by
              exact Set.image_mono (by exact Set.sdiff_subset_sdiff_left WSubset)
            exact BddAbove.mono this BddAboveV
          exact ⟨WSubset, ⟨one_in_W, WOpen, this⟩⟩
        obtain ⟨W, WSubset, one_in_W, OpenW, BddAboveW⟩ := this
        have : (↑σ₁ - ↑T * Complex.I).Rectangle (1 + ↑(Real.log X)⁻¹ + ↑T * Complex.I) = U := by rfl
        rw[this] at holoMatchHoloOn ⊢
        have one_in_U : 1 ∈ U := by
          have U_in_nhds : U ∈ nhds 1 := by
            simp only [U]
            exact pInRectangleInterior
          exact mem_of_mem_nhds U_in_nhds
        have (h1 : 1 ∈ U) (h2 : 1 ∈ W) : U \ {1} = (U \ W) ∪ ((U ∩ W) \ {1}) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff]
          constructor
          intro ⟨hxU, hx1⟩
          by_cases hw : x ∈ W
          · right
            exact ⟨⟨hxU, hw⟩, hx1⟩
          · left
            exact ⟨hxU, hw⟩
          · intro h
            cases' h with h_left h_right
            have : x ≠ 1 := by
              intro x_eq_1
              rw[x_eq_1] at h_left
              exact h_left.2 h2
            · exact ⟨h_left.1, this⟩
            · exact ⟨h_right.1.1, h_right.2⟩
        rw[this one_in_U one_in_W]
        have : Norm.norm ∘ holoMatch '' (U \ W ∪ (U ∩ W) \ {1}) =
          Norm.norm ∘ holoMatch '' (U \ W) ∪ Norm.norm ∘ holoMatch '' ((U ∩ W) \ {1}) := by
          exact Set.image_union (Norm.norm ∘ holoMatch) (U \ W) ((U ∩ W) \ {1})
        rw[this]
        refine BddAbove.union ?_ ?_
        refine IsCompact.bddAbove_image ?_ ?_
        refine IsCompact.diff ?_ ?_
        unfold U Complex.Rectangle
        apply IsCompact.reProdIm
        unfold Set.uIcc
        exact isCompact_Icc
        unfold Set.uIcc
        exact isCompact_Icc
        exact OpenW
        refine Continuous.comp_continuousOn ?_ ?_
        exact continuous_norm
        have : HolomorphicOn holoMatch (U \ W) := by
          have : U \ W ⊆ U \ {1} := by
            intro x x_location
            obtain ⟨xInU, xOutW⟩ := x_location
            rw[Set.mem_sdiff]
            apply And.intro
            exact xInU
            rw[Set.mem_singleton_iff]
            intro x_eq_1
            rw[x_eq_1] at xOutW
            exact xOutW one_in_W
          exact DifferentiableOn.mono holoMatchHoloOn this
        unfold HolomorphicOn at this
        exact DifferentiableOn.continuousOn this
        have : Norm.norm ∘ holoMatch '' ((U ∩ W) \ {1}) ⊆
          Norm.norm ∘ holoMatch '' (W \ {1}) := by
          have : (U ∩ W) \ {1} ⊆ W \ {1} := by
            intro x x_location
            rw[Set.mem_sdiff] at x_location
            obtain ⟨⟨xInU, xInW⟩, xOut⟩ := x_location
            exact ⟨xInW, xOut⟩
          exact Set.image_mono this
        exact BddAbove.mono this BddAboveW

      obtain ⟨g, gHolo_Eq⟩ := existsDifferentiableOn_of_bddAbove
        pInRectangleInterior holoMatchHoloOn holoMatchBddAbove
      obtain ⟨gHolo, gEq⟩ := gHolo_Eq

      have zRe_le_wRe : (σ₁ - ↑T * Complex.I).re ≤ ((1 : ℝ) + (Real.log X)⁻¹ + T * Complex.I).re := by
        rw [hLeftRe, hRightRe]
        exact σ₁_lt_one.le.trans X_eq_gt_one.le
      have zIm_le_wIm : (σ₁ - ↑T * Complex.I).im ≤ ((1 : ℝ) + (Real.log X)⁻¹ + T * Complex.I).im := by
        rw [hLeftIm, hRightIm]
        linarith only [T_pos]
      have hres := ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm
        pInRectangleInterior gHolo gEq
      unfold RectangleIntegral' at hres
      simp only [smul_eq_mul] at hres
      rw [rectangleIntegral_symm] at hres
      calc
        r / (2 * ↑Real.pi * Complex.I) = (1 / (2 * ↑Real.pi * Complex.I)) * r := by
          rw [one_div, div_eq_mul_inv, mul_comm]
        _ = m := by
          simpa only [r, m, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
            Complex.ofReal_mul, Complex.ofReal_ofNat] using hres

    let c : ℂ := 1 / (2 * ↑Real.pi * Complex.I)
    have hc : c = 1 / (2 * ↑Real.pi * Complex.I) := rfl
    have result := smoothedChebyshevPull1_algebra (a₁ := a₁) (a₂ := a₂) hc hc hkey hclose
    simpa only [a₁, a₂, c, m, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat] using result

end Erdos970
