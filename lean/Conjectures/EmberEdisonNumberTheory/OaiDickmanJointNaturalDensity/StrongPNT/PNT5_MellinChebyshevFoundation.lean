import Mathlib.Analysis.MellinInversion
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.ZetaBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.ZetaConj
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.SmoothExistence
import Mathlib.Algebra.Group.Support
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.ZetaZeroFree

/-
Adapted from https://github.com/math-inc/strongpnt/blob/2f5835c322314f55f1026ec2f139d704b7c45c69/StrongPNT/Erdos970/PNT5_Strong.lean
Apache License 2.0.
-/

open Complex Set Filter Asymptotics

namespace Erdos970

open Set Function Filter Complex Real

noncomputable abbrev MellinTransform : (ℝ → ℂ) → ℂ → ℂ := mellin

lemma MellinTransform_integral (f : ℝ → ℂ) (s : ℂ) :
    MellinTransform f s = ∫ x in Set.Ioi (0 : ℝ), f x * (x : ℂ) ^ (s - 1) := by
  simp only [MellinTransform, mellin, smul_eq_mul, mul_comm]

lemma MellinTransform_eq : MellinTransform = (mellin : (ℝ → ℂ) → ℂ → ℂ) := by
  rfl

noncomputable def MellinInverseTransform (F : ℂ → ℂ) (σ : ℝ) (x : ℝ) : ℂ :=
  VerticalIntegral' (fun s ↦ x ^ (-s) * F s) σ

lemma MellinInverseTransform_eq (σ : ℝ) (f : ℂ → ℂ) :
    MellinInverseTransform f σ = mellinInv σ f := by
  unfold mellinInv MellinInverseTransform VerticalIntegral' VerticalIntegral
  beta_reduce; ext x
  rw [← smul_assoc, smul_eq_mul (b := Complex.I), div_mul]; simp

theorem MellinInversion (σ : ℝ) {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) (hf : MellinConvergent f σ)
    (hFf : VerticalIntegrable (mellin f) σ) (hfx : ContinuousAt f x) :
    MellinInverseTransform (MellinTransform f) σ x = f x := by
  rw [MellinInverseTransform_eq]
  exact mellinInv_mellin_eq σ f hx hf hFf hfx

noncomputable def ChebyshevPsi (x : ℝ) : ℝ :=
  (Finset.range ⌊x + 1⌋₊).sum ArithmeticFunction.vonMangoldt

theorem LogDerivativeDirichlet (s : ℂ) (hs : 1 < s.re) :
    - deriv riemannZeta s / riemannZeta s = ∑' n, ArithmeticFunction.vonMangoldt n / (n : ℂ) ^ s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    dsimp [LSeriesSummable] at this
    convert! this using 1
    funext n
    by_cases h : n = 0 <;> simp [LSeries.term, h]

noncomputable abbrev SmoothedChebyshevIntegrand (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ → ℂ :=
  fun s ↦ (- deriv riemannZeta s) / riemannZeta s *
    MellinTransform ((Smooth1 SmoothingF ε) ·) s * (X : ℂ) ^ s

noncomputable def SmoothedChebyshev (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ :=
  VerticalIntegral' (SmoothedChebyshevIntegrand SmoothingF ε X) ((1 : ℝ) + (Real.log X)⁻¹)

open ComplexConjugate

set_option maxHeartbeats 1600000 in
lemma smoothedChebyshevIntegrand_conj {SmoothingF : ℝ → ℝ} {ε X : ℝ} (Xpos : 0 < X) (s : ℂ) :
    SmoothedChebyshevIntegrand SmoothingF ε X (conj s) = conj (SmoothedChebyshevIntegrand SmoothingF ε X s) := by
  unfold SmoothedChebyshevIntegrand
  simp only [map_mul, map_div₀, map_neg]
  have h1 : deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := deriv_riemannZeta_conj s
  have h2 : riemannZeta (conj s) = conj (riemannZeta s) := riemannZeta_conj s
  have h3 : MellinTransform ((Smooth1 SmoothingF ε) ·) (conj s) =
      conj (MellinTransform ((Smooth1 SmoothingF ε) ·) s) := by
    simp_rw [MellinTransform_integral]
    rw [← integral_conj]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x xpos
    simp only [map_mul, Complex.conj_ofReal]
    congr 1
    nth_rw 1 [← map_one conj]
    rw [← map_sub, Complex.cpow_conj, Complex.conj_ofReal]
    rw [Complex.arg_ofReal_of_nonneg xpos.le]
    exact Real.pi_ne_zero.symm
  have h4 : (X : ℂ) ^ conj s = conj ((X : ℂ) ^ s) := by
    rw [Complex.cpow_conj, Complex.conj_ofReal]
    rw [Complex.arg_ofReal_of_nonneg Xpos.le]
    exact Real.pi_ne_zero.symm
  rw [h1, h2, h3, h4]

open MeasureTheory

private theorem continuous_mellinLine (σ : ℝ) :
    Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

set_option maxHeartbeats 1500000 in
lemma SmoothedChebyshevDirichlet_aux_integrable {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Set.Ioi 0, SmoothingF x / x = 1)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    MeasureTheory.Integrable
      (fun (y : ℝ) ↦ MellinTransform (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + y * Complex.I)) := by
  obtain ⟨c, cpos, hc⟩ := MellinOfSmooth1b diffSmoothingF suppSmoothingF
  have hmajor : MeasureTheory.Integrable (fun t : ℝ => (c / ε) * (1 / (1 + t ^ 2))) := by
    simpa only [one_div] using integrable_inv_one_add_sq.const_mul (c / ε)
  have hline : Continuous (fun t : ℝ ↦
      MellinTransform (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + t * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      linarith only [σ_gt]
    have hd := Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF
      ⟨εpos, ε_lt_one⟩ SmoothingFpos mass_one ht
    exact ContinuousAt.comp' hd.continuousAt ((continuous_mellinLine σ).continuousAt (x := t))
  have hbound (t : ℝ) :
      ‖MellinTransform (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + t * Complex.I)‖ ≤
        (c / ε) * (1 / (1 + t ^ 2)) := by
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by
      simp [Complex.add_re, Complex.mul_re]
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by
      simp [Complex.add_im, Complex.mul_im]
    have hnorm : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      ring
    have hhalf : 0 < σ / 2 := by linarith only [σ_gt]
    have hlow : σ / 2 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
      rw [hre]
      linarith only [σ_gt]
    have hupp : ((σ : ℂ) + (t : ℂ) * Complex.I).re ≤ 2 := hre.symm ▸ σ_le
    have hM := hc (σ / 2) hhalf ((σ : ℂ) + (t : ℂ) * Complex.I) hlow hupp ε εpos ε_lt_one
    rw [hnorm] at hM
    have hden : 1 + t ^ 2 ≤ σ ^ 2 + t ^ 2 := by
      have hsquare : 1 ≤ σ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr σ_gt.le) (show 0 ≤ σ + 1 by linarith)]
      linarith only [hsquare]
    have hpos : 0 < ε * (1 + t ^ 2) :=
      mul_pos εpos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))
    calc
      _ ≤ c * (ε * (σ ^ 2 + t ^ 2))⁻¹ := hM
      _ ≤ c * (ε * (1 + t ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (inv_anti₀ hpos (mul_le_mul_of_nonneg_left hden εpos.le)) cpos.le
      _ = (c / ε) * (1 / (1 + t ^ 2)) := by
        rw [mul_inv_rev, div_eq_mul_inv, one_div]
        ring
  exact hmajor.mono' hline.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

lemma SmoothedChebyshevDirichlet_aux_tsum_integral {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Set.Ioi 0, SmoothingF x / x = 1) {X : ℝ}
    (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε)
    (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ (t : ℝ),
      ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (σ + t * Complex.I) *
        MellinTransform (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + t * Complex.I) * (X : ℂ) ^ (σ + t * Complex.I) =
    ∑' (n : ℕ),
      ∫ (t : ℝ), (ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (σ + ↑t * Complex.I) *
        MellinTransform (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * Complex.I) * (X : ℂ) ^ (σ + t * Complex.I) := by

  have cont_mellin_smooth : Continuous fun (a : ℝ) ↦
      MellinTransform (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑a * Complex.I) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hz : 0 < ((σ : ℂ) + (a : ℂ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      linarith only [σ_gt]
    have hd := Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF
      ⟨εpos, ε_lt_one⟩ SmoothingFpos mass_one hz
    exact ContinuousAt.comp' hd.continuousAt ((continuous_mellinLine σ).continuousAt (x := a))

  have re_eq (a : ℝ) : ((σ : ℂ) + (a : ℂ) * Complex.I).re = σ := by
    simp [Complex.add_re, Complex.mul_re]
  have abs_two (a : ℝ) (i : ℕ) :
      ‖(i : ℂ) ^ ((σ : ℂ) + ↑a * Complex.I)‖₊ = (i : NNReal) ^ σ := by
    apply NNReal.eq
    rw [coe_nnnorm, NNReal.coe_rpow, NNReal.coe_natCast,
      Complex.norm_natCast_cpow_of_re_ne_zero i (by rw [re_eq]; linarith only [σ_gt]), re_eq]

  rw [MeasureTheory.integral_tsum]
  have x_neq_zero : X ≠ 0 := by linarith
  . intro i
    by_cases i_eq_zero : i = 0
    . simpa [i_eq_zero] using (MeasureTheory.aestronglyMeasurable_const (b := (0 : ℂ)) (μ := MeasureTheory.volume))
    . apply Continuous.aestronglyMeasurable
      fun_prop (disch := simp[i_eq_zero, x_neq_zero])
  . rw [← lt_top_iff_ne_top]
    simp_rw [eNorm_mul, eNorm_eq_nnNorm, nnNorm_div, ← norm_toNNReal, Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [re_eq, nnNorm_real]
    simp_rw [MeasureTheory.lintegral_mul_const' (↑(X ^ σ).toNNReal) _ ENNReal.coe_ne_top,
      ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top

    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]

    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    . rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ)
        (by simpa only [Complex.ofReal_re] using σ_gt)).norm
      rw [LSeries.term_def]
      split_ifs with h <;> simp[h]
    . simp_rw [← eNorm_eq_nnNorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_eNorm]
      exact SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos suppSmoothingF
            mass_one εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral

theorem SmoothedChebyshevDirichlet {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (mass_one: ∫ x in Set.Ioi (0 : ℝ), SmoothingF x / x = 1)
    {X : ℝ} (X_gt : 3 < X) {ε : ℝ} (εpos: 0 < ε) (ε_lt_one : ε < 1) :
    SmoothedChebyshev SmoothingF ε X =
      ∑' n, ArithmeticFunction.vonMangoldt n * Smooth1 SmoothingF ε (n / X) := by
  dsimp [SmoothedChebyshev, SmoothedChebyshevIntegrand, VerticalIntegral', VerticalIntegral]
  set σ : ℝ := 1 + (Real.log X)⁻¹
  have log_gt : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt (by linarith : 0 < X)]
    linarith [Real.exp_one_lt_d9]
  have σ_gt : 1 < σ := by
    simp only [σ]
    have : 0 < (Real.log X)⁻¹ := by
      simp only [inv_pos]
      linarith
    linarith
  have σ_le : σ ≤ 2 := by
    simp only [σ]
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  calc
    _ = 1 / (2 * Real.pi * Complex.I) * (Complex.I * ∫ (t : ℝ), ∑' n, ArithmeticFunction.vonMangoldt n / (n : ℂ) ^ (σ + ↑t * Complex.I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * Complex.I) * X ^ (σ + ↑t * Complex.I)) := ?_
    _ = 1 / (2 * Real.pi * Complex.I) * (Complex.I * ∑' n, ∫ (t : ℝ), ArithmeticFunction.vonMangoldt n / (n : ℂ) ^ (σ + ↑t * Complex.I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * Complex.I) * X ^ (σ + ↑t * Complex.I)) := ?_
    _ = 1 / (2 * Real.pi * Complex.I) * (Complex.I * ∑' n, ArithmeticFunction.vonMangoldt n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * Complex.I) * (X / (n : ℂ)) ^ (σ + ↑t * Complex.I)) := ?_
    _ = 1 / (2 * Real.pi) * (∑' n, ArithmeticFunction.vonMangoldt n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * Complex.I) * (X / (n : ℂ)) ^ (σ + ↑t * Complex.I)) := ?_
    _ = ∑' n, ArithmeticFunction.vonMangoldt n * (1 / (2 * Real.pi) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * Complex.I) * (X / (n : ℂ)) ^ (σ + ↑t * Complex.I)) := ?_
    _ = ∑' n, ArithmeticFunction.vonMangoldt n * (1 / (2 * Real.pi) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * Complex.I) * ((n : ℂ) / X) ^ (-(σ + ↑t * Complex.I))) := ?_
    _ = _ := ?_
  · congr; ext t
    rw [LogDerivativeDirichlet]
    · rw [← tsum_mul_right, ← tsum_mul_right]
    · simp [σ_gt]
  · congr
    exact SmoothedChebyshevDirichlet_aux_tsum_integral diffSmoothingF SmoothingFpos
      suppSmoothingF mass_one (by linarith) εpos ε_lt_one σ_gt σ_le
  · field_simp; congr; ext n; rw [← MeasureTheory.integral_const_mul]; congr; ext t
    by_cases n_ne_zero : n = 0; simp [n_ne_zero]
    rw [mul_div_assoc, mul_assoc]
    congr
    rw [(div_eq_iff ?_).mpr]
    have := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ)) (r := σ + t * Complex.I) ?_ ?_
    push_cast at this ⊢
    rw [mul_comm Complex.I (↑t : ℂ)]
    rw [← this, div_mul_cancel₀]
    · simp only [ne_eq, Nat.cast_eq_zero, n_ne_zero, not_false_eq_true]
    · apply div_nonneg (by linarith : 0 ≤ X); simp
    · simp
    · simp only [ne_eq, cpow_eq_zero_iff, Nat.cast_eq_zero, not_and, not_not]
      intro hn; exfalso; exact n_ne_zero hn
  · conv => rw [← mul_assoc, div_mul]; lhs; lhs; rhs; simp
  · simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
  · have hpow (n : ℕ) (s : ℂ) : ((n : ℂ) / (X : ℂ)) ^ (-s) =
        ((X : ℂ) / (n : ℂ)) ^ s := by
      have hbase : (n : ℂ) / (X : ℂ) = (((n : ℝ) / X : ℝ) : ℂ) := by norm_cast
      calc
        _ = ((((n : ℝ) / X : ℝ) : ℂ) ^ s)⁻¹ := by rw [Complex.cpow_neg, hbase]
        _ = ((((n : ℝ) / X : ℝ) : ℂ)⁻¹) ^ s :=
          (Complex.inv_cpow_ofReal_nonneg (div_nonneg (Nat.cast_nonneg n)
            (by linarith : 0 ≤ X)) s).symm
        _ = _ := by rw [← hbase, inv_div]
    simp_rw [hpow]
  · push_cast
    congr
    ext n
    by_cases n_zero : n = 0; simp [n_zero]
    have n_pos : 0 < n := by
      simpa only [n_zero, gt_iff_lt, false_or] using (Nat.eq_zero_or_pos n)
    congr
    rw [(by rw [div_mul]; simp : 1 / (2 * Real.pi) = 1 / (2 * Real.pi * Complex.I) * Complex.I), mul_assoc]
    conv => lhs; rhs; rhs; rhs; intro t; rw [mul_comm]; norm_cast
    have := MellinInversion σ (f := fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (x := n / X)
      ?_ ?_ ?_ ?_
    · beta_reduce at this
      dsimp [MellinInverseTransform, VerticalIntegral] at this
      rw [this]
    · exact div_pos (by exact_mod_cast n_pos) (by linarith : 0 < X)
    · exact Smooth1MellinConvergent diffSmoothingF suppSmoothingF
        ⟨εpos, ε_lt_one⟩ SmoothingFpos mass_one
        (show 0 < ((σ : ℂ)).re by rw [Complex.ofReal_re]; linarith)
    · exact SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos
        suppSmoothingF mass_one εpos ε_lt_one σ_gt σ_le
    · exact ContinuousAt.comp' Complex.continuous_ofReal.continuousAt
        (Smooth1ContinuousAt diffSmoothingF SmoothingFpos suppSmoothingF εpos (by positivity))

theorem SmoothedChebyshevClose_aux {Smooth1 : (ℝ → ℝ) → ℝ → ℝ → ℝ} (SmoothingF : ℝ → ℝ)
    (c₁ : ℝ) (c₁_pos : 0 < c₁) (c₁_lt : c₁ < 1)
    (c₂ : ℝ) (c₂_pos : 0 < c₂) (c₂_lt : c₂ < 2) (hc₂ : ∀ (ε x : ℝ), ε ∈ Set.Ioo 0 1 → 1 + c₂ * ε ≤ x → Smooth1 SmoothingF ε x = 0)
    (C : ℝ) (C_eq : C = 6 * (3 * c₁ + c₂))
    (ε : ℝ) (ε_pos : 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (X_pos : 0 < X) (X_gt_three : 3 < X) (X_bound_1 : 1 ≤ X * ε * c₁) (X_bound_2 : 1 ≤ X * ε * c₂)
    (smooth1BddAbove : ∀ (n : ℕ), 0 < n → Smooth1 SmoothingF ε (↑n / X) ≤ 1)
    (smooth1BddBelow : ∀ (n : ℕ), 0 < n → Smooth1 SmoothingF ε (↑n / X) ≥ 0)
    (smoothIs1 : ∀ (n : ℕ), 0 < n → ↑n ≤ X * (1 - c₁ * ε) → Smooth1 SmoothingF ε (↑n / X) = 1)
    (smoothIs0 : ∀ (n : ℕ), 1 + c₂ * ε ≤ ↑n / X → Smooth1 SmoothingF ε (↑n / X) = 0) :
  ‖(↑((∑' (n : ℕ), ArithmeticFunction.vonMangoldt n * Smooth1 SmoothingF ε (↑n / X))) : ℂ) -
        ↑((Finset.range ⌊X + 1⌋₊).sum ⇑ArithmeticFunction.vonMangoldt)‖ ≤
    C * ε * X * Real.log X := by
  norm_cast

  let F := Smooth1 SmoothingF ε

  let n₀ := ⌈X * (1 - c₁ * ε)⌉₊

  have n₀_pos : 0 < n₀ := by
    simp only [Nat.ceil_pos, n₀]
    subst C_eq
    simp_all only [Set.mem_Ioo, and_imp, ge_iff_le, implies_true, mul_pos_iff_of_pos_left, sub_pos]
    exact (mul_le_of_le_one_right c₁_pos.le ε_lt_one.le).trans_lt c₁_lt

  have n₀_inside_le_X : X * (1 - c₁ * ε) ≤ X := by
    nth_rewrite 2 [← mul_one X]
    apply mul_le_mul_of_nonneg_left _ X_pos.le
    apply sub_le_self
    positivity

  have n₀_le : n₀ ≤ X * ((1 - c₁ * ε)) + 1 := by
    simp only [n₀]
    apply le_of_lt
    exact Nat.ceil_lt_add_one (by bound)

  have n₀_gt : X * ((1 - c₁ * ε)) ≤ n₀ := by
    simp only [n₀]
    exact Nat.le_ceil (X * (1 - c₁ * ε))

  have sumΛ : Summable (fun (n : ℕ) ↦ ArithmeticFunction.vonMangoldt n * F (n / X)) := by
    exact (summable_of_ne_finset_zero fun a s=>mul_eq_zero_of_right _
    (hc₂ _ _ (by trivial) ((le_div_iff₀ X_pos).2 (Nat.ceil_le.1 (not_lt.1
    (s ∘ Finset.mem_range.2))))))

  have sumΛn₀ (n₀ : ℕ) : Summable (fun n ↦ ArithmeticFunction.vonMangoldt (n + n₀) * F ((n + n₀) / X)) := by exact_mod_cast sumΛ.comp_injective fun Q=>by valid

  rw[← Summable.sum_add_tsum_nat_add' (k := n₀) (mod_cast sumΛn₀ n₀)]

  let n₁ := ⌊X * (1 + c₂ * ε)⌋₊

  have n₁_pos : 0 < n₁ := by
      dsimp only [n₁]
      apply Nat.le_floor
      rw[Nat.succ_eq_add_one, zero_add]
      norm_cast
      apply one_le_mul_of_one_le_of_one_le (by linarith)
      apply le_add_of_nonneg_right
      positivity

  have n₁_ge : X * (1 + c₂ * ε) - 1 ≤ n₁ := by
    simp only [tsub_le_iff_right, n₁]
    exact le_of_lt (Nat.lt_floor_add_one (X * (1 + c₂ * ε)))

  have n₁_le : (n₁ : ℝ) ≤ X * (1 + c₂ * ε) := by
    simp only [n₁]
    exact Nat.floor_le (by bound)

  have n₁_ge_n₀ : n₀ ≤ n₁ := by
    have hn : (n₀ : ℝ) ≤ (n₁ : ℝ) := by linarith
    exact_mod_cast hn

  have n₁_sub_n₀ : (n₁ : ℝ) - n₀ ≤ X * ε * (c₂ + c₁) := by
    calc
      (n₁ : ℝ) - n₀ ≤ X * (1 + c₂ * ε) - n₀ := by
                        exact sub_le_sub_right n₁_le ↑n₀
       _            ≤ X * (1 + c₂ * ε) - (X * (1 - c₁ * ε)) := by
          exact tsub_le_tsub_left n₀_gt (X * (1 + c₂ * ε))
       _            = X * ε * (c₂ + c₁) := by ring

  have : (∑' (n : ℕ), ArithmeticFunction.vonMangoldt (n + n₀ : ) * F ((n + n₀ : ) / X)) =
    (∑ n ∈ Finset.range (n₁ - n₀), ArithmeticFunction.vonMangoldt (n + n₀) * F ((n + n₀) / X)) +
    (∑' (n : ℕ), ArithmeticFunction.vonMangoldt (n + n₁ : ) * F ((n + n₁ : ) / X)) := by
    rw[← Summable.sum_add_tsum_nat_add' (k := n₁ - n₀)]
    congr! 5
    · simp only [Nat.cast_add]
    · omega
    · congr! 1
      norm_cast
      omega
    · convert sumΛn₀ ((n₁ - n₀) + n₀) using 4
      · omega
      · congr! 1
        norm_cast
        omega

  rw [this]
  clear this

  have : (∑' (n : ℕ), ArithmeticFunction.vonMangoldt (n + n₁) * F (↑(n + n₁) / X)) = ArithmeticFunction.vonMangoldt (n₁) * F (↑n₁ / X) := by
    have : (∑' (n : ℕ), ArithmeticFunction.vonMangoldt (n + n₁) * F (↑(n + n₁) / X)) = ArithmeticFunction.vonMangoldt (n₁) * F (↑n₁ / X) + (∑' (n : ℕ), ArithmeticFunction.vonMangoldt (n + 1 + n₁) * F (↑(n + 1 + n₁) / X)) := by
      let fTemp := fun n ↦ ArithmeticFunction.vonMangoldt (n + n₁) * F ((↑n + ↑n₁) / X)
      have sum_fTemp : Summable fTemp := by exact sumΛn₀ n₁
      have hTemp (n : ℕ): fTemp n = ArithmeticFunction.vonMangoldt (n + n₁) * F (↑(n + n₁) / X) := by rw[Nat.cast_add]
      have : ∑' (n : ℕ), ArithmeticFunction.vonMangoldt (n + n₁) * F (↑(n + n₁) / X) = ∑' (n : ℕ), fTemp n := by exact Eq.symm (tsum_congr hTemp)
      rw[this]
      have (n : ℕ): fTemp (n + 1) = ArithmeticFunction.vonMangoldt (n + 1 + n₁) * F (↑(n + 1 + n₁) / X) := by exact hTemp (n + 1)
      have : ∑' (n : ℕ), ArithmeticFunction.vonMangoldt (n + 1 + n₁) * F (↑(n + 1 + n₁) / X) = ∑' (n : ℕ), fTemp (n + 1) := by exact Eq.symm (tsum_congr this)
      rw[this]
      have : ArithmeticFunction.vonMangoldt n₁ * F (↑n₁ / X) = fTemp 0 := by
        dsimp only [fTemp]
        rw[← Nat.cast_add, zero_add]
      rw[this]
      exact Summable.tsum_eq_zero_add (sumΛn₀ n₁)
    rw[this]
    apply add_eq_left.mpr
    convert tsum_zero with n
    have : n₁ ≤ n + (n₁) := by exact Nat.le_add_left (n₁) n
    convert mul_zero _
    convert smoothIs0 (n + 1 + n₁) ?_
    rw[← mul_le_mul_iff_left₀ X_pos]
    have : ↑(n + 1 + n₁) / X * X = ↑(n + 1 + n₁) := by field_simp
    rw[this]
    have : (1 + c₂ * ε) * X = 1 + (X * (1 + c₂ * ε) - 1) := by ring
    rw[this, Nat.cast_add, Nat.cast_add]
    exact add_le_add (by bound) n₁_ge

  rw [this]
  clear this

  have X_le_floor_add_one : X ≤ ↑⌊X + 1⌋₊ := by
    rw[Nat.floor_add_one, Nat.cast_add, Nat.cast_one]
    have temp : X ≤ ↑⌈X⌉₊ := by exact Nat.le_ceil X
    have : (⌈X⌉₊ : ℝ) ≤ ↑⌊X⌋₊ + 1 := by exact_mod_cast Nat.ceil_le_floor_add_one X
    exact Preorder.le_trans X (↑⌈X⌉₊) (↑⌊X⌋₊ + 1) temp this
    positivity

  have floor_X_add_one_le_self : ↑⌊X + 1⌋₊ ≤ X + 1 := by exact Nat.floor_le (by positivity)

  have : ∑ x ∈ Finset.range ⌊X + 1⌋₊, ArithmeticFunction.vonMangoldt x =
      (∑ x ∈ Finset.range n₀, ArithmeticFunction.vonMangoldt x) +
      ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ArithmeticFunction.vonMangoldt (x + ↑n₀) := by
    simp only [add_comm _ n₀]
    rw [← Finset.sum_range_add, Nat.add_sub_of_le]
    dsimp only [n₀]
    refine Nat.ceil_le.mpr ?_
    exact Preorder.le_trans (X * (1 - c₁ * ε)) X (↑⌊X + 1⌋₊) n₀_inside_le_X X_le_floor_add_one
  rw [this]
  clear this

  have : ∑ n ∈ Finset.range n₀, ArithmeticFunction.vonMangoldt n * F (↑n / X) =
      ∑ n ∈ Finset.range n₀, ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases n_zero : n = 0
    · rw [n_zero]
      simp only [ArithmeticFunction.map_zero, CharP.cast_eq_zero, zero_div, zero_mul]
    · convert mul_one _
      convert smoothIs1 n (Nat.zero_lt_of_ne_zero n_zero) ?_
      simp only [Finset.mem_range, n₀] at hn
      have : (n < ⌈X * (1 - c₁ * ε)⌉₊) → (n ≤ ⌊X * (1 - c₁ * ε)⌋₊) := by
        intro n_lt
        by_contra hcontra

        rw[not_le] at hcontra

        have temp1: (⌊X * (1 - c₁ * ε)⌋₊).succ.succ ≤ n.succ := by
          apply Nat.succ_le_succ
          exact Nat.succ_le_of_lt hcontra
        have : n.succ ≤ ⌈X * (1 - c₁ * ε)⌉₊ := by exact Nat.succ_le_of_lt hn
        have temp2: ⌊X * (1 - c₁ * ε)⌋₊ + 2 = (⌊X * (1 - c₁ * ε)⌋₊ + 1) + 1 := by ring
        have : ⌊X * (1 - c₁ * ε)⌋₊ + 2 ≤ ⌈X * (1 - c₁ * ε)⌉₊ := by
          rw[temp2, ← Nat.succ_eq_add_one, ← Nat.succ_eq_add_one]
          exact Nat.le_trans temp1 hn
        rw[← and_not_self_iff (⌊X * (1 - c₁ * ε)⌋₊ + 2 ≤ ⌈X * (1 - c₁ * ε)⌉₊), not_le]
        apply And.intro
        exact this
        rw[temp2, ← Nat.succ_eq_add_one, Nat.lt_succ_iff]
        exact Nat.ceil_le_floor_add_one (X * (1 - c₁ * ε))
      exact (Nat.le_floor_iff' n_zero).mp (this hn)

  rw [this, sub_eq_add_neg, add_assoc, add_assoc]
  nth_rewrite 3 [add_comm]
  nth_rewrite 2 [← add_assoc]
  rw [← add_assoc, ← add_assoc, ← sub_eq_add_neg]
  clear this

  have :
    ∑ n ∈ Finset.range n₀, ArithmeticFunction.vonMangoldt n + (∑ n ∈ Finset.range (n₁ - n₀), ArithmeticFunction.vonMangoldt (n + n₀) * F ((↑n + ↑n₀) / X)) -
      (∑ x ∈ Finset.range n₀, ArithmeticFunction.vonMangoldt x + ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ArithmeticFunction.vonMangoldt (x + n₀))
      =
      (∑ n ∈ Finset.range (n₁ - n₀), ArithmeticFunction.vonMangoldt (n + n₀) * F ((↑n + ↑n₀) / X)) -
      (∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ArithmeticFunction.vonMangoldt (x + n₀)) := by
    ring
  rw [this]
  clear this

  have :
    ‖∑ n ∈ Finset.range (n₁ - n₀), ArithmeticFunction.vonMangoldt (n + n₀) * F ((↑n + ↑n₀) / X) - ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ArithmeticFunction.vonMangoldt (x + n₀) + ArithmeticFunction.vonMangoldt n₁ * F (↑n₁ / X)‖
    ≤
    (∑ n ∈ Finset.range (n₁ - n₀), ‖ArithmeticFunction.vonMangoldt (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖) +
      ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖ArithmeticFunction.vonMangoldt (x + n₀)‖ +
      ‖ArithmeticFunction.vonMangoldt n₁‖ * ‖F (↑n₁ / X)‖:= by
    apply norm_add_le_of_le
    apply norm_sub_le_of_le
    apply norm_sum_le_of_le
    intro b hb
    exact norm_mul_le_of_le (by rfl) (by rfl)
    apply norm_sum_le_of_le
    intro b hb
    rfl
    exact_mod_cast norm_mul_le_of_le (by rfl) (by rfl)

  refine this.trans ?_

  clear this

  have vonBnd1 :
    ∀ n ∈ Finset.range (n₁ - n₀), ‖ArithmeticFunction.vonMangoldt (n + n₀)‖ ≤ Real.log (X * (1 + c₂ * ε)) := by
    intro n hn
    have n_add_n0_le_n1: (n : ℝ) + n₀ ≤ n₁ := by
      apply le_of_lt
      rw[Finset.mem_range] at hn
      rw[← add_lt_add_iff_right (-↑n₀), add_neg_cancel_right, add_comm, ← sub_eq_neg_add]
      exact_mod_cast hn
    have inter1: ‖ ArithmeticFunction.vonMangoldt (n + n₀)‖ ≤ Real.log (↑n + ↑n₀) := by
      rw[Real.norm_of_nonneg, ← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
      apply ArithmeticFunction.vonMangoldt_nonneg
    have inter2: Real.log (↑n + ↑n₀) ≤ Real.log (↑n₁) := by exact_mod_cast Real.log_le_log (by positivity) n_add_n0_le_n1
    have inter3: Real.log (↑n₁) ≤ Real.log (X * (1 + c₂ * ε)) := by exact Real.log_le_log (by bound) (by linarith)
    exact inter1.trans (inter2.trans inter3)

  have bnd1 :
    ∑ n ∈ Finset.range (n₁ - n₀), ‖ArithmeticFunction.vonMangoldt (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖
    ≤ (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) := by
    have : (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) = (∑ n ∈ Finset.range (n₁ - n₀), Real.log (X * (1 + c₂ * ε))) := by
      rw[← Nat.cast_sub]
      nth_rewrite 1 [← Finset.card_range (n₁ - n₀)]
      rw[Finset.cast_card, Finset.sum_const, smul_one_mul]
      exact Eq.symm (Finset.sum_const (Real.log (X * (1 + c₂ * ε))))
      exact n₁_ge_n₀
    rw [this]
    apply Finset.sum_le_sum
    intro n hn
    rw [← mul_one (Real.log (X * (1 + c₂ * ε)))]
    apply mul_le_mul (vonBnd1 _ hn) _ (norm_nonneg _) (Real.log_nonneg (by bound))
    rw[Real.norm_of_nonneg, ← Nat.cast_add]
    dsimp only [F]
    apply smooth1BddAbove
    bound
    rw[← Nat.cast_add]
    dsimp only [F]
    apply smooth1BddBelow
    bound

  have bnd2 :
    ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖ArithmeticFunction.vonMangoldt (x + n₀)‖ ≤ (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) := by
    have : (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) = (∑ n ∈ Finset.range (⌊X + 1⌋₊ - n₀), Real.log (X + 1)) := by
      rw[← Nat.cast_sub]
      nth_rewrite 1 [← Finset.card_range (⌊X + 1⌋₊ - n₀)]
      rw[Finset.cast_card, Finset.sum_const, smul_one_mul]
      exact Eq.symm (Finset.sum_const (Real.log (X + 1)))
      simp only [Nat.ceil_le, n₀]
      exact Preorder.le_trans (X * (1 - c₁ * ε)) X (↑⌊X + 1⌋₊) n₀_inside_le_X X_le_floor_add_one
    rw[this]
    apply Finset.sum_le_sum
    intro n hn
    have n_add_n0_le_X_add_one: (n : ℝ) + n₀ ≤ X + 1 := by
      rw[Finset.mem_range] at hn
      rw[← add_le_add_iff_right (-↑n₀), add_assoc, ← sub_eq_add_neg, sub_self, add_zero, ← sub_eq_add_neg]
      have temp: (n : ℝ) < ⌊X + 1⌋₊ - n₀ := by
        rw[← Nat.cast_sub, Nat.cast_lt]
        exact hn
        simp only [Nat.ceil_le, n₀]
        exact le_trans n₀_inside_le_X X_le_floor_add_one
      have : ↑⌊X + 1⌋₊ - ↑n₀ ≤ X + 1 - ↑n₀ := by
        apply sub_le_sub_right floor_X_add_one_le_self
      exact le_of_lt (lt_of_le_of_lt' this temp)
    have inter1: ‖ ArithmeticFunction.vonMangoldt (n + n₀)‖ ≤ Real.log (↑n + ↑n₀) := by
      rw[Real.norm_of_nonneg, ← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
      apply ArithmeticFunction.vonMangoldt_nonneg
    apply le_trans inter1
    exact_mod_cast Real.log_le_log (by positivity) (n_add_n0_le_X_add_one)

  have largeSumBound := add_le_add bnd1 bnd2

  clear vonBnd1 bnd1 bnd2

  have inter1 : Real.log (X * (1 + c₂ * ε)) ≤ Real.log (3 * X) := by
    apply Real.log_le_log (by positivity)
    have const_le_2: 1 + c₂ * ε ≤ 3 := by
      have : (3 : ℝ) = 1 + 2 := by ring
      rw[this]
      apply add_le_add_right
      rw[← mul_one 2]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw[mul_comm]
    exact mul_le_mul const_le_2 (by rfl) (by positivity) (by positivity)

  have inter2 : (↑n₁ - ↑n₀) * Real.log (X * (1 + c₂ * ε)) ≤ (X * ε * (c₂ + c₁)) * (Real.log (X) + Real.log (3)) := by
    apply mul_le_mul n₁_sub_n₀ _ (Real.log_nonneg (by linarith)) (by positivity)
    rw[← Real.log_mul (by positivity) (by positivity)]
    nth_rewrite 3 [mul_comm]
    exact inter1

  have inter3 : (X * ε * (c₂ + c₁)) * (Real.log (X) + Real.log (3)) ≤ 2 * (X * ε * (c₂ + c₁)) * (Real.log (X)) := by
    nth_rewrite 3 [mul_assoc]
    rw[two_mul, mul_add]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (by linarith)

  have inter4 : (↑n₁ - ↑n₀) * Real.log (X * (1 + c₂ * ε)) ≤ 2 * (X * ε * (c₁ + c₂)) * (Real.log (X)) := by
    nth_rewrite 2 [add_comm]
    exact le_trans inter2 inter3

  clear inter2 inter3

  have inter6 : (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) ≤ 2 * (X * ε * c₁) * (Real.log (X) + Real.log (3)) := by
    apply mul_le_mul _ _ (Real.log_nonneg (by linarith)) (by positivity)
    have : 2 * (X * ε * c₁) = (X * (1 + ε * c₁)) - (X * (1 - ε * c₁)) := by ring
    rw[this]
    apply sub_le_sub
    have : X + 1 ≤ X * (1 + ε * c₁) := by
      ring_nf
      rw[add_comm, add_le_add_iff_left]
      exact X_bound_1
    exact le_trans floor_X_add_one_le_self this
    nth_rewrite 2 [mul_comm]
    exact n₀_gt
    rw[← Real.log_mul (by positivity) (by norm_num), mul_comm]
    exact Real.log_le_log (by positivity) (by linarith)

  have inter7: 2 * (X * ε * c₁) * (Real.log (X) + Real.log (3)) ≤ 4 * (X * ε * c₁) * Real.log (X) := by
    have : (4 : ℝ) = 2 + 2 := by ring
    rw[this, mul_add]
    nth_rewrite 5 [mul_assoc]
    rw[add_mul]
    apply add_le_add
    nth_rewrite 1 [mul_assoc]
    rfl
    nth_rewrite 1 [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left <| Real.log_le_log (by positivity) (by linarith)
    positivity

  have inter9: (↑n₁ - ↑n₀) * Real.log (X * (1 + c₂ * ε)) + (↑⌊X + 1⌋₊ - ↑n₀) * Real.log (X + 1) ≤
    2 * (X * ε * (3 * c₁ + c₂)) * Real.log X := by
    have : 2 * (X * ε * (3 * c₁ + c₂)) = 2 * (X * ε * (c₁ + c₂)) + 4 * (X * ε * c₁) := by ring
    rw[this, add_mul]
    exact add_le_add inter4 <| le_trans inter6 inter7

  have largeSumBound2 : ∑ n ∈ Finset.range (n₁ - n₀), ‖ArithmeticFunction.vonMangoldt (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖ + ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖ArithmeticFunction.vonMangoldt (x + n₀)‖ ≤
    2 * (X * ε * (3 * c₁ + c₂)) * Real.log X := by
    exact le_trans largeSumBound inter9

  clear largeSumBound inter4 inter9

  have inter2 : ‖ArithmeticFunction.vonMangoldt n₁‖ * ‖F (↑n₁ / X)‖ ≤ Real.log (X * (1 + c₂ * ε)) := by
    rw[← mul_one (Real.log (X * (1 + c₂ * ε)))]
    apply mul_le_mul _ _ (norm_nonneg _) (Real.log_nonneg (by bound))
    rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact le_trans ArithmeticFunction.vonMangoldt_le_log <| Real.log_le_log (mod_cast n₁_pos) n₁_le
    rw[Real.norm_of_nonneg]
    apply smooth1BddAbove _ n₁_pos
    apply smooth1BddBelow _ n₁_pos

  have largeSumBound3 : ∑ n ∈ Finset.range (n₁ - n₀), ‖ArithmeticFunction.vonMangoldt (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖ + ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖ArithmeticFunction.vonMangoldt (x + n₀)‖ +
    ‖ArithmeticFunction.vonMangoldt n₁‖ * ‖F (↑n₁ / X)‖ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * Real.log X + Real.log (3 * X) := by exact add_le_add largeSumBound2 (le_trans inter2 inter1)
  clear inter1 inter2 largeSumBound2

  have largeSumBound4 : ∑ n ∈ Finset.range (n₁ - n₀), ‖ArithmeticFunction.vonMangoldt (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖ + ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖ArithmeticFunction.vonMangoldt (x + n₀)‖ +
    ‖ArithmeticFunction.vonMangoldt n₁‖ * ‖F (↑n₁ / X)‖ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * (2 * Real.log X + Real.log (3)) := by
    nth_rewrite 2 [two_mul, add_assoc]
    rw [← Real.log_mul (by positivity) (by positivity), mul_comm X 3]
    apply le_trans largeSumBound3
    nth_rewrite 2 [mul_add]
    apply add_le_add_right
    nth_rewrite 1 [← one_mul (Real.log (3 * X))]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
    linarith

  clear largeSumBound3

  have largeSumBoundFinal : ∑ n ∈ Finset.range (n₁ - n₀), ‖ArithmeticFunction.vonMangoldt (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖ + ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖ArithmeticFunction.vonMangoldt (x + n₀)‖ +
    ‖ArithmeticFunction.vonMangoldt n₁‖ * ‖F (↑n₁ / X)‖ ≤ (6 * (X * ε * (3 * c₁ + c₂))) * Real.log (X) := by
    apply le_trans largeSumBound4
    rw[mul_add]
    have : (6 : ℝ) = 4 + 2 := by ring
    rw[this, add_mul, add_mul]
    apply add_le_add
    ring_nf
    rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (by linarith)

  clear largeSumBound4

  rw[C_eq]
  linear_combination largeSumBoundFinal

theorem SmoothedChebyshevClose {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Set.Ioi 0, SmoothingF x / x = 1) :
    ∃ C > 0, ∀ (X : ℝ) (_ : 3 < X) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1) (_ : 2 < X * ε),
    ‖SmoothedChebyshev SmoothingF ε X - ChebyshevPsi X‖ ≤ C * ε * X * Real.log X := by
  have vonManBnd (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log

  obtain ⟨c₁, c₁_pos, c₁_eq, hc₁⟩ := Smooth1Properties_below suppSmoothingF mass_one

  obtain ⟨c₂, c₂_pos, c₂_eq, hc₂⟩ := Smooth1Properties_above suppSmoothingF

  have c₁_lt : c₁ < 1 := by
    rw[c₁_eq]
    exact lt_trans (Real.log_two_lt_d9) (by norm_num)

  have c₂_lt : c₂ < 2 := by
    rw[c₂_eq]
    nth_rewrite 3 [← mul_one 2]
    apply mul_lt_mul'
    rfl
    exact lt_trans (Real.log_two_lt_d9) (by norm_num)
    exact Real.log_nonneg (by norm_num)
    positivity

  let C : ℝ := 6 * (3 * c₁ + c₂)
  have C_eq : C = 6 * (3 * c₁ + c₂) := rfl

  clear_value C

  have Cpos : 0 < C := by
    rw [C_eq]
    positivity

  refine ⟨C, Cpos, fun X X_ge_C ε εpos ε_lt_one ↦ ?_⟩
  unfold ChebyshevPsi

  have X_gt_zero : (0 : ℝ) < X := by linarith

  have X_ne_zero : X ≠ 0 := by linarith

  have n_on_X_pos {n : ℕ} (npos : 0 < n) :
      0 < n / X := by
    have : (0 : ℝ) < n := by exact_mod_cast npos
    positivity

  have smooth1BddAbove (n : ℕ) (npos : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≤ 1 :=
    Smooth1LeOne SmoothingFnonneg mass_one εpos (n_on_X_pos npos)

  have smooth1BddBelow (n : ℕ) (npos : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≥ 0 :=
    Smooth1Nonneg SmoothingFnonneg (n_on_X_pos npos) εpos

  have smoothIs1 (n : ℕ) (npos : 0 < n) (n_le : n ≤ X * (1 - c₁ * ε)) :
      Smooth1 SmoothingF ε (↑n / X) = 1 := by
    apply hc₁ (ε := ε) (n / X) εpos (n_on_X_pos npos)
    exact (div_le_iff₀' X_gt_zero).mpr n_le

  have smoothIs0 (n : ℕ) (n_le : (1 + c₂ * ε) ≤ n / X) :=
    hc₂ (ε := ε) (n / X) ⟨εpos, ε_lt_one⟩ n_le

  have ε_pos: ε > 0 := by linarith
  have X_pos: X > 0 := by linarith
  have X_gt_three : 3 < X := by linarith

  intro X_bound

  have X_bound_1 : 1 ≤ X * ε * c₁ := by
    rw[c₁_eq, ← div_le_iff₀]
    have : 1 / Real.log 2 < 2 := by
      nth_rewrite 2 [← one_div_one_div 2]
      rw[one_div_lt_one_div]
      exact lt_of_le_of_lt (by norm_num) (Real.log_two_gt_d9)
      exact Real.log_pos (by norm_num)
      norm_num
    apply le_of_lt
    exact gt_trans X_bound this
    exact Real.log_pos (by norm_num)

  have X_bound_2 : 1 ≤ X * ε * c₂ := by
    rw[c₂_eq, ← div_le_iff₀]
    have : 1 / (2 * Real.log 2) < 2 := by
      nth_rewrite 3 [← one_div_one_div 2]
      rw[one_div_lt_one_div, ← one_mul (1 / 2)]
      apply mul_lt_mul
      norm_num
      apply le_of_lt
      exact lt_trans (by norm_num) (Real.log_two_gt_d9)
      all_goals norm_num
      exact Real.log_pos (by norm_num)

    apply le_of_lt
    exact gt_trans X_bound this
    norm_num
    exact Real.log_pos (by norm_num)

  rw [SmoothedChebyshevDirichlet diffSmoothingF SmoothingFnonneg suppSmoothingF
    mass_one (by linarith) εpos ε_lt_one]

  convert SmoothedChebyshevClose_aux SmoothingF c₁ c₁_pos c₁_lt c₂ c₂_pos c₂_lt hc₂ C C_eq ε ε_pos ε_lt_one
    X X_pos X_gt_three X_bound_1 X_bound_2 smooth1BddAbove smooth1BddBelow smoothIs1 smoothIs0

 noncomputable def sigma1Of (A T : ℝ) : ℝ := 1 - A / Real.log T

noncomputable def I₁ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * (Complex.I * (∫ t : ℝ in Iic (-T),
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * Complex.I)))

noncomputable def I₂ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * Complex.I)))

noncomputable def I₃₇ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * (Complex.I * (∫ t in (-T)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * Complex.I)))

noncomputable def I₈ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ + T * Complex.I)))

noncomputable def I₉ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * (Complex.I * (∫ t : ℝ in Set.Ici T,
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * Complex.I)))

noncomputable def I₃ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * (Complex.I * (∫ t in (-T)..(-3),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * Complex.I)))

noncomputable def I₇ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * (Complex.I * (∫ t in (3 : ℝ)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * Complex.I)))

noncomputable def I₄ (SmoothingF : ℝ → ℝ) (ε X σ₁ σ₂ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - 3 * Complex.I)))

noncomputable def I₆ (SmoothingF : ℝ → ℝ) (ε X σ₁ σ₂ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ + 3 * Complex.I)))

noncomputable def I₅ (SmoothingF : ℝ → ℝ) (ε X σ₂ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * (Complex.I * (∫ t in (-3)..3,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₂ + t * Complex.I)))

theorem realDiff_of_complexDiff {f : ℂ → ℂ} (s : ℂ) (hf : DifferentiableAt ℂ f s) :
    ContinuousAt (fun (x : ℝ) ↦ f (s.re + x * Complex.I)) s.im := by
  apply ContinuousAt.comp _ (by fun_prop)
  convert hf.continuousAt
  simp

theorem riemannZeta_bdd_on_vertical_lines {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) (t : ℝ) :
  ∃ c > 0, ‖riemannZeta (σ₀ + t * Complex.I)‖ ≤ c :=
  by
    let s := σ₀ + t * Complex.I
    let s_re : ℂ  := σ₀

    have H : s.re = σ₀ := by
          rw [add_re, ofReal_re, mul_re, ofReal_re, I_re, I_im]
          simp

    have non_neg : σ₀ ≠ 0 := by
      by_contra h
      rw [h] at σ₀_gt
      norm_cast at σ₀_gt

    have pos : s.re > 1 := by exact lt_of_lt_of_eq σ₀_gt (id (Eq.symm H))
    have pos_triv : s_re.re > 1 := by exact σ₀_gt

    have series := LSeries_one_eq_riemannZeta pos
    rw [← series]

    have identity : ∀(n : ℕ), ‖LSeries.term 1 s n‖ = 1 / n^σ₀ := by
      unfold LSeries.term
      intro n
      by_cases h0 : n = 0
      · simp [*]
      · simp [*]
        push Not at h0
        have C : n > 0 := by exact Nat.zero_lt_of_ne_zero h0
        have T :=  Complex.norm_natCast_cpow_of_pos C s
        rw [H] at T
        exact T

    have summable : Summable (fun (n : ℕ) ↦  ‖LSeries.term 1 s n‖) := by
      simp [identity]
      exact σ₀_gt

    have B := calc
      ‖∑' (n : ℕ), LSeries.term 1 s n‖ ≤ ∑' (n : ℕ), ‖LSeries.term 1 s n‖ := norm_tsum_le_tsum_norm summable
      _                                ≤ ∑' (n : ℕ), (1 / ↑n^σ₀) := by simp [← identity]
      _                                ≤ norm (∑' (n : ℕ), (1 / ↑n^σ₀) : ℝ ) := Real.le_norm_self _
      _                                ≤ 1 + norm (∑' (n : ℕ), (1 / ↑n^σ₀) : ℝ ) := by linarith

    let c : ℝ := 1 + norm (∑' (n : ℕ), (1 / ↑n^σ₀) : ℝ )

    have c_is_pos : c > 0 := by positivity
    use (1 + norm (∑' (n : ℕ), (1 / ↑n^σ₀) : ℝ ))
    exact ⟨c_is_pos, B⟩

theorem summable_real_iff_summable_coe_complex (f : ℕ → ℝ) :
    Summable f ↔ Summable (fun n => (f n : ℂ)) := by
  constructor

  · intro ⟨s, hs⟩
    use (s : ℂ)
    exact hasSum_ofReal.mpr hs

  · intro ⟨s, hs⟩
    use s.re
    have h_re : HasSum (fun n => ((f n : ℂ)).re) s.re :=
      by exact hasSum_re hs
    simpa using! h_re

theorem cast_pow_eq (n : ℕ) (σ₀ : ℝ):
  (↑((↑n : ℝ) ^ σ₀) : ℂ )  = (↑n : ℂ) ^ (↑σ₀ : ℂ) := by
    have U : (↑n : ℝ) ≥ 0 := by exact Nat.cast_nonneg' n
    have endit := Complex.ofReal_cpow U σ₀
    exact endit

theorem strongPnt_summable_complex_then_summable_real_part (f : ℕ → ℂ) :
  Summable f → Summable (fun n ↦ (f n).re) := by
    intro ⟨s, hs⟩
    use s.re
    have h_re : HasSum (fun n => ((f n : ℂ)).re) s.re :=
      by exact hasSum_re hs
    convert h_re using 1

theorem strongPnt_dlog_riemannZeta_bdd_on_vertical_lines_generalized :
  ∀(σ₀ σ₁ : ℝ), ∀(t : ℝ), 1 < σ₀ → σ₀ ≤ σ₁ →
    ‖(- (deriv riemannZeta) (σ₁ + t * Complex.I) / riemannZeta (σ₁ + t * Complex.I))‖ ≤ ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by
  intro σ₀ σ₁ t σ₀_gt_one σ₀_lt_σ₁

  let s₁ := σ₁ + t * Complex.I
  have s₁_re_eq_sigma : s₁.re = σ₁ := by
    rw [Complex.add_re (σ₁) (t * Complex.I)]
    rw [Complex.ofReal_re σ₁]
    rw [Complex.mul_I_re]
    simp [*]

  have s₀_re_eq_sigma : (↑σ₀ : ℂ).re = σ₀ := by
    rw [Complex.ofReal_re σ₀]

  let s₀ := σ₀

  have σ₁_gt_one : 1 < σ₁ := by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := by exact σ₀_gt_one

  have s₁_re_geq_one : 1 < s₁.re := by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  have s₁_re_coerce_geq_one : 1 < (↑s₁.re : ℂ).re := by exact s₁_re_geq_one
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries

  have summable_von_mangoldt : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁.re i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one

  have summable_von_mangoldt_at_σ₀ : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) σ₀ i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one

  have summable_re_von_mangoldt : Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁.re i).re) := by
    exact strongPnt_summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁.re) summable_von_mangoldt

  have summable_re_von_mangoldt_at_σ₀ : Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) σ₀ i).re) := by
    exact strongPnt_summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) σ₀) summable_von_mangoldt_at_σ₀

  have positivity : ∀(n : ℕ), ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁ n‖ = (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s₁.re n).re := by
    intro n
    calc
      ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁ n‖ = ArithmeticFunction.vonMangoldt n / ‖(↑n : ℂ)^(s₁ : ℂ)‖ := by
        unfold LSeries.term
        by_cases h : n = 0
        · simp [*]
        · push Not at h
          simp [*]

      _ = ArithmeticFunction.vonMangoldt n / (↑n)^s₁.re := by
        by_cases h : n = 0
        · simp [*]
        · rw [Complex.norm_natCast_cpow_of_pos]
          push Not at h
          exact Nat.zero_lt_of_ne_zero h

      _ = (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s₁.re n).re := by
        unfold LSeries.term
        by_cases h : n = 0
        · simp [*]
        · simp [*]
          push Not at h
          ring_nf
          rw [Complex.re_ofReal_mul (ArithmeticFunction.vonMangoldt n)]
          ring_nf
          rw [Complex.inv_re]
          rw [Complex.cpow_ofReal_re]
          simp [*]
          left
          have N : (0 : ℝ) ≤ ↑n := by exact Nat.cast_nonneg' n
          have T2 : ((↑n : ℂ) ^ (↑σ₁ : ℂ)).re = (↑n : ℝ)^σ₁ := by exact rfl
          have T1 : ((↑n : ℂ ) ^ (↑σ₁ : ℂ)).im = 0 := by
            have hp := (Complex.ofReal_cpow N σ₁).symm
            simp only [← Complex.ofReal_natCast n, hp, Complex.ofReal_im]

          simp [Complex.normSq_apply]
          simp [T1, T2]

  have summable_abs_value : Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁ i‖) := by
    rw [summable_congr positivity]
    exact summable_re_von_mangoldt

  have triangle_ineq : ‖LSeries (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁‖ ≤ ∑' (n : ℕ), ↑‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁ n‖ :=
    norm_tsum_le_tsum_norm summable_abs_value

  have bounded_by_sum_of_re : ‖LSeries (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁‖ ≤ ∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s₁.re) n).re :=
    by
      simp [positivity] at triangle_ineq
      exact triangle_ineq

  have sum_of_re_commutes : ∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s₁.re) n).re = (∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s₁.re) n)).re :=
    (Complex.re_tsum (summable_von_mangoldt)).symm

  have re_of_sum_bdd_by_norm : (∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s₁.re) n)).re  ≤ ‖∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s₁.re) n)‖ :=
    Complex.re_le_norm (∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s₁.re) n))

  have ineq_s₁_s₀ : ∀(n : ℕ),
    (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s₁.re n).re ≤ (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) σ₀ n).re :=
  by
    intro n
    unfold LSeries.term
    by_cases h : n = 0
    · simp [*]
    · push Not at h
      simp [*]
      have H : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      ring_nf
      rw [Complex.re_ofReal_mul (ArithmeticFunction.vonMangoldt n) ((↑n : ℂ) ^ (↑σ₁ : ℂ))⁻¹]
      rw [Complex.re_ofReal_mul (ArithmeticFunction.vonMangoldt n) ((↑n : ℂ) ^ (↑σ₀ : ℂ))⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ H
      · simp [Complex.inv_re]
        have R1 : ((↑n : ℂ) ^ (↑σ₀ : ℂ)).re = (↑n : ℝ) ^ σ₀ := rfl
        have R2 : ((↑n : ℂ) ^ (↑σ₁ : ℂ)).re = (↑n : ℝ) ^ σ₁ := rfl
        have geq : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h
        have geq_zero : 0 ≤ n := Nat.zero_le n
        have n_geq_one : (1 : ℝ) ≤ ↑n := by
          norm_cast
        have n_geq_pos : (0 : ℝ) ≤ ↑n := by
          norm_cast
        have n_gt_pos : (0 : ℝ) < (↑n) := by
          norm_cast

        have I1 : ((↑n : ℂ) ^ (↑σ₀ : ℂ)).im = 0 := by
            have hp := (Complex.ofReal_cpow n_geq_pos σ₀).symm
            simp only [← Complex.ofReal_natCast n, hp, Complex.ofReal_im]

        have I2 : ((↑n : ℂ) ^ (↑σ₁ : ℂ)).im = 0 := by
            have hp := (Complex.ofReal_cpow n_geq_pos σ₁).symm
            simp only [← Complex.ofReal_natCast n, hp, Complex.ofReal_im]

        simp [Complex.normSq_apply, R1, R2, I1, I2]
        have P1 : 0 < (↑n : ℝ)^σ₁ := Real.rpow_pos_of_pos n_gt_pos σ₁
        have P2 : 0 < (↑n : ℝ)^σ₀ := Real.rpow_pos_of_pos n_gt_pos σ₀

        have N : (↑n : ℝ)^σ₀ ≤ (↑n : ℝ)^σ₁ :=
          Real.rpow_le_rpow_of_exponent_le n_geq_one σ₀_lt_σ₁
        apply inv_anti₀
        · exact P2
        · exact N

  have Z :=
    by
      calc
        ‖LSeries (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁‖ ≤ ∑' (n : ℕ), ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁ n‖
            := norm_tsum_le_tsum_norm summable_abs_value
      _ ≤ ∑' (n : ℕ), (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s₁.re n).re := by simp [←positivity]
      _ ≤ ∑' (n : ℕ), (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) σ₀ n).re := by
          refine Summable.tsum_mono ?_ ?_ ineq_s₁_s₀
          · exact summable_re_von_mangoldt
          · exact summable_re_von_mangoldt_at_σ₀
      _ = (∑' (n : ℕ), (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) σ₀ n)).re := (Complex.re_tsum (summable_von_mangoldt_at_σ₀)).symm
      _ ≤ ‖∑' (n : ℕ), (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) σ₀ n)‖ := Complex.re_le_norm (∑' (n : ℕ), LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) σ₀ n)
      _ = ‖- (deriv riemannZeta) (σ₀) / riemannZeta (σ₀)‖ := by
          simp only [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one)]
          unfold LSeries
          rfl
      _ = ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by
        rw [← s₀_re_eq_sigma]
        simp [*]

  exact Z

theorem strongPnt_triv_bound_zeta :
  ∃C ≥ 0, ∀(σ₀ t : ℝ), 1 < σ₀ → ‖- (deriv riemannZeta) (σ₀ + t * Complex.I) / riemannZeta (σ₀ + t * Complex.I)‖ ≤ (σ₀ - 1)⁻¹ + C
  := by

      let ⟨U, ⟨U_in_nhds, zeta_residue_on_U⟩⟩ := riemannZetaLogDerivResidue

      let ⟨open_in_U, ⟨open_in_U_subs_U, open_in_U_is_open, one_in_open_U⟩⟩ := mem_nhds_iff.mp U_in_nhds

      let ⟨ε₀, ⟨ε_pos, metric_ball_around_1_is_in_U'⟩⟩ := EMetric.isOpen_iff.mp open_in_U_is_open (1 : ℂ) one_in_open_U

      let ε := if ε₀ = ⊤ then ENNReal.ofReal 1 else ε₀
      have O1 : ε ≠ ⊤ := by
        by_cases h : ε₀ = ⊤
        · unfold ε
          simp [*]
        · unfold ε
          simp [*]

      have metric_ball_around_1_is_in_U :
        Metric.eball (1 : ℂ) ε ⊆ U := by
          by_cases h : ε₀ = ⊤
          · unfold ε
            simp [*]
            have T : Metric.eball (1 : ℂ) 1 ⊆ Metric.eball 1 ε₀ := by
              rw [h]
              exact Metric.eball_subset_eball (by simp)
            exact subset_trans (subset_trans T metric_ball_around_1_is_in_U') open_in_U_subs_U

          · unfold ε

            simp [h]
            exact subset_trans metric_ball_around_1_is_in_U' open_in_U_subs_U

      have O2 : ε ≠ 0 := by
        by_cases h : ε₀ = ⊤
        · unfold ε
          simp [*]
        · unfold ε
          simp [*]
          exact pos_iff_ne_zero.mp ε_pos

      let metric_ball_around_1 := Metric.eball (1 : ℂ) ε
      let ε_div_two := ε / 2
      let boundary := ENNReal.toReal (1 + ε_div_two)

      let ⟨bound, ⟨bound_pos, bound_prop⟩⟩ :=
          BddAbove.exists_ge zeta_residue_on_U 0

      have boundary_geq_one : 1 < boundary := by
          unfold boundary
          have Z : (1 : ENNReal).toReal = 1 := by rfl
          rw [←Z]
          have U : ε_div_two ≠ ⊤ := by
            refine ENNReal.div_ne_top O1 ?_
            simp
          simp
          simp [ENNReal.toReal_add _ U]
          refine ENNReal.toReal_pos ?_ ?_
          · unfold ε_div_two
            simp [*]
          · exact U

      let const : ℝ := bound
      let final_const : ℝ := (boundary - 1)⁻¹ + const
      have boundary_inv_pos : 0 < (boundary - 1)⁻¹ := by
        ring_nf
        apply inv_pos_of_pos
        simp [*]

      have final_const_pos : final_const ≥ 0 := by
        unfold final_const
        simp [*]
        have Z :=
          by
            calc
              0 ≤ (boundary - 1)⁻¹ := by simp; linarith
              _ ≤ (boundary - 1)⁻¹ + const := by unfold const; simp [bound_pos]

        exact Z

      have const_le_final_const : const ≤ final_const := by
        calc
          const ≤ (boundary - 1)⁻¹ + const := by simp; linarith
          _ = final_const := by rfl

      have const_pos : const ≥ 0 := by
        linarith

      use final_const
      use final_const_pos
      intro σ₀ t σ₀_gt

      by_cases h : σ₀ ≤ boundary
      · have σ₀_in_ball : (↑σ₀ : ℂ) ∈ metric_ball_around_1 := by
          unfold metric_ball_around_1
          unfold Metric.eball
          simp [*]
          have Z := edist_dist (↑σ₀) (↑1 : ℂ)
          rw [Z]
          have U := dist_eq_norm (↑σ₀) (↑1 : ℂ)
          rw [U]
          norm_cast
          have U : 0 ≤ σ₀ - 1 := by linarith
          have U1 : ‖σ₀ - 1‖ = σ₀ - 1 := Real.norm_of_nonneg U
          have U2 : ε ≠ ⊤ := by exact O1
          have U3 : 0 ≤ ε := by exact zero_le
          simp [Real.norm_of_nonneg U]
          simp [ENNReal.ofReal_lt_iff_lt_toReal U U2]
          have U4 : ENNReal.ofReal 1 ≠ ⊤ := by exact ENNReal.ofReal_ne_top
          have Z0 : ε_div_two.toReal < ε.toReal := by
            have T1 : ε ≠ ⊤ := by exact U2
            have T2 : ε ≠ 0 := by exact O2
            have T3 : ε_div_two < ε := by
              refine ENNReal.half_lt_self ?_ U2
              exact T2

            exact ENNReal.toReal_strict_mono T1 T3

          have Z := by
            calc
              σ₀ - 1 ≤ boundary - 1 := by linarith
              _ = ENNReal.toReal (1 + ε_div_two) - 1 := rfl
              _ = ENNReal.toReal (1 + ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1) := by simp
              _ ≤ ENNReal.toReal (1 + ε_div_two - ENNReal.ofReal 1) := ENNReal.le_toReal_sub U4
              _ = ENNReal.toReal (ε_div_two) := by simp only [ENNReal.ofReal_one, ENNReal.addLECancellable_iff_ne_top, ne_eq, ENNReal.one_ne_top, not_false_eq_true, AddLECancellable.add_tsub_cancel_left]
              _ < ε.toReal := Z0

          exact Z

        have σ₀_in_U : (↑σ₀ : ℂ) ∈ (U \ {1}) := by
          change (↑σ₀ : ℂ) ∈ U ∧ (↑σ₀ : ℂ) ∉ ({1} : Set ℂ)
          exact ⟨metric_ball_around_1_is_in_U σ₀_in_ball, fun h =>
            (ne_of_gt σ₀_gt) (Complex.ofReal_eq_one.mp (Set.mem_singleton_iff.mp h))⟩

        have bdd := Set.forall_mem_image.mp bound_prop (σ₀_in_U)
        simp [*] at bdd
        have Z :=
          calc
            ‖- (deriv riemannZeta) (σ₀ + t * Complex.I) / riemannZeta (σ₀ + t * Complex.I)‖ ≤ ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by
               have U := strongPnt_dlog_riemannZeta_bdd_on_vertical_lines_generalized σ₀ σ₀ t (σ₀_gt) (by simp)
               exact U
            _ = ‖- (deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by simp only [Complex.norm_div, norm_neg]
            _ = ‖(- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹) + (σ₀ - 1)⁻¹‖ := by simp only [Complex.norm_div, norm_neg, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel]
            _ ≤ ‖(- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹)‖ + ‖(σ₀ - 1)⁻¹‖ := by
              have Z := norm_add_le (- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹) ((σ₀ - 1)⁻¹)
              norm_cast at Z
            _ ≤ const + ‖(σ₀ - 1)⁻¹‖ := by
              have U := add_le_add_left bdd ‖(σ₀ - 1)⁻¹‖
              ring_nf at U
              ring_nf
              norm_cast at U
            _ ≤ const + (σ₀ - 1)⁻¹ := by
              simp [norm_inv]
              have pos : 0 ≤ σ₀ - 1 := by
                linarith
              simp [abs_of_nonneg pos]
            _ = (σ₀ - 1)⁻¹ + const := by
              rw [add_comm]
            _ ≤ (σ₀ - 1)⁻¹ + final_const := by
              simp [const_le_final_const]

        exact Z

      · push Not at h

        have boundary_geq_one : 1 < boundary := by
          unfold boundary
          have Z : (1 : ENNReal).toReal = 1 := by rfl
          rw [←Z]
          have U : ε_div_two ≠ ⊤ := by
            refine ENNReal.div_ne_top O1 ?_
            simp
          simp
          simp [ENNReal.toReal_add _ U]
          refine ENNReal.toReal_pos ?_ ?_
          · unfold ε_div_two
            simp [*]
          · exact U

        have boundary_in_ball : (↑boundary : ℂ) ∈ metric_ball_around_1 := by
          unfold metric_ball_around_1
          unfold Metric.eball
          simp [*]
          have Z := edist_dist (↑boundary) (↑1 : ℂ)
          rw [Z]
          have U := dist_eq_norm (↑boundary) (↑1 : ℂ)
          rw [U]
          norm_cast
          have U : 0 ≤ boundary - 1 := by linarith
          have U1 : ‖boundary - 1‖ = boundary - 1 := Real.norm_of_nonneg U
          have U2 : ε ≠ ⊤ := by exact O1
          have U3 : 0 ≤ ε := by exact zero_le
          simp [Real.norm_of_nonneg U]
          simp [ENNReal.ofReal_lt_iff_lt_toReal U U2]
          have U4 : ENNReal.ofReal 1 ≠ ⊤ := by exact ENNReal.ofReal_ne_top
          have Z0 : ε_div_two.toReal < ε.toReal := by
            have T1 : ε ≠ ⊤ := by exact U2
            have T2 : ε ≠ 0 := by exact O2
            have T3 : ε_div_two < ε := by
              refine ENNReal.half_lt_self ?_ U2
              exact T2

            exact ENNReal.toReal_strict_mono T1 T3

          have Z := by
            calc
              boundary - 1 ≤ boundary - 1 := by linarith
              _ = ENNReal.toReal (1 + ε_div_two) - 1 := rfl
              _ = ENNReal.toReal (1 + ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1) := by simp
              _ ≤ ENNReal.toReal (1 + ε_div_two - ENNReal.ofReal 1) := ENNReal.le_toReal_sub U4
              _ = ENNReal.toReal (ε_div_two) := by simp only [ENNReal.ofReal_one, ENNReal.addLECancellable_iff_ne_top, ne_eq, ENNReal.one_ne_top, not_false_eq_true, AddLECancellable.add_tsub_cancel_left]
              _ < ε.toReal := Z0

          exact Z

        have boundary_in_U : (↑boundary : ℂ) ∈ U \ {1} := by
          change (↑boundary : ℂ) ∈ U ∧ (↑boundary : ℂ) ∉ ({1} : Set ℂ)
          exact ⟨metric_ball_around_1_is_in_U boundary_in_ball, fun h =>
            (ne_of_gt boundary_geq_one) (Complex.ofReal_eq_one.mp (Set.mem_singleton_iff.mp h))⟩

        have bdd := Set.forall_mem_image.mp bound_prop (boundary_in_U)

        have Z :=
          calc
            ‖- (deriv riemannZeta) (σ₀ + t * Complex.I) / riemannZeta (σ₀ + t * Complex.I)‖ ≤ ‖(deriv riemannZeta) boundary / riemannZeta boundary‖ := by
               have U := strongPnt_dlog_riemannZeta_bdd_on_vertical_lines_generalized boundary σ₀ t (boundary_geq_one) (by linarith)
               exact U
            _ = ‖- (deriv riemannZeta) boundary / riemannZeta boundary‖ := by simp only [Complex.norm_div, norm_neg]
            _ = ‖(- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹) + (boundary - 1)⁻¹‖ := by simp only [Complex.norm_div, norm_neg, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel]
            _ ≤ ‖(- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹)‖ + ‖(boundary - 1)⁻¹‖ := by
              have Z := norm_add_le (- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹) ((boundary - 1)⁻¹)
              norm_cast at Z
            _ ≤ const + ‖(boundary - 1)⁻¹‖ := by
              have U9 := add_le_add_left bdd ‖(boundary - 1)⁻¹‖
              ring_nf at U9
              ring_nf
              norm_cast at U9
              norm_cast
              simp [*] at U9
              simp [*]
              exact U9

            _ ≤ const + (boundary - 1)⁻¹ := by
              simp [norm_inv]
              have pos : 0 ≤ boundary - 1 := by
                linarith
              simp [abs_of_nonneg pos]
            _ = (boundary - 1)⁻¹ + const := by
              rw [add_comm]
            _ = final_const := by rfl
            _ ≤ (σ₀ - 1)⁻¹ + final_const := by
              have H : 0 ≤ (σ₀ - 1)⁻¹ := by
                simp
                linarith

              simp [H]

        exact Z

def LogDerivZetaHasBound (A C : ℝ) : Prop := ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Set.Ici (1 - A / Real.log |t|)), ‖(deriv riemannZeta) (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)‖ ≤
    C * Real.log |t| ^ 9

def LogDerivZetaIsHoloSmall (σ₂ : ℝ) : Prop :=
    HolomorphicOn (fun (s : ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
    (((uIcc σ₂ 2)  ×ℂ (uIcc (-3) 3)) \ {1})

theorem dlog_riemannZeta_bdd_on_vertical_lines_explicit {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) :
  ∀(t : ℝ), ‖(-(deriv riemannZeta) (σ₀ + t * Complex.I) / riemannZeta (σ₀ + t * Complex.I))‖ ≤ ‖((deriv riemannZeta) σ₀ / riemannZeta σ₀)‖ := by

  intro t
  let s := σ₀ + t * Complex.I
  have s_re_eq_sigma : s.re = σ₀ := by
    rw [Complex.add_re (σ₀) (t * Complex.I)]
    rw [Complex.ofReal_re σ₀]
    rw [Complex.mul_I_re]
    simp [*]

  have s₀_geq_one : 1 < (↑σ₀ : ℂ).re := by exact σ₀_gt
  have s_re_geq_one : 1 < s.re := by exact lt_of_lt_of_eq σ₀_gt (id (Eq.symm s_re_eq_sigma))
  have s_re_coerce_geq_one : 1 < (↑s.re : ℂ).re := by exact s_re_geq_one
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s_re_geq_one)]
  unfold LSeries

  have summable_von_mangoldt : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s.re i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s_re_geq_one

  have summable_von_mangoldt_at_σ₀ : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) σ₀ i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₀_geq_one

  have summable_re_von_mangoldt : Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s.re i).re) := by
    exact strongPnt_summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s.re) summable_von_mangoldt

  have positivity : ∀(n : ℕ), ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s n‖ = (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s.re n).re := by
    intro n
    calc
      ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s n‖ = ArithmeticFunction.vonMangoldt n / ‖(↑n : ℂ)^(s : ℂ)‖ := by
        unfold LSeries.term
        by_cases h : n = 0
        · simp [*]
        · push Not at h
          simp [*]

      _ = ArithmeticFunction.vonMangoldt n / (↑n)^s.re := by
        by_cases h : n = 0
        · simp [*]
        · rw [Complex.norm_natCast_cpow_of_pos]
          push Not at h
          exact Nat.zero_lt_of_ne_zero h

      _ = (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s.re n).re := by
        unfold LSeries.term
        by_cases h : n = 0
        · simp [*]
        · simp [*]
          push Not at h
          ring_nf
          rw [Complex.re_ofReal_mul (ArithmeticFunction.vonMangoldt n)]
          ring_nf
          rw [Complex.inv_re]
          rw [Complex.cpow_ofReal_re]
          simp [*]
          left
          have N : (0 : ℝ) ≤ ↑n := by exact Nat.cast_nonneg' n
          have T2 : ((↑n : ℂ) ^ (↑σ₀ : ℂ)).re = (↑n : ℝ)^σ₀ := by exact rfl
          have T1 : ((↑n : ℂ) ^ (↑σ₀ : ℂ)).im = 0 := by
            change (((n : ℝ) : ℂ) ^ (σ₀ : ℂ)).im = 0
            rw [← Complex.ofReal_cpow N, Complex.ofReal_im]

          simp [Complex.normSq_apply]
          simp [T1, T2]

  have summable_abs_value : Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s i‖) := by
    rw [summable_congr positivity]
    exact summable_re_von_mangoldt

  have triangle_ineq : ‖LSeries (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s‖ ≤ ∑' (n : ℕ), ↑‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s n‖ :=
    norm_tsum_le_tsum_norm summable_abs_value

  have bounded_by_sum_of_re : ‖LSeries (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s‖ ≤ ∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s.re) n).re :=
    by
      simp [positivity] at triangle_ineq
      exact triangle_ineq

  have sum_of_re_commutes : ∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s.re) n).re = (∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s.re) n)).re :=
    (Complex.re_tsum (summable_von_mangoldt)).symm

  have re_of_sum_bdd_by_norm : (∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s.re) n)).re  ≤ ‖∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s.re) n)‖ :=
    Complex.re_le_norm (∑' (n : ℕ), (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s.re) n))

  have Z :=
    by
      calc
        ‖LSeries (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s‖ ≤ ∑' (n : ℕ), ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s n‖
            := norm_tsum_le_tsum_norm summable_abs_value
      _ ≤ ∑' (n : ℕ), (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s.re n).re := by simp [←positivity]
      _ = (∑' (n : ℕ), (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s.re n)).re := (Complex.re_tsum (summable_von_mangoldt)).symm
      _ ≤ ‖∑' (n : ℕ), (LSeries.term (fun n ↦ ArithmeticFunction.vonMangoldt n) s.re n)‖ := Complex.re_le_norm (∑' (n : ℕ), LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) (↑s.re) n)
      _ = ‖- (deriv riemannZeta) (↑s.re) / riemannZeta (↑s.re)‖ := by
          simp only [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s_re_coerce_geq_one)]
          unfold LSeries
          rfl
      _ = ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by
        rw [← s_re_eq_sigma]
        simp [*]

  exact Z

theorem dlog_riemannZeta_bdd_on_vertical_lines {σ₀ : ℝ} (σ₀_gt : 1 < σ₀)  :
  ∃ c > 0, ∀(t : ℝ), ‖(deriv riemannZeta) (σ₀ + t * Complex.I) / riemannZeta (σ₀ + t * Complex.I)‖ ≤ c := by

    let s_re : ℂ  := σ₀

    let new_const : ℝ := 1 + (↑(Norm.norm (∑' (n : ℕ), ‖LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) (↑ s_re : ℂ ) n‖)) : ℝ )
    have new_const_is_pos : new_const > 0 := by positivity

    use new_const
    use new_const_is_pos
    intro t

    let s := σ₀ + t * Complex.I

    have H : s.re = σ₀ := by
      simp [s, Complex.add_re, Complex.mul_re]
    have DD : (↑s.re : ℂ) = s_re := congrArg Complex.ofReal H
    have L : s_re = σ₀ := rfl

    have non_neg : σ₀ ≠ 0 := by
      by_contra h
      rw [h] at σ₀_gt
      norm_cast at σ₀_gt

    have pos : s.re > 1 := by exact lt_of_lt_of_eq σ₀_gt (id (Eq.symm H))
    have pos_triv : s_re.re > 1 := by exact σ₀_gt

    rw [← norm_neg, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div pos]

    have identity0 : ∀(n : ℕ), ‖LSeries.term 1 s n‖ = 1 / n^σ₀ := by
      unfold LSeries.term
      intro n
      by_cases h0 : n = 0
      · simp [*]
      · simp [*]
        push Not at h0
        have C : n > 0 := by exact Nat.zero_lt_of_ne_zero h0
        have T :=  Complex.norm_natCast_cpow_of_pos C s
        rw [H] at T
        exact T

    have O : ∀(s : ℂ), ∀(n : ℕ), s.re = σ₀ → (↑(‖LSeries.term (fun x ↦ (ArithmeticFunction.vonMangoldt x)) s n‖ : ℝ) : ℂ) = LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) (↑ s.re : ℂ ) n := by
      intro s n cond

      by_cases h1 : (n = 0)
      · simp [h1]
      · push Not at h1
        unfold LSeries.term
        simp [*]
        have U : |ArithmeticFunction.vonMangoldt n| = ArithmeticFunction.vonMangoldt n := abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)
        have R : n > 0 := by exact Nat.zero_lt_of_ne_zero h1
        rw [U]
        have Z := Complex.norm_natCast_cpow_of_pos R s
        rw [Z]
        rw [← L]

        by_cases h : (ArithmeticFunction.vonMangoldt n = 0)
        · simp [h]
        · norm_cast
          apply_fun (fun (w : ℂ) ↦ w * (↑ n : ℂ)^s_re  / (ArithmeticFunction.vonMangoldt n))
          · simp [*]
            ring_nf
            rw [mul_comm]
            nth_rewrite 1 [mul_assoc]
            simp [*]
            have := cast_pow_eq n σ₀
            rw [this]
            simp [*]

          · have G : (↑ n : ℂ)^s_re  / (ArithmeticFunction.vonMangoldt n) ≠ 0 := by
              have T : (↑ n : ℂ)^s_re ≠ 0 := by
                have T : n > 0 := by exact R
                have M : ∃(m : ℕ), n = m + 1 := by exact Nat.exists_eq_succ_of_ne_zero h1
                let ⟨m, pf⟩ := M
                have U := Complex.natCast_add_one_cpow_ne_zero m s_re
                rw [pf]
                push_cast
                exact U
              refine div_ne_zero T ?_
              push Not at h
              norm_cast
            have U := by exact mul_left_injective₀ G
            have T : (fun (x : ℂ) ↦ x * (↑ n : ℂ)^s_re  / (ArithmeticFunction.vonMangoldt n)) = (fun (x : ℂ) ↦ x * ((↑ n : ℂ)^s_re  / (ArithmeticFunction.vonMangoldt n))) := by funext x; exact mul_div_assoc x (↑n ^ s_re) ↑(ArithmeticFunction.vonMangoldt n)
            simp [←T] at U
            exact U

    have K : (fun (n : ℕ) ↦ ↑(‖LSeries.term (fun x ↦ (ArithmeticFunction.vonMangoldt x)) s n‖ : ℝ)) = (fun (n : ℕ) ↦ (LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) (↑ s.re : ℂ )  n )) := by
      funext n
      rw [O s n H]

    have K1 : (fun (n : ℕ) ↦ ↑(‖LSeries.term (fun x ↦ (ArithmeticFunction.vonMangoldt x)) (↑ s.re : ℂ) n‖ : ℝ)) = (fun (n : ℕ) ↦ (LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) (↑ s.re : ℂ )  n )) := by
      funext n
      rw [O (↑ s.re : ℂ) n H]
      simp [*]

    have D2 :  (fun (n : ℕ) ↦ ↑(‖LSeries.term (fun x ↦ (ArithmeticFunction.vonMangoldt x)) s n‖ : ℝ)) = (fun (n : ℕ) ↦ ↑(‖LSeries.term (fun x ↦ (ArithmeticFunction.vonMangoldt x)) (↑ s.re : ℂ)  n‖ : ℝ)) := by
      simp [← K]

    have S : Summable (fun n ↦ (↑(‖LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) s n‖ : ℝ) : ℝ  )) := by
      apply (summable_real_iff_summable_coe_complex (fun n ↦ (↑(‖LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) s n‖ : ℝ) : ℝ  ))).mpr
      rw [K]
      have T := ArithmeticFunction.LSeriesSummable_vonMangoldt (pos_triv)
      have U : s_re = s.re := by exact congrFun (congrArg Complex.mk (id (Eq.symm H))) 0
      simp [← U]
      exact T

    have C := calc
      ‖∑' (n : ℕ), (LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) s n)‖ ≤ ∑' (n : ℕ), ‖LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) s n‖ := norm_tsum_le_tsum_norm S

      _                                              ≤ norm (∑' (n : ℕ), ‖LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) s n‖) := by exact Real.le_norm_self (∑' (n : ℕ), ‖LSeries.term (fun x ↦ ↑(ArithmeticFunction.vonMangoldt x)) s n‖)
      _                                              = norm (∑' (n : ℕ), ‖LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) (↑ s.re : ℂ) n‖) := by simp [D2]
      _                                              ≤ 1 + norm (∑' (n : ℕ), ‖LSeries.term (fun x ↦ ArithmeticFunction.vonMangoldt x) ( ↑ s.re : ℂ) n‖ ) := by linarith
      _                                              = new_const := by rw [DD]

    exact C

theorem dlog_riemannZeta_bdd_on_vertical_lines' {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) :
  ∃ C > 0, ∀ (t : ℝ), ‖(deriv riemannZeta) (σ₀ + t * Complex.I) / riemannZeta (σ₀ + t * Complex.I)‖ ≤ C :=
  dlog_riemannZeta_bdd_on_vertical_lines σ₀_gt

end Erdos970
