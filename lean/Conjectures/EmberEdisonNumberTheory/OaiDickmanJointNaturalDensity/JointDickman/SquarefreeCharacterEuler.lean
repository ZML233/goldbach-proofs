import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFullArcLaw
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquare
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogIntervalSquareError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquareKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinPackets.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

noncomputable def mellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ S, (a n / (n : ℂ)) * additivePhase (-ξ * Real.log (n : ℝ))

noncomputable def mellinPacket (S : Finset ℕ) (a : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) :
    𝓢(ℝ, ℂ) :=
  ∑ n ∈ S, (a n / (n : ℂ)) • w.compSubConstCLM ℂ (Real.log (n : ℝ))

theorem mellinPacket_apply (S : Finset ℕ) (a : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) (v : ℝ) :
    mellinPacket S a w v =
      ∑ n ∈ S, (a n / (n : ℂ)) * w (v - Real.log (n : ℝ)) := by
  simp [mellinPacket, smul_eq_mul]

theorem fourier_schwartz_translate (w : 𝓢(ℝ, ℂ)) (u ξ : ℝ) :
    (𝓕 (w.compSubConstCLM ℂ u) : 𝓢(ℝ, ℂ)) ξ =
      additivePhase (-ξ * u) * (𝓕 w : 𝓢(ℝ, ℂ)) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  change (∫ v : ℝ, Real.fourierChar (-(v * ξ)) • w (v - u)) = _
  rw [← integral_add_right_eq_self (fun v : ℝ =>
    Real.fourierChar (-(v * ξ)) • w (v - u)) u]
  simp only [add_sub_cancel_right]
  have hphase (v : ℝ) : Real.fourierChar (-((v + u) * ξ)) =
      Real.fourierChar (-(u * ξ)) * Real.fourierChar (-(v * ξ)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hphase, Circle.smul_def, Circle.coe_mul, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  have he : (Real.fourierChar (-(u * ξ)) : ℂ) = additivePhase (-ξ * u) := by
    simp only [Real.fourierChar_apply, additivePhase]
    congr 1
    push_cast
    ring
  simp only [Circle.smul_def, he, smul_eq_mul]

theorem mellinPacket_fourier (S : Finset ℕ) (a : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕 (mellinPacket S a w) : 𝓢(ℝ, ℂ)) ξ =
      (𝓕 w : 𝓢(ℝ, ℂ)) ξ * mellinPolynomial S a ξ := by
  change (SchwartzMap.fourierTransformCLM ℂ (mellinPacket S a w)) ξ = _
  simp only [mellinPacket, map_sum, map_smul, SchwartzMap.fourierTransformCLM_apply,
    sum_apply, smul_apply, smul_eq_mul,
    fourier_schwartz_translate, mellinPolynomial, mul_sum]
  apply sum_congr rfl
  intro n _
  ring

theorem mellinPacket_energy (S : Finset ℕ) (a : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) :
    (∫ v : ℝ, ‖mellinPacket S a w v‖ ^ 2) =
      ∫ ξ : ℝ, ‖(𝓕 w : 𝓢(ℝ, ℂ)) ξ‖ ^ 2 * ‖mellinPolynomial S a ξ‖ ^ 2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier (mellinPacket S a w)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => by
    dsimp only
    rw [mellinPacket_fourier, norm_mul, mul_pow])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinPacketScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory
open scoped SchwartzMap FourierTransform

noncomputable def normalizedSchwartzScale (w : 𝓢(ℝ, ℂ)) (δ : ℝ) (hδ : 0 < δ) :
    𝓢(ℝ, ℂ) :=
  ((δ : ℂ)⁻¹) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 δ hδ.ne')).symm w

theorem normalizedSchwartzScale_apply (w : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    normalizedSchwartzScale w δ hδ v = w (v / δ) / (δ : ℂ) := by
  simp only [normalizedSchwartzScale, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply_symm, Units.val_inv_eq_inv_val,
    Units.val_mk0, smul_eq_mul, div_eq_mul_inv]
  ring

theorem normalizedSchwartzScale_fourier (w : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    (𝓕 (normalizedSchwartzScale w δ hδ) : 𝓢(ℝ, ℂ)) ξ =
      (𝓕 w : 𝓢(ℝ, ℂ)) (δ * ξ) := by
  let F : ℝ → ℂ := fun v =>
    Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) * w (v / δ)
  have hchange := Measure.integral_comp_mul_left F δ
  have hpoint (v : ℝ) : F (δ * v) =
      Complex.exp (((-2 * Real.pi * v * (δ * ξ) : ℝ) : ℂ) * Complex.I) * w v := by
    dsimp [F]
    rw [mul_div_cancel_left₀ v hδ.ne']
    congr 2
    push_cast
    ring
  have hfactor : (|δ⁻¹| : ℝ) = δ⁻¹ := abs_of_pos (inv_pos.mpr hδ)
  simp_rw [hpoint] at hchange
  rw [hfactor] at hchange
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = (δ : ℂ)⁻¹ * ∫ v : ℝ, F v := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by
        dsimp only
        rw [normalizedSchwartzScale_apply]
        dsimp [F]
        ring)
    _ = _ := by
      simpa only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv] using hchange.symm

theorem scaled_mellinPacket_energy (S : Finset ℕ) (a : ℕ → ℂ)
    (w : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    (∫ v : ℝ, ‖mellinPacket S a (normalizedSchwartzScale w δ hδ) v‖ ^ 2) =
      ∫ ξ : ℝ, ‖(𝓕 w : 𝓢(ℝ, ℂ)) (δ * ξ)‖ ^ 2 *
        ‖mellinPolynomial S a ξ‖ ^ 2 := by
  rw [mellinPacket_energy]
  simp only [normalizedSchwartzScale_fourier]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSpectralWeights.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open scoped SchwartzMap


theorem schwartz_cell_norm_sq_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℤ) (u : ℝ), (n : ℝ) ≤ u → u ≤ n + 1 →
      ‖w u‖ ^ 2 ≤ C / (1 + |(n : ℝ)|) ^ 4 := by
  let C := 2 * (SchwartzMap.seminorm ℝ 0 0 w + SchwartzMap.seminorm ℝ 2 0 w) + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨16 * C ^ 2, by positivity, ?_⟩
  intro n u hnu hun
  have h0 := SchwartzMap.norm_le_seminorm ℝ w u
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ w 2 u
  rw [Real.norm_eq_abs] at h2
  have hw : (1 + |u|) ^ 2 * ‖w u‖ ≤ C := by
    have hh := mul_nonneg (sq_nonneg (|u| - 1)) (norm_nonneg (w u))
    dsimp [C]
    nlinarith
  have hnu' : |(n : ℝ)| ≤ |u| + 1 := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self u, neg_abs_le u]
  have hq : 0 < 1 + |(n : ℝ)| := by positivity
  have hrel : (1 + |(n : ℝ)|) ^ 2 ≤ (2 * (1 + |u|)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg u]) 2
  have hprod : (1 + |(n : ℝ)|) ^ 2 * ‖w u‖ ≤ 4 * C := by
    have hh := mul_le_mul_of_nonneg_right hrel (norm_nonneg (w u))
    nlinarith
  have hs := pow_le_pow_left₀
    (mul_nonneg (sq_nonneg (1 + |(n : ℝ)|)) (norm_nonneg (w u))) hprod 2
  apply (le_div_iff₀ (pow_pos hq 4)).mpr
  convert hs using 1 <;> ring

lemma summable_integer_window_weights :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 3) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have ht := (summable_nat_add_iff 1).mpr hs
  apply Summable.of_nat_of_neg
  · apply ht.congr
    intro n
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), add_comm]
  · apply ht.congr
    intro n
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), add_comm]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinWeightedEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory
open scoped SchwartzMap


theorem schwartz_weighted_energy_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ), Continuous F → ∀ A B : ℝ,
      0 ≤ A → 0 ≤ B →
      Integrable (fun t : ℝ => ‖w t‖ ^ 2 * ‖F t‖ ^ 2) →
      (∀ T : ℝ, 1 ≤ T → (∫ t in -T..T, ‖F t‖ ^ 2) ≤ A + B * T) →
      (∫ t : ℝ, ‖w t‖ ^ 2 * ‖F t‖ ^ 2) ≤ C * (A + B) := by
  obtain ⟨K, hK, hweight⟩ := schwartz_cell_norm_sq_bound w
  let W : ℝ := ∑' n : ℤ, 1 / (1 + |(n : ℝ)|) ^ 3
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  refine ⟨2 * K * W + 1, by positivity, ?_⟩
  intro F hF A B hA hB hI henergy
  let G : ℝ → ℝ := fun t => ‖w t‖ ^ 2 * ‖F t‖ ^ 2
  have hG : Continuous G := (w.continuous.norm.pow 2).mul (hF.norm.pow 2)
  have hcell (n : ℤ) :
      (∫ t in (n : ℝ)..n + 1, G t) ≤
        (2 * K * (A + B)) * (1 / (1 + |(n : ℝ)|) ^ 3) := by
    let q : ℝ := 1 + |(n : ℝ)|
    let T : ℝ := |(n : ℝ)| + 2
    have hq : 0 < q := by dsimp [q]; linarith [abs_nonneg (n : ℝ)]
    have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg (n : ℝ)]
    have hnT : -T ≤ (n : ℝ) := by dsimp [T]; linarith [neg_abs_le (n : ℝ)]
    have hnT' : (n : ℝ) + 1 ≤ T := by dsimp [T]; linarith [le_abs_self (n : ℝ)]
    have hmean : (∫ t in (n : ℝ)..n + 1, ‖F t‖ ^ 2) ≤ A + B * T :=
      (intervalIntegral.integral_mono_interval hnT (by linarith) hnT'
        (Filter.Eventually.of_forall (fun t => sq_nonneg ‖F t‖))
        ((hF.norm.pow 2).intervalIntegrable (-T) T)).trans (henergy T hT)
    have hlinear : A + B * T ≤ 2 * (A + B) * q := by
      have hq1 : 1 ≤ q := by dsimp [q]; linarith [abs_nonneg (n : ℝ)]
      have hAq := mul_le_mul_of_nonneg_left hq1 hA
      have hBq := mul_le_mul_of_nonneg_left hq1 hB
      dsimp [q, T] at *
      nlinarith
    calc
      _ ≤ ∫ t in (n : ℝ)..n + 1, (K / q ^ 4) * ‖F t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (hG.intervalIntegrable _ _) ((continuous_const.mul (hF.norm.pow 2)).intervalIntegrable _ _)
        intro t ht
        exact mul_le_mul_of_nonneg_right (hweight n t ht.1 ht.2) (sq_nonneg _)
      _ = (K / q ^ 4) * (∫ t in (n : ℝ)..n + 1, ‖F t‖ ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (K / q ^ 4) * (A + B * T) :=
        mul_le_mul_of_nonneg_left hmean (by positivity)
      _ ≤ (K / q ^ 4) * (2 * (A + B) * q) :=
        mul_le_mul_of_nonneg_left hlinear (by positivity)
      _ = _ := by dsimp [q]; field_simp
  have hsum := hI.hasSum_intervalIntegral 0
  have hsum' : HasSum (fun n : ℤ => ∫ t in (n : ℝ)..n + 1, G t) (∫ t, G t) := by
    simpa only [zero_add] using hsum
  have hmajor := summable_integer_window_weights.mul_left (2 * K * (A + B))
  calc
    _ = ∑' n : ℤ, ∫ t in (n : ℝ)..n + 1, G t := hsum'.tsum_eq.symm
    _ ≤ ∑' n : ℤ, (2 * K * (A + B)) * (1 / (1 + |(n : ℝ)|) ^ 3) :=
      hsum'.summable.tsum_le_tsum hcell hmajor
    _ = (2 * K * (A + B)) * W := tsum_mul_left
    _ ≤ (2 * K * W + 1) * (A + B) := by nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinEnergyTransfer.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

theorem continuous_mellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (mellinPolynomial S a) := by
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul
    (continuous_additivePhase.comp (continuous_id.neg.mul_const _))


theorem mellinPacket_energy_of_spectral_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℂ)
      (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ T : ℝ, 1 ≤ T →
        (∫ t in -T..T, ‖mellinPolynomial S a t‖ ^ 2) ≤ A + B * T) →
      (∫ v : ℝ, ‖mellinPacket S a (normalizedSchwartzScale w δ hδ) v‖ ^ 2) ≤
        C * (A + B / δ) := by
  obtain ⟨C, hC, hCbound⟩ := schwartz_weighted_energy_bound (𝓕 w : 𝓢(ℝ, ℂ))
  refine ⟨C, hC, ?_⟩
  intro S a δ hδ hδ1 A B hA hB henergy
  let D := mellinPolynomial S a
  let F : ℝ → ℂ := fun u => D (u / δ)
  let G : ℝ → ℝ := fun t => ‖(𝓕 w : 𝓢(ℝ, ℂ)) (δ * t)‖ ^ 2 * ‖D t‖ ^ 2
  let p := mellinPacket S a (normalizedSchwartzScale w δ hδ)
  have hF : Continuous F := (continuous_mellinPolynomial S a).comp (continuous_id.div_const δ)
  have hi : Integrable G := by
    have hp := ((𝓕 p : 𝓢(ℝ, ℂ)).memLp 2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    apply hp.congr
    filter_upwards [] with t
    dsimp only [G, p, D]
    rw [mellinPacket_fourier, normalizedSchwartzScale_fourier, norm_mul, mul_pow]
  have hscaledI : Integrable (fun u : ℝ =>
      ‖(𝓕 w : 𝓢(ℝ, ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2) := by
    apply (hi.comp_div hδ.ne').congr
    filter_upwards [] with u
    dsimp only [G, F]
    rw [mul_div_cancel₀ u hδ.ne']
  have hscaled : ∀ T : ℝ, 1 ≤ T →
      (∫ u in -T..T, ‖F u‖ ^ 2) ≤ δ * A + B * T := by
    intro T hT
    have hTδ : 1 ≤ T / δ := (le_div_iff₀ hδ).mpr (by linarith)
    change (∫ u in -T..T, ‖D (u / δ)‖ ^ 2) ≤ _
    rw [intervalIntegral.integral_comp_div (fun u => ‖D u‖ ^ 2) hδ.ne']
    simp only [smul_eq_mul, neg_div]
    calc
      _ ≤ δ * (A + B * (T / δ)) := mul_le_mul_of_nonneg_left (henergy _ hTδ) hδ.le
      _ = _ := by field_simp
  have hb := hCbound F hF (δ * A) B (mul_nonneg hδ.le hA) hB hscaledI hscaled
  have hchange : (∫ u : ℝ, ‖(𝓕 w : 𝓢(ℝ, ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2) =
      δ * ∫ t : ℝ, G t := by
    have hh := Measure.integral_comp_div G δ
    simpa only [G, F, mul_div_cancel₀ _ hδ.ne', abs_of_pos hδ, smul_eq_mul] using hh
  rw [scaled_mellinPacket_energy]
  change (∫ t : ℝ, G t) ≤ _
  calc
    _ = (∫ u : ℝ, ‖(𝓕 w : 𝓢(ℝ, ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2) / δ := by
      rw [hchange, mul_div_cancel_left₀ _ hδ.ne']
    _ ≤ (C * (δ * A + B)) / δ := div_le_div_of_nonneg_right hb hδ.le
    _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinAngularEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory

noncomputable def angularMellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, (a n / (n : ℂ)) * Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)

theorem mellinPolynomial_eq_angular (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    mellinPolynomial S a t = angularMellinPolynomial S a (2 * Real.pi * t) := by
  unfold mellinPolynomial angularMellinPolynomial
  apply sum_congr rfl
  intro n _
  congr 1
  unfold additivePhase
  congr 1
  push_cast
  ring


theorem mellinPolynomial_energy_of_angular (S : Finset ℕ) (a : ℕ → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hbound : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial S a t‖ ^ 2) ≤ A + B * T) :
    ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial S a t‖ ^ 2) ≤ A + B * T := by
  intro T hT
  have hp : 0 < 2 * Real.pi := by positivity
  have hp1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hTp : 1 ≤ 2 * Real.pi * T := by nlinarith
  simp_rw [mellinPolynomial_eq_angular]
  rw [intervalIntegral.integral_comp_mul_left (f := fun t => ‖angularMellinPolynomial S a t‖ ^ 2) hp.ne']
  simp only [smul_eq_mul, mul_neg]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (A + B * (2 * Real.pi * T)) :=
      mul_le_mul_of_nonneg_left (hbound _ hTp) (inv_nonneg.mpr hp.le)
    _ = A / (2 * Real.pi) + B * T := by field_simp
    _ ≤ A + B * T := add_le_add (div_le_self hA hp1) le_rfl

theorem angularMellinPolynomial_consecutive (a : ℕ → ℂ) {K L N : ℕ}
    (hKL : K ≤ L) (hLN : L ≤ N) (t : ℝ) :
    angularMellinPolynomial (Ioc K N) a t =
      angularMellinPolynomial (Ioc K L) a t + angularMellinPolynomial (Ioc L N) a t := by
  unfold angularMellinPolynomial
  rw [← Ioc_union_Ioc_eq_Ioc hKL hLN, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]


theorem mellinPolynomial_two_dyadic_energy (a : ℕ → ℂ) (N : ℕ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfirst : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2 * N)) a t‖ ^ 2) ≤ A + B * T)
    (hsecond : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t‖ ^ 2) ≤ A + B * T) :
    ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial (Ioc N (4 * N)) a t‖ ^ 2) ≤ 4 * A + (4 * B) * T := by
  apply mellinPolynomial_energy_of_angular _ _ (by positivity) (by positivity)
  intro T hT
  have hc (S : Finset ℕ) : Continuous (angularMellinPolynomial S a) := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul_const Complex.I))
  have hp (t : ℝ) : ‖angularMellinPolynomial (Ioc N (4 * N)) a t‖ ^ 2 ≤
      2 * ‖angularMellinPolynomial (Ioc N (2 * N)) a t‖ ^ 2 +
        2 * ‖angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t‖ ^ 2 := by
    rw [angularMellinPolynomial_consecutive a (by omega : N ≤ 2 * N) (by omega : 2 * N ≤ 4 * N)]
    have hh := norm_add_le (angularMellinPolynomial (Ioc N (2 * N)) a t)
      (angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t)
    nlinarith [norm_nonneg (angularMellinPolynomial (Ioc N (2 * N)) a t),
      norm_nonneg (angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t),
      norm_nonneg (angularMellinPolynomial (Ioc N (2 * N)) a t + angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t),
      sq_nonneg (‖angularMellinPolynomial (Ioc N (2 * N)) a t‖ -
        ‖angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t‖)]
  have hI (S : Finset ℕ) : IntervalIntegrable
      (fun t => ‖angularMellinPolynomial S a t‖ ^ 2) volume (-T) T :=
    ((hc S).norm.pow 2).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono (by linarith : -T ≤ T)
    (hI _) (((hI _).const_mul 2).add ((hI _).const_mul 2)) hp
  rw [intervalIntegral.integral_add ((hI _).const_mul 2) ((hI _).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  nlinarith [hfirst T hT, hsecond T hT]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSampleDuality.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset TwoPointCorrelations
open scoped ComplexConjugate

lemma norm_finite_complex_pairing_sq {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ n ∈ S, a n*b n‖^2 ≤
      (∑ n ∈ S, ‖a n‖^2)*(∑ n ∈ S, ‖b n‖^2) := by
  have h := norm_sum_le S (fun n => a n*b n)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun n => ‖a n‖) (fun n => ‖b n‖))

theorem mellin_samples_of_dual (P : Finset ℕ) (S : Finset ℝ)
    (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hdual : ∀ b : ℝ → ℂ,
      (∑ n ∈ P, ‖∑ t ∈ S, b t *
        Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2) ≤
          C*∑ t ∈ S, ‖b t‖^2) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a (fun n => -Real.log (n : ℝ)) t‖^2) ≤
      C*∑ n ∈ P, ‖a n‖^2 := by
  let q := mrtExponentialPolynomial P a (fun n => -Real.log (n : ℝ))
  let d : ℕ → ℂ := fun n => ∑ t ∈ S, conj (q t)*
    Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)
  let E : ℝ := ∑ t ∈ S, ‖q t‖^2
  let F : ℝ := ∑ n ∈ P, ‖a n‖^2
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hF : 0 ≤ F := sum_nonneg fun _ _ => sq_nonneg _
  have hpair : (∑ n ∈ P, a n*d n) = (E : ℂ) := by
    dsimp only [d, E]
    simp only [mul_sum, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    dsimp only [q, mrtExponentialPolynomial]
    rw [sum_mul]
    apply sum_congr rfl
    intro n _
    ring
  have hD : (∑ n ∈ P, ‖d n‖^2) ≤ C*E := by
    simpa only [d, E, Complex.norm_conj] using hdual (fun t => conj (q t))
  have hsq := norm_finite_complex_pairing_sq P a d
  rw [hpair, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsq
  change E^2 ≤ F*∑ n ∈ P, ‖d n‖^2 at hsq
  have hh := hsq.trans (mul_le_mul_of_nonneg_left hD hF)
  change E ≤ C*F
  by_cases hz : E = 0
  · rw [hz]
    positivity
  · have hp : 0 < E := lt_of_le_of_ne hE (Ne.symm hz)
    nlinarith

noncomputable def mellinSampleKernel (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ P, (w n : ℂ)*Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)

lemma mellinSampleKernel_neg (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    mellinSampleKernel P w (-t) = conj (mellinSampleKernel P w t) := by
  unfold mellinSampleKernel
  simp only [map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  apply sum_congr rfl
  intro n _
  congr 2
  simp only [Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

lemma mellin_weighted_dual_identity (P : Finset ℕ) (S : Finset ℝ)
    (w : ℕ → ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ P, w n*‖∑ t ∈ S, b t *
      Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2) =
      ∑ t ∈ S, ∑ u ∈ S,
        ((b t*conj (b u))*mellinSampleKernel P w (t-u)).re := by
  have he : ((∑ n ∈ P, w n*‖∑ t ∈ S, b t *
      Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2 : ℝ) : ℂ) =
      ∑ t ∈ S, ∑ u ∈ S,
        (b t*conj (b u))*mellinSampleKernel P w (t-u) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext t; rw [sum_comm]
    rw [sum_comm (s := S) (t := S)]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro u _
    unfold mellinSampleKernel
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    have hh := mrt_phase_pair (-Real.log (n : ℝ)*t) (-Real.log (n : ℝ)*u)
    rw [show -Real.log (n : ℝ)*t - -Real.log (n : ℝ)*u =
      -Real.log (n : ℝ)*(t-u) by ring] at hh
    rw [← hh]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, mul_assoc, mul_comm, mul_left_comm]
  simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re he


theorem mellin_weighted_dual_rows (P : Finset ℕ) (S : Finset ℝ)
    (w : ℕ → ℝ) {C : ℝ}
    (hrow : ∀ t ∈ S, ∑ u ∈ S, ‖mellinSampleKernel P w (t-u)‖ ≤ C)
    (b : ℝ → ℂ) :
    (∑ n ∈ P, w n*‖∑ t ∈ S, b t *
      Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2) ≤
        C*∑ t ∈ S, ‖b t‖^2 := by
  rw [mellin_weighted_dual_identity]
  apply le_trans (b := ∑ t ∈ S, ∑ u ∈ S,
    ‖b t‖*‖b u‖*‖mellinSampleKernel P w (t-u)‖)
  · apply sum_le_sum
    intro t _
    apply sum_le_sum
    intro u _
    simpa only [norm_mul, Complex.norm_conj] using Complex.re_le_norm
      ((b t*conj (b u))*mellinSampleKernel P w (t-u))
  · apply mrt_symmetric_row_bound S _ (fun t => ‖b t‖) C
      (fun _ _ _ _ => norm_nonneg _) _ hrow
    intro t _ u _
    have hh := mellinSampleKernel_neg P w (t-u)
    rw [neg_sub] at hh
    rw [hh, Complex.norm_conj]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseDifferencingBudget.lean
Apache License 2.0.
-/

namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter

namespace JointDickman
open Problem337


theorem logarithmic_differencing_budget (r N : ℕ) (U α C : ℝ)
    (hU : 1 ≤ U) (_hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hcut : 4 ≤ U ^ α)
    (herror : C * U ^ (-(1 : ℝ) / 5) ≤ 4 * U ^ (-α))
    (hUN : U ≤ (N : ℝ)) (hNU : (N : ℝ) ≤ 3 * U)
    (a : ℤ → ℂ)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hterminal : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ α) : ℤ)) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ ≤
        C * U ^ ((4 : ℝ) / 5)) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ≤
      36 * U ^ (1 - α / (2 : ℝ) ^ r) := by
  let H : ℕ := Nat.floor (U ^ α)
  have hUpos : 0 < U := by linarith
  have hNpos : 0 < (N : ℝ) := hUpos.trans_le hUN
  have hp : 0 < U ^ α := Real.rpow_pos_of_pos hUpos α
  have hH : 1 ≤ H := (Nat.le_floor_iff hp.le).2 (by norm_num; linarith)
  have hHR : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHle : (H : ℝ) ≤ U ^ α := Nat.floor_le hp.le
  have hHN : H ≤ N := by
    have hpU : U ^ α ≤ U := by
      simpa using Real.rpow_le_rpow_of_exponent_le hU hα1
    exact_mod_cast hHle.trans (hpU.trans hUN)
  have hhalf : U ^ α ≤ 2 * (H : ℝ) := by
    have hfloor : U ^ α < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hone : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hinv : U ^ (-α) = 1 / U ^ α := by rw [Real.rpow_neg hUpos.le, one_div]
  have hHerror : 2 / (H : ℝ) ≤ 4 * U ^ (-α) := by
    rw [hinv, mul_one_div]
    apply (div_le_div_iff₀ hHR hp).2
    nlinarith
  have heps : 0 < 4 * U ^ (-α) := by positivity
  have heps1 : 4 * U ^ (-α) ≤ 1 := by
    rw [hinv, mul_one_div]
    exact (div_le_one hp).2 hcut
  have hterminal' : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ / (N : ℝ) ≤
        4 * U ^ (-α) := by
    intro hs hlen hsteps
    calc
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ / (N : ℝ) ≤
          (C * U ^ ((4 : ℝ) / 5)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (hterminal hs hlen hsteps) hNpos.le
      _ ≤ (C * U ^ ((4 : ℝ) / 5)) / U :=
        div_le_div_of_nonneg_left (by positivity) hUpos hUN
      _ = C * U ^ (-(1 : ℝ) / 5) := by
        have heq : U ^ ((4 : ℝ) / 5) / U = U ^ (-(1 : ℝ) / 5) := by
          calc
            U ^ ((4 : ℝ) / 5) / U = U ^ ((4 : ℝ) / 5) / U ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = U ^ ((4 : ℝ) / 5 - 1) := (Real.rpow_sub hUpos _ _).symm
            _ = U ^ (-(1 : ℝ) / 5) := by norm_num
        rw [mul_div_assoc, heq]
      _ ≤ 4 * U ^ (-α) := herror
  have hnormsum := iterated_differencing_power_bound r N H hH hHN
    (4 * U ^ (-α)) heps heps1 hHerror a hsupport hnorm hterminal'
  have hexp : 0 < 1 / (2 : ℝ) ^ r := by positivity
  have hexp1 : 1 / (2 : ℝ) ^ r ≤ 1 := by
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hfour : (4 : ℝ) ^ (1 / (2 : ℝ) ^ r) ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp1
  have hpower : (4 * U ^ (-α)) ^ (1 / (2 : ℝ) ^ r) ≤
      4 * U ^ (-α / (2 : ℝ) ^ r) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hUpos.le]
    have heq : -α * (1 / (2 : ℝ) ^ r) = -α / (2 : ℝ) ^ r := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hfour (by positivity)
  have hraw := (div_le_iff₀ hNpos).1 hnormsum
  calc
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ≤
        (3 * (4 * U ^ (-α)) ^ (1 / (2 : ℝ) ^ r)) * (N : ℝ) := hraw
    _ ≤ (3 * (4 * U ^ (-α / (2 : ℝ) ^ r))) * (3 * U) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpower (by norm_num))
        hNU hNpos.le (by positivity)
    _ = 36 * U ^ (1 - α / (2 : ℝ) ^ r) := by
      rw [sub_eq_add_neg, Real.rpow_add hUpos, Real.rpow_one]
      simp only [neg_div]
      ring

theorem logarithmic_differencing_budget_eventually (r : ℕ) (α C : ℝ)
    (hα : 0 < α) (hαsmall : α < (1 : ℝ) / 5) (hC : 0 ≤ C) :
    ∀ᶠ (U : ℝ) in atTop, ∀ N : ℕ,
      U ≤ (N : ℝ) → (N : ℝ) ≤ 3 * U → ∀ a : ℤ → ℂ,
      (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0) →
      (∀ n : ℤ, ‖a n‖ ≤ 1) →
      (∀ hs : List ℤ, hs.length = r →
        (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ α) : ℤ)) →
        ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ ≤
          C * U ^ ((4 : ℝ) / 5)) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ≤
        36 * U ^ (1 - α / (2 : ℝ) ^ r) := by
  have hcut := (tendsto_rpow_atTop hα).eventually_ge_atTop (4 : ℝ)
  have hconst := (tendsto_rpow_atTop
    (show 0 < (1 : ℝ) / 5 - α by linarith)).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1 : ℝ), hcut, hconst] with U hU hcut hconst
  have hUpos : 0 < U := by linarith
  have herror : C * U ^ (-(1 : ℝ) / 5) ≤ 4 * U ^ (-α) := by
    calc
      C * U ^ (-(1 : ℝ) / 5) ≤
          U ^ ((1 : ℝ) / 5 - α) * U ^ (-(1 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = U ^ (-α) := by
        rw [← Real.rpow_add hUpos]
        congr 1
        ring
      _ ≤ 4 * U ^ (-α) := by
        have : 0 ≤ U ^ (-α) := Real.rpow_nonneg hUpos.le _
        linarith
  intro N hUN hNU a hsupport hnorm hterminal
  exact logarithmic_differencing_budget r N U α C hU hα (by linarith)
    hC hcut herror hUN hNU a hsupport hnorm hterminal

end JointDickman

end

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory TwoPointCorrelations

noncomputable def mellinSieveWeight (N x : ℝ) : ℝ :=
  (N/x)*Real.exp (-2*|Real.log x-Real.log N|)

noncomputable def mellinSieveAtom (N t x : ℝ) : ℂ :=
  (mellinSieveWeight N x : ℂ)*
    Complex.exp (((-t*(Real.log x-Real.log N) : ℝ) : ℂ)*Complex.I)

lemma mellinSieveWeight_nonneg {N x : ℝ} (hN : 0 ≤ N) (hx : 0 ≤ x) :
    0 ≤ mellinSieveWeight N x := by
  unfold mellinSieveWeight
  positivity

lemma mellinSieveWeight_left {N x : ℝ} (hN : 0 < N) (hx : 0 < x) (hxN : x ≤ N) :
    mellinSieveWeight N x = x/N := by
  have hl := Real.log_le_log hx hxN
  have he : Real.exp (2*(Real.log x-Real.log N)) = (x/N)^2 := by
    rw [← Real.log_div hx.ne' hN.ne', show Real.exp (2*Real.log (x/N)) = (Real.exp (Real.log (x/N)))^2 by simpa using Real.exp_nat_mul (Real.log (x/N)) 2, Real.exp_log (div_pos hx hN)]
  unfold mellinSieveWeight
  rw [abs_of_nonpos (sub_nonpos.mpr hl), show -2* -(Real.log x-Real.log N) =
    2*(Real.log x-Real.log N) by ring, he]
  field_simp

lemma mellinSieveWeight_right {N x : ℝ} (hN : 0 < N) (hxN : N ≤ x) :
    mellinSieveWeight N x = (N/x)^3 := by
  have hx : 0 < x := hN.trans_le hxN
  have hl := Real.log_le_log hN hxN
  have he : Real.exp (-2*(Real.log x-Real.log N)) = (N/x)^2 := by
    rw [show -2*(Real.log x-Real.log N) = 2*(Real.log N-Real.log x) by ring,
      ← Real.log_div hN.ne' hx.ne', show Real.exp (2*Real.log (N/x)) = (Real.exp (Real.log (N/x)))^2 by simpa using Real.exp_nat_mul (Real.log (N/x)) 2, Real.exp_log (div_pos hN hx)]
  unfold mellinSieveWeight
  rw [abs_of_nonneg (sub_nonneg.mpr hl), he]
  ring

lemma mellinSieveWeight_interval {N x : ℝ} (hN : 0 < N) (hx : N ≤ x) (hx2 : x ≤ 2*N) :
    (1/8 : ℝ) ≤ mellinSieveWeight N x := by
  rw [mellinSieveWeight_right hN hx]
  have hxp : 0 < x := hN.trans_le hx
  have hr : (1/2 : ℝ) ≤ N/x := (le_div_iff₀ hxp).mpr (by linarith)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hr 3
  norm_num at hh ⊢
  exact hh

lemma mellinSieveAtom_log (N t x : ℝ) :
    mellinSieveAtom N t x = x⁻¹ •
      ((N : ℂ)*mrtMeanSquareKernel (1/2) (-t) (Real.log x-Real.log N)) := by
  change _ = ((x⁻¹ : ℝ) : ℂ)*_
  unfold mellinSieveAtom mellinSieveWeight mrtMeanSquareKernel
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]
  norm_num
  ring_nf

theorem integral_mellinSieveAtom (N t : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), mellinSieveAtom N t x) =
      ((4*N/(4+t^2) : ℝ) : ℂ) := by
  simp_rw [mellinSieveAtom_log]
  rw [integral_comp_log_Ioi_zero (fun v =>
    (N : ℂ)*mrtMeanSquareKernel (1/2) (-t) (v-Real.log N)), integral_const_mul]
  have he := integral_add_right_eq_self (μ := volume)
    (fun v : ℝ => mrtMeanSquareKernel (1/2) (-t) v) (-Real.log N)
  change (∫ v : ℝ, mrtMeanSquareKernel (1/2) (-t) (v-Real.log N)) = _ at he
  rw [he, integral_mrtMeanSquareKernel (by norm_num : (0:ℝ) < 1/2)]
  push_cast
  field_simp
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinShortComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

noncomputable def reciprocalShortAverage (f : ArithmeticFunction ℂ) (H x : ℝ) : ℂ :=
  (x : ℂ) * (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n / (n : ℂ)) / (H : ℂ)

theorem mellin_short_interval_card_le {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    ((Ioc ⌊x⌋₊ ⌊x + H⌋₊).card : ℝ) ≤ H + 1 := by
  have hfloor : ⌊x⌋₊ ≤ ⌊x + H⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.card_Ioc, Nat.cast_sub hfloor]
  have hl := Nat.lt_floor_add_one x
  have hu := Nat.floor_le (show 0 ≤ x + H by linarith)
  have hl' : x < (⌊x⌋₊ : ℝ) + 1 := hl
  linarith


theorem short_average_reciprocal_error (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    ‖complexShortAverage f H x - reciprocalShortAverage f H x‖ ≤ (H + 1) / x := by
  let S := Ioc ⌊x⌋₊ ⌊x + H⌋₊
  have hn (n : ℕ) (hn : n ∈ S) : x < (n : ℝ) ∧ (n : ℝ) ≤ x + H := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    exact ⟨Nat.lt_of_floor_lt hl, (Nat.le_floor_iff (by linarith : 0 ≤ x + H)).mp hu⟩
  have hweight (n : ℕ) (hnS : n ∈ S) : |1 - x / (n : ℝ)| ≤ H / x := by
    have hn' := hn n hnS
    have hn0 : (0 : ℝ) < n := hx.trans hn'.1
    have hratio : x / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hn'.1.le
    rw [abs_of_nonneg (by linarith)]
    apply (le_div_iff₀ hx).mpr
    have hdiv := (div_mul_cancel₀ x hn0.ne')
    have hh : (1 - x / (n : ℝ)) * x ≤ H := by
      have hsmall : (1 - x / (n : ℝ)) * x ≤
          (1 - x / (n : ℝ)) * n :=
        mul_le_mul_of_nonneg_left hn'.1.le (by linarith)
      nlinarith
    exact hh
  have heq : complexShortAverage f H x - reciprocalShortAverage f H x =
      (∑ n ∈ S, ((1 - x / (n : ℝ) : ℝ) : ℂ) * f n) / (H : ℂ) := by
    unfold complexShortAverage reciprocalShortAverage
    rw [← sub_div, mul_sum, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  have hs : ‖∑ n ∈ S, ((1 - x / (n : ℝ) : ℝ) : ℂ) * f n‖ ≤
      (S.card : ℝ) * (H / x) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ S, H / x := by
        apply sum_le_sum
        intro n hnS
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hweight n hnS) (hf n) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      _ = _ := by simp
  calc
    _ ≤ ((S.card : ℝ) * (H / x)) / H :=
      div_le_div_of_nonneg_right hs hH.le
    _ = (S.card : ℝ) / x := by field_simp [hH.ne', hx.ne']
    _ ≤ (H + 1) / x := div_le_div_of_nonneg_right (mellin_short_interval_card_le hx.le hH.le) hx.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinLogWindows.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset PublishedInputs

noncomputable def logarithmicWindowAverage (f : ArithmeticFunction ℂ) (δ v : ℝ) : ℂ :=
  (∑ n ∈ Ioc ⌊Real.exp v⌋₊ ⌊Real.exp (v + δ)⌋₊,
    f n / (n : ℂ)) / (δ : ℂ)

theorem logarithmic_window_width {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    0 < Real.log ((x + H) / x) ∧
      H / (x + H) ≤ Real.log ((x + H) / x) ∧
      Real.log ((x + H) / x) ≤ H / x := by
  have hsum : 0 < x + H := by positivity
  have hr : 0 < (x + H) / x := div_pos hsum hx
  have hr1 : 1 < (x + H) / x := (lt_div_iff₀ hx).mpr (by linarith)
  refine ⟨Real.log_pos hr1, ?_, ?_⟩
  · calc
      H / (x + H) = 1 - ((x + H) / x)⁻¹ := by field_simp [hx.ne', hsum.ne']; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hr
  · calc
      _ ≤ (x + H) / x - 1 := Real.log_le_sub_one_of_pos hr
      _ = H / x := by field_simp [hx.ne']; ring

theorem logarithmicWindowAverage_endpoints (f : ArithmeticFunction ℂ)
    {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x) =
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n / (n : ℂ)) /
        (Real.log ((x + H) / x) : ℂ) := by
  have hsum : 0 < x + H := by positivity
  have he : Real.log x + Real.log ((x + H) / x) = Real.log (x + H) := by
    rw [Real.log_div hsum.ne' hx.ne']
    ring
  simp only [logarithmicWindowAverage, he, Real.exp_log hx, Real.exp_log hsum]


theorem reciprocalShortAverage_eq_logarithmic (f : ArithmeticFunction ℂ)
    {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    reciprocalShortAverage f H x =
      ((x * Real.log ((x + H) / x) / H : ℝ) : ℂ) *
        logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x) := by
  rw [logarithmicWindowAverage_endpoints f hx hH]
  have hδ := (logarithmic_window_width hx hH).1
  unfold reciprocalShortAverage
  push_cast
  field_simp [show (Real.log ((x + H) / x) : ℂ) ≠ 0 by exact_mod_cast hδ.ne',
    show (H : ℂ) ≠ 0 by exact_mod_cast hH.ne']


theorem norm_shortAverage_le_logarithmic (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    ‖complexShortAverage f H x‖ ≤
      ‖logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x)‖ +
        (H + 1) / x := by
  have hδ := logarithmic_window_width hx hH
  have hfactor0 : 0 ≤ x * Real.log ((x + H) / x) / H :=
    div_nonneg (mul_nonneg hx.le hδ.1.le) hH.le
  have hfactor1 : x * Real.log ((x + H) / x) / H ≤ 1 := by
    apply (div_le_one hH).mpr
    have ht := mul_le_mul_of_nonneg_left hδ.2.2 hx.le
    simpa only [mul_div_cancel₀ _ hx.ne'] using ht
  have hrecip : ‖reciprocalShortAverage f H x‖ ≤
      ‖logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x)‖ := by
    rw [reciprocalShortAverage_eq_logarithmic f hx hH, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfactor0]
    exact mul_le_of_le_one_left (norm_nonneg _) hfactor1
  calc
    _ = ‖(complexShortAverage f H x - reciprocalShortAverage f H x) +
        reciprocalShortAverage f H x‖ := by rw [sub_add_cancel]
    _ ≤ ‖complexShortAverage f H x - reciprocalShortAverage f H x‖ +
        ‖reciprocalShortAverage f H x‖ := norm_add_le _ _
    _ ≤ (H + 1) / x +
        ‖logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x)‖ :=
      (add_le_add) (short_average_reciprocal_error f hf hx hH) hrecip
    _ = _ := add_comm _ _

theorem shortAverage_sq_le_logarithmic (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    ‖complexShortAverage f H x‖ ^ 2 ≤
      2 * ‖logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x)‖ ^ 2 +
        2 * ((H + 1) / x) ^ 2 := by
  have hb := norm_shortAverage_le_logarithmic f hf hx hH
  have hn := norm_nonneg (complexShortAverage f H x)
  have hl := norm_nonneg
    (logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x))
  have he : 0 ≤ (H + 1) / x := by positivity
  nlinarith [sq_nonneg (‖logarithmicWindowAverage f (Real.log ((x + H) / x))
    (Real.log x)‖ - (H + 1) / x)]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinWindowProfile.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open scoped SchwartzMap

noncomputable def logarithmicWindowBump (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2) :
    ContDiffBump (1/2 : ℝ) where
  rIn := 1/2 - η
  rOut := 1/2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

noncomputable def logarithmicWindowProfile (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2) :
    𝓢(ℝ, ℂ) :=
  ((logarithmicWindowBump η hη hηhalf).hasCompactSupport.toSchwartzMap
    (logarithmicWindowBump η hη hηhalf).contDiff).postcompCLM Complex.ofRealCLM

theorem logarithmicWindowProfile_apply (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2)
    (v : ℝ) : logarithmicWindowProfile η hη hηhalf v =
      ((logarithmicWindowBump η hη hηhalf v : ℝ) : ℂ) := rfl

theorem logarithmicWindowProfile_norm_le (η : ℝ) (hη : 0 < η)
    (hηhalf : η < 1/2) (v : ℝ) : ‖logarithmicWindowProfile η hη hηhalf v‖ ≤ 1 := by
  rw [logarithmicWindowProfile_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (logarithmicWindowBump η hη hηhalf).nonneg]
  exact (logarithmicWindowBump η hη hηhalf).le_one

theorem logarithmicWindowProfile_one (η : ℝ) (hη : 0 < η)
    (hηhalf : η < 1/2) {v : ℝ} (hv : v ∈ Set.Icc η (1 - η)) :
    logarithmicWindowProfile η hη hηhalf v = 1 := by
  rw [logarithmicWindowProfile_apply]
  have hh : logarithmicWindowBump η hη hηhalf v = 1 := by
    apply (logarithmicWindowBump η hη hηhalf).one_of_mem_closedBall
    change dist v (1/2 : ℝ) ≤ 1/2 - η
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hv.1, hv.2]
  rw [hh, Complex.ofReal_one]

theorem logarithmicWindowProfile_zero (η : ℝ) (hη : 0 < η)
    (hηhalf : η < 1/2) {v : ℝ} (hv : v ≤ 0 ∨ 1 ≤ v) :
    logarithmicWindowProfile η hη hηhalf v = 0 := by
  rw [logarithmicWindowProfile_apply]
  have hh : logarithmicWindowBump η hη hηhalf v = 0 := by
    apply (logarithmicWindowBump η hη hηhalf).zero_of_le_dist
    change (1/2 : ℝ) ≤ dist v (1/2 : ℝ)
    rw [Real.dist_eq]
    rcases hv with hv | hv
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  rw [hh, Complex.ofReal_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinWindowSupport.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped SchwartzMap

lemma logarithmicWindowProfile_zero_of_outside {η δ x y : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hx : 0 < x) (hy : 0 < y)
    (hout : y ≤ x ∨ x * Real.exp δ ≤ y) :
    logarithmicWindowProfile η hη hηhalf ((Real.log x + δ - Real.log y) / δ) = 0 := by
  apply logarithmicWindowProfile_zero
  rcases hout with hlo | hhi
  · right
    apply (le_div_iff₀ hδ).mpr
    have hh := Real.log_le_log hy hlo
    linarith
  · left
    apply div_nonpos_of_nonpos_of_nonneg _ hδ.le
    have hh := Real.log_le_log (mul_pos hx (Real.exp_pos δ)) hhi
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero δ), Real.log_exp] at hh
    linarith

lemma logarithmicWindowProfile_one_of_inside {η δ x y : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hx : 0 < x) (hy : 0 < y)
    (hlo : x * Real.exp (η * δ) ≤ y)
    (hhi : y ≤ x * Real.exp ((1 - η) * δ)) :
    logarithmicWindowProfile η hη hηhalf ((Real.log x + δ - Real.log y) / δ) = 1 := by
  apply logarithmicWindowProfile_one
  constructor
  · apply (le_div_iff₀ hδ).mpr
    have hh := Real.log_le_log hy hhi
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp] at hh
    nlinarith
  · apply (div_le_iff₀ hδ).mpr
    have hh := Real.log_le_log (mul_pos hx (Real.exp_pos _)) hlo
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp] at hh
    nlinarith

theorem mellinPacket_logarithmicWindow_support (f : ℕ → ℂ) {K N : ℕ} {η δ x : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hx : 0 < x)
    (hK : K ≤ ⌊x⌋₊) (hN : ⌊x * Real.exp δ⌋₊ ≤ N) :
    mellinPacket (Ioc K N) f
      (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
      (Real.log x + δ) =
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊,
      (f n / (n : ℂ)) * logarithmicWindowProfile η hη hηhalf
        ((Real.log x + δ - Real.log (n : ℝ)) / δ)) / (δ : ℂ) := by
  rw [mellinPacket_apply]
  simp_rw [normalizedSchwartzScale_apply, ← mul_div_assoc]
  rw [← sum_div]
  congr 1
  symm
  apply sum_subset
  · intro n hn
    rcases mem_Ioc.mp hn with ⟨hlo, hhi⟩
    exact mem_Ioc.mpr ⟨hK.trans_lt hlo, hhi.trans hN⟩
  · intro n hn hnout
    have hn0 : 0 < (n : ℝ) := by
      have hh := (Nat.zero_le K).trans_lt (mem_Ioc.mp hn).1
      exact_mod_cast hh
    have hout : (n : ℝ) ≤ x ∨ x * Real.exp δ ≤ (n : ℝ) := by
      by_cases hnx : n ≤ ⌊x⌋₊
      · left
        exact (show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hnx).trans (Nat.floor_le hx.le)
      · right
        have hnupper : ⌊x * Real.exp δ⌋₊ < n := by
          have : ¬ n ≤ ⌊x * Real.exp δ⌋₊ := by
            intro hh
            exact hnout (mem_Ioc.mpr ⟨Nat.lt_of_not_ge hnx, hh⟩)
          omega
        exact (Nat.lt_of_floor_lt hnupper).le
    rw [logarithmicWindowProfile_zero_of_outside hη hηhalf hδ hx hn0 hout, mul_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseFirstDerivative.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Problem337

lemma log_step_bounds {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1)-Real.log x ∧
      Real.log (x+1)-Real.log x ≤ 1/x := by
  have hx1 : 0 < x+1 := by positivity
  rw [← Real.log_div hx1.ne' hx.ne']
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx)
    convert h using 1
    field_simp
    ring
  · have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
    convert h using 1
    field_simp
    ring

lemma log_step_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y+1)-Real.log y ≤ Real.log (x+1)-Real.log x := by
  have hy : 0 < y := hx.trans_le hxy
  rw [← Real.log_div (by positivity : x+1 ≠ 0) hx.ne',
    ← Real.log_div (by positivity : y+1 ≠ 0) hy.ne']
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ hy hx).mpr
  nlinarith


theorem positive_log_phase_first_bound {U Z : ℝ} (hU : 1 ≤ U)
    (hZ : 0 < Z) (hZU : Z ≤ U/4) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 8*U/Z := by
  have hU0 : 0 < U := by linarith
  have hβ : 0 < Z/(4*U) := by positivity
  have hd (i : ℕ) (hiL : L ≤ i) (hiR : i ≤ R) :
      Z/(4*U) ≤ Z*Real.log ((i+1:ℕ):ℝ)-Z*Real.log (i:ℝ) ∧
      Z*Real.log ((i+1:ℕ):ℝ)-Z*Real.log (i:ℝ) ≤ 1-Z/(4*U) := by
    have hi : U ≤ (i:ℝ) := hL.trans (by exact_mod_cast hiL)
    have hi2 : (i:ℝ) ≤ 2*U := (by exact_mod_cast hiR : (i:ℝ) ≤ R).trans hR
    have hi0 : (0:ℝ) < i := hU0.trans_le hi
    obtain ⟨hlo,hhi⟩ := log_step_bounds hi0
    push_cast
    rw [← mul_sub]
    constructor
    · apply (div_le_div_of_nonneg_left hZ.le (by positivity : (0:ℝ) < i+1)
        (by linarith : (i:ℝ)+1 ≤ 4*U)).trans
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hlo hZ.le
    · have hu : Z*((1:ℝ)/i) ≤ Z/U := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hZ.le hU0 hi
      have hh : Z/U ≤ 1/4 := (div_le_iff₀ hU0).mpr (by linarith)
      have hb : Z/(4*U) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hhi hZ.le]
  have hmono : AntitoneOn (fun i : ℕ => Z*Real.log ((i+1:ℕ):ℝ)-
      Z*Real.log (i:ℝ)) (Set.Icc L R) := by
    intro i hi j _ hij
    push_cast
    rw [← mul_sub, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hZ.le
    exact log_step_antitone (hU0.trans_le (hL.trans (by exact_mod_cast hi.1)))
      (by exact_mod_cast hij)
  have hh := ExponentialSum.first_derivative_sum_bound_Icc
    (fun n => Z*Real.log (n:ℝ)) L R (Z/(4*U)) 0 hβ
    (fun i hiL hiR => by simpa using (hd i hiL hiR).1)
    (fun i hiL hiR => by simpa using (hd i hiL hiR).2) (Or.inr hmono)
  convert hh using 1
  field_simp
  norm_num

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeEulerAnalytic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open scoped Topology

noncomputable def squarefreePrimeLog (z : ℝ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  squarefreeEulerLog z ((p.val:ℂ)^(-s))

noncomputable def squarefreeLogFactor (z : ℝ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, squarefreePrimeLog z s p

noncomputable def squarefreeAnalyticFactor (z : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (squarefreeLogFactor z s)

 theorem prime_negative_cpow_norm_le {σ : ℝ} (hσ : 0 ≤ σ) {s : ℂ} (hs : σ ≤ s.re)
    (p : Nat.Primes) : ‖(p.val:ℂ)^(-s)‖ ≤ (2:ℝ)^(-σ) := by
  rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  calc
    _ ≤ (p.val:ℝ)^(-σ) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast p.property.one_le) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast p.property.two_le) (by linarith)

 theorem squarefreePrimeLog_uniform_bound {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) (p : Nat.Primes) :
    ‖squarefreePrimeLog z s p‖ ≤ (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ) := by
  have hr : (2:ℝ)^(-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hn : ‖(p.val:ℂ)^(-s)‖ ≤ (p.val:ℝ)^(-σ) := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)
  calc
    _ ≤ 2*‖(p.val:ℂ)^(-s)‖^2/(1-(2:ℝ)^(-σ)) :=
      squarefreeEulerLog_norm_bound hz hz1 hr (prime_negative_cpow_norm_le hσ.le hs p)
    _ ≤ 2*((p.val:ℝ)^(-σ))^2/(1-(2:ℝ)^(-σ)) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr hn) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg p.val)]
      norm_num only [Nat.cast_ofNat]
      rw [show -σ*(2:ℝ) = -2*σ by ring]
      ring

 theorem squarefreePrimeLog_bound_summable {σ : ℝ} (hσ : 1/2 < σ) :
    Summable (fun p : Nat.Primes => (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ)) := by
  have hsum : Summable (fun n : ℕ => (n:ℝ)^(-2*σ)) := Real.summable_nat_rpow.mpr (by linarith)
  exact (hsum.subtype Nat.Prime).mul_left _

 theorem squarefreePrimeLog_summable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1/2 < s.re) : Summable (fun p : Nat.Primes => squarefreePrimeLog z s p) := by
  apply Summable.of_norm
  exact (squarefreePrimeLog_bound_summable hs).of_nonneg_of_le (fun p => norm_nonneg _)
    (fun p => squarefreePrimeLog_uniform_bound hz hz1 (by linarith) le_rfl p)

 theorem squarefreePrimeLog_differentiableAt {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    DifferentiableAt ℂ (fun t => squarefreePrimeLog z t p) s := by
  have hw : ‖(p.val:ℂ)^(-s)‖ < 1 :=
    (prime_negative_cpow_norm_le hs.le le_rfl p).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hzw : ‖(z:ℂ)*(p.val:ℂ)^(-s)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt hw
  have hp0 : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hf : DifferentiableAt ℂ (fun t : ℂ => (p.val:ℂ)^(-t)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hp0)
  have h₁ := ((differentiableAt_const (1:ℂ)).add ((differentiableAt_const (z:ℂ)).mul hf)).clog
    (Complex.mem_slitPlane_of_norm_lt_one hzw)
  have hslit : 1-(p.val:ℂ)^(-s) ∈ Complex.slitPlane := by
    have hh : ‖-((p.val:ℂ)^(-s))‖ < 1 := by simpa only [norm_neg] using hw
    simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hh
  have h₂ := ((differentiableAt_const (1:ℂ)).sub hf).clog hslit
  exact h₁.add ((differentiableAt_const (z:ℂ)).mul h₂)

 theorem squarefreeLogFactor_differentiableOn {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hσ : 1/2 < σ) : DifferentiableOn ℂ (squarefreeLogFactor z) {s : ℂ | σ < s.re} := by
  apply Complex.differentiableOn_tsum_of_summable_norm (squarefreePrimeLog_bound_summable hσ)
  · intro p s hs
    exact (squarefreePrimeLog_differentiableAt hz hz1 (by dsimp at hs; linarith) p).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p s hs
    exact squarefreePrimeLog_uniform_bound hz hz1 (by linarith) hs.le p

 theorem squarefreeLogFactor_analyticOnNhd {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticOnNhd ℂ (squarefreeLogFactor z) {s : ℂ | 1/2 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hσ : 1/2 < (s.re+1/2)/2 := by dsimp at hs; linarith
  have hmem : s ∈ {t : ℂ | (s.re+1/2)/2 < t.re} := by dsimp at hs ⊢; linarith
  have hopen : IsOpen {t : ℂ | (s.re+1/2)/2 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((squarefreeLogFactor_differentiableOn hz hz1 hσ).differentiableAt (hopen.mem_nhds hmem)).differentiableWithinAt

 theorem squarefreeAnalyticFactor_analyticOnNhd {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticOnNhd ℂ (squarefreeAnalyticFactor z) {s : ℂ | 1/2 < s.re} :=
  (squarefreeLogFactor_analyticOnNhd hz hz1).cexp

 theorem squarefreeAnalyticFactor_ne_zero (z : ℝ) (s : ℂ) : squarefreeAnalyticFactor z s ≠ 0 :=
  Complex.exp_ne_zero _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeCharacterEuler.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

noncomputable def characterPrimePower {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) (p : Nat.Primes) : ℂ := χ (p.val : ZMod q) * (p.val:ℂ)^(-s)

noncomputable def squarefreeCharacterPrimeLog {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z : ℝ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  squarefreeEulerLog z (characterPrimePower χ s p)

noncomputable def squarefreeCharacterLogFactor {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z : ℝ) (s : ℂ) : ℂ := ∑' p : Nat.Primes, squarefreeCharacterPrimeLog χ z s p

noncomputable def squarefreeCharacterAnalyticFactor {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z : ℝ) (s : ℂ) : ℂ := Complex.exp (squarefreeCharacterLogFactor χ z s)

theorem characterPrimePower_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (p : Nat.Primes) :
    ‖characterPrimePower χ s p‖ ≤ ‖(p.val:ℂ)^(-s)‖ := by
  rw [characterPrimePower, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem squarefreeCharacterPrimeLog_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hσ : 0 < σ)
    {s : ℂ} (hs : σ ≤ s.re) (p : Nat.Primes) :
    ‖squarefreeCharacterPrimeLog χ z s p‖ ≤
      (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ) := by
  have hr : (2:ℝ)^(-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hnorm := (characterPrimePower_norm_le χ p).trans
    (prime_negative_cpow_norm_le hσ.le hs p)
  have hn : ‖characterPrimePower χ s p‖ ≤ (p.val:ℝ)^(-σ) := by
    apply (characterPrimePower_norm_le χ p).trans
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)
  calc
    _ ≤ 2*‖characterPrimePower χ s p‖^2/(1-(2:ℝ)^(-σ)) :=
      squarefreeEulerLog_norm_bound hz hz1 hr hnorm
    _ ≤ 2*((p.val:ℝ)^(-σ))^2/(1-(2:ℝ)^(-σ)) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr hn)
        (by norm_num)
    _ = _ := by
      rw [←Real.rpow_natCast, ←Real.rpow_mul (Nat.cast_nonneg p.val)]
      norm_num only [Nat.cast_ofNat]
      rw [show -σ*(2:ℝ) = -2*σ by ring]
      ring

theorem squarefreeCharacterPrimeLog_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) {s : ℂ} (hs : 1/2 < s.re) :
    Summable (fun p : Nat.Primes => squarefreeCharacterPrimeLog χ z s p) := by
  apply Summable.of_norm
  exact (squarefreePrimeLog_bound_summable hs).of_nonneg_of_le
    (fun p => norm_nonneg _) (fun p => squarefreeCharacterPrimeLog_bound χ hz hz1
      (by linarith) le_rfl p)

theorem squarefreeCharacterPrimeLog_differentiableAt {q : ℕ}
    (χ : DirichletCharacter ℂ q) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    DifferentiableAt ℂ (fun t => squarefreeCharacterPrimeLog χ z t p) s := by
  have hw : ‖characterPrimePower χ s p‖ < 1 :=
    ((characterPrimePower_norm_le χ p).trans (prime_negative_cpow_norm_le hs.le le_rfl p)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hzw : ‖(z:ℂ)*characterPrimePower χ s p‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt hw
  have hp0 : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hf : DifferentiableAt ℂ (fun t => characterPrimePower χ t p) s :=
    (differentiableAt_id.neg.const_cpow (Or.inl hp0)).const_mul _
  have h₁ := ((differentiableAt_const (1:ℂ)).add
    ((differentiableAt_const (z:ℂ)).mul hf)).clog (Complex.mem_slitPlane_of_norm_lt_one hzw)
  have hslit : 1-characterPrimePower χ s p ∈ Complex.slitPlane := by
    have hh : ‖-characterPrimePower χ s p‖ < 1 := by simpa only [norm_neg] using hw
    simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hh
  exact h₁.add ((differentiableAt_const (z:ℂ)).mul
    (((differentiableAt_const (1:ℂ)).sub hf).clog hslit))

theorem squarefreeCharacterLogFactor_differentiableOn {q : ℕ}
    (χ : DirichletCharacter ℂ q) {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hσ : 1/2 < σ) :
    DifferentiableOn ℂ (squarefreeCharacterLogFactor χ z) {s : ℂ | σ < s.re} := by
  apply Complex.differentiableOn_tsum_of_summable_norm (squarefreePrimeLog_bound_summable hσ)
  · intro p s hs
    exact (squarefreeCharacterPrimeLog_differentiableAt χ hz hz1
      (by dsimp at hs; linarith) p).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p s hs
    exact squarefreeCharacterPrimeLog_bound χ hz hz1 (by linarith) hs.le p

theorem squarefreeCharacterLogFactor_analyticOnNhd {q : ℕ}
    (χ : DirichletCharacter ℂ q) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticOnNhd ℂ (squarefreeCharacterLogFactor χ z) {s : ℂ | 1/2 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hσ : 1/2 < (s.re+1/2)/2 := by dsimp at hs; linarith
  have hmem : s ∈ {t : ℂ | (s.re+1/2)/2 < t.re} := by dsimp at hs ⊢; linarith
  have hopen : IsOpen {t : ℂ | (s.re+1/2)/2 < t.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  exact ((squarefreeCharacterLogFactor_differentiableOn χ hz hz1 hσ).differentiableAt
    (hopen.mem_nhds hmem)).differentiableWithinAt

theorem squarefreeCharacterAnalyticFactor_analyticOnNhd {q : ℕ}
    (χ : DirichletCharacter ℂ q) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticOnNhd ℂ (squarefreeCharacterAnalyticFactor χ z) {s : ℂ | 1/2 < s.re} :=
  (squarefreeCharacterLogFactor_analyticOnNhd χ hz hz1).cexp

theorem squarefreeCharacterAnalyticFactor_uniform_bound {z σ : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hσ : 1/2 < σ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ), σ ≤ s.re →
      ‖squarefreeCharacterAnalyticFactor χ z s‖ ≤ C := by
  let b : Nat.Primes → ℝ := fun p => (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ)
  have hb : Summable b := squarefreePrimeLog_bound_summable hσ
  refine ⟨Real.exp (∑' p, b p),Real.exp_pos _,fun χ s hs => ?_⟩
  have hf := squarefreeCharacterPrimeLog_summable χ hz hz1 (hσ.trans_le hs)
  have hl : ‖squarefreeCharacterLogFactor χ z s‖ ≤ ∑' p, b p := by
    calc
      _ ≤ ∑' p, ‖squarefreeCharacterPrimeLog χ z s p‖ := norm_tsum_le_tsum_norm hf.norm
      _ ≤ _ := hf.norm.tsum_le_tsum
        (fun p => squarefreeCharacterPrimeLog_bound χ hz hz1 (by linarith) hs p) hb
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hl)

end JointDickman

end OAI

end
