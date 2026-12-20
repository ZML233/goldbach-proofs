import Conjectures.Erdos.P114.M0647
import Conjectures.Erdos.P114.M4520
import Conjectures.Erdos.P114.M0709
import Conjectures.Erdos.P114.M0685
section
noncomputable section
open Polynomial Metric
namespace EHP
theorem octic_short_arc_cutoff : ShortArcCutoff 8 (1/3201) (77/100) := by
  apply shortArcCutoff_of_parameter_bound 8 (by decide) (1/3201) (77/100) (1/6400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr : (1/6400:ℝ)^(7/8:ℝ) ≤ 1/2000 := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8, ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/6400)]
    norm_num [Real.rpow_natCast]
  have hs : Real.sqrt 8 ≤ 3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  have hprod := mul_le_mul hs hr (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/6400) _) (by norm_num : (0:ℝ) ≤ 3)
  norm_num only [Nat.cast_ofNat,show 1-(8:ℝ)⁻¹=7/8 by norm_num]
  linarith only [hprod]
theorem octic_short_arc_strict (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0 < diam (criticalValues p)) (hs : diam (criticalValues p)/2 ≤ 1/3201) :
    length p < length (model 8) :=
  short_arc_strict_of_chord_cutoff 8 (by decide) _ _ octic_short_arc_cutoff
    (collinear_real_normalized_bound 8 (by decide) _ collinear_line_bound_eight)
    p hp hd hc hu hpos hs
theorem octic_large_diameter_strict (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hδ : (189/200:ℝ)^8 ≤ diam (criticalValues p)/2) :
    length p < length (model 8) := by
  apply strict_circle_length_of_line_contribution 8 (by decide) (77/100) (by norm_num)
    collinear_line_bound_eight p hp hd hc hu
  have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (189/200:ℝ)^8) hδ
    (show 0 ≤ (8:ℝ)⁻¹ by norm_num)
  rw [show ((189/200:ℝ)^8)^(8:ℝ)⁻¹ = 189/200 from
    Real.pow_rpow_inv_natCast (by norm_num) (by decide : 8 ≠ 0)] at h
  norm_num only [Nat.cast_ofNat]
  linarith only [octic_universal_gap,h]
end EHP
end
end
section
noncomputable section
open Polynomial Metric
namespace EHP
theorem octic_short_arc_length_error (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/2889) :
    shortArcLengthError 8 τ ≤ 77/100 := by
  obtain ⟨hs₀,hs₁⟩ := large_curved_start_bounds τ hτ (by linarith)
  have hs : (curvedRayStart τ 3)^(9/8:ℝ) ≤ 69/20 := by
    apply (Real.rpow_le_rpow (by linarith only [hs₀]) hs₁ (by norm_num : (0:ℝ)≤9/8)).trans
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hb : realBetaIntegral (1/16) (1/2) ≤ 18 := by
    have h := short_arc_beta_bound (1/16) (by norm_num)
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : Real.sqrt (8/3) ≤ 49/30 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤8/3)]
  have hr : τ^(7/8:ℝ) ≤ 15/16000 := by
    apply (Real.rpow_le_rpow hτ.le ht (by norm_num : (0:ℝ)≤7/8)).trans
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2889)]
    norm_num
  have hcoef : 80*(Real.sqrt (8/3))^2+2*Real.sqrt (8/3)*(8/5) ≤ 219 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤8/3)]
    linarith only [hh]
  have hlin := mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)) hb
    (realBetaIntegral_pos (1/16) (1/2) (by norm_num) (by norm_num)).le (by norm_num))
    hr (Real.rpow_nonneg hτ.le _) (by norm_num)
  have hquad := mul_le_mul
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*τ by positivity))
    hcoef (by positivity) (by positivity)
  unfold shortArcLengthError curvedTailEnergyError
  norm_num only [Nat.cast_ofNat,show (8:ℝ)⁻¹/2=1/16 by norm_num,
    show 1-(8:ℝ)⁻¹=7/8 by norm_num,show 1+(8:ℝ)⁻¹=9/8 by norm_num]
  linarith only [ht,hlin,hquad]
theorem octic_short_arc_strict_to_1445 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hs : diam (criticalValues p)/2 ≤ 1/1445) :
    length p < length (model 8) := by
  refine short_arc_strict_of_chord_energy_error 8 (by decide) (1/1445) (77/100)
    (by norm_num) ?_ (collinear_real_normalized_bound 8 (by decide) _ collinear_line_bound_eight)
    p hp hd hc hu hpos hs
  intro τ hτ hangle hch
  have hsq := pow_le_pow_left₀ hτ.le hangle 2
  have hch' := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hch
  have ht : τ≤1/2889 := by linarith only [hsq,hch']
  exact ⟨by linarith only [ht],octic_short_arc_length_error τ hτ ht⟩
end EHP
end
end
section
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP
theorem octic_large_diameter_strict_from_seven_twelfths (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hδ : 7/12 ≤ diam (criticalValues p)/2) : length p < length (model 8) := by
  let δ := diam (criticalValues p)/2
  have hpos : 0 < diam (criticalValues p) := by linarith only [hδ]
  have hmono := chord_mean_contribution_mono 8 (by decide)
    (show (7/12:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    ⟨(half_pos hpos).le,half_diam_unit_criticalValues_le_one p hu⟩ hδ
  have hroot : (93484/100000:ℝ) ≤ (7/12:ℝ)^(8:ℝ)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (Real.rpow_nonneg (by norm_num) _)
    rw [← Real.rpow_natCast ((7/12:ℝ) ^ (8:ℝ)⁻¹) 8,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 7/12)]
    norm_num
  have hlower : (72713/100000:ℝ) ≤ (77/100)*(δ^(8:ℝ)⁻¹*chordMeanFactor 8 δ) := by
    calc
      _ ≤ (77/100)*((93484/100000)*chordMeanFactor 8 (7/12)) := by norm_num [chordMeanFactor]
      _ ≤ (77/100)*((7/12:ℝ)^(8:ℝ)⁻¹*chordMeanFactor 8 (7/12)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot
          (by norm_num [chordMeanFactor])) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by norm_num)
  have upper := length_add_chord_mean_le 8 (by decide) (77/100) (by norm_num)
    collinear_line_bound_eight p hp hd hc hu hpos
  change (length p).toReal + (77/100)*δ^(8:ℝ)⁻¹*chordMeanFactor 8 δ ≤ _ at upper
  by_contra! bad
  have hmodel := ENNReal.toReal_mono (length_lt_top p (by omega)).ne bad
  linarith only [hlower,upper,octic_universal_gap,hmodel]
end EHP
end
end
