import Conjectures.Erdos.P114.M2574
import Conjectures.Erdos.P114.M0716
import Conjectures.Erdos.P114.M0715
import Conjectures.Erdos.P114.M0709
import Conjectures.Erdos.P114.M0563
import Conjectures.Erdos.P114.M0759
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP
open Certificates
theorem quintic_rational_chord_bound : ChordExteriorCoefficientBound 5 (9/50) := by
  intro q hq hd hc hu c δ hδ hs hcδ hball g H hg0 hga hg hH0 hHa hH
  have h := quintic_chord_exterior_coefficient q hq hd hc hu c δ hδ hs hcδ hball
    g H hg0 hga hg hH0 hHa hH
  have hsqrt : (7/5:ℝ)≤Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have hK : 1/(4*Real.sqrt 2)≤9/50 := by
    apply (div_le_iff₀ (by positivity : 0<4*Real.sqrt 2)).mpr
    linarith only [hsqrt]
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hK hδ.le) _) h
private theorem quintic_middle_from_line (hline : CollinearLineBound 5 (17/16))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) (hc : IsCentered p)
    (hlo : 3/500≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤1/7) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=5 → length q≤length p) := by
  refine not_maximizing_of_diameter_cover_with_chord_mean 5 (by decide) 8
    FiniteCircle.quinticLaurentCells FiniteCircle.quinticLaurentCells_checked
    (99/50) (148/125) (17/16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) quintic_universal_bounds.1 ?_ ?_ hline ?_ ?_
    p hp hd hc (by linarith only [hlo]) ?_ ?_
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using quintic_rational_chord_bound
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · intro δ _ hδ hδ₀ _
    have hδ' : δ≤1/7 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hδ
    have hs := pow_le_pow_left₀ hδ₀ hδ' 2
    norm_num [chordMeanFactor] at hs ⊢
    linarith only [hs]
  · convert quintic_universal_bounds.2 using 1; norm_num
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hhi
theorem quintic_comparison_and_equality_of_line (hline : CollinearLineBound 5 (17/16))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p≤length (model 5) ∧ (length p=length (model 5) ↔ IsExtremalForm 5 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 5 (by decide) _ p hp hd
  intro q hq hdq hc hu hpos hm
  by_cases hs : diam (criticalValues q)/2≤3/500
  · exact quintic_short_arc_from_line hline q hq hdq hc hu hpos hs
  by_cases hl : 1/7≤diam (criticalValues q)/2
  · apply strict_circle_length_of_line_contribution 5 (by decide) (17/16) (by norm_num)
      hline q hq hdq hc hu
    have hr := Real.rpow_le_rpow (by norm_num : 0≤(67/100:ℝ)^5)
      ((show (67/100:ℝ)^5≤1/7 by norm_num).trans hl) (show 0≤(5:ℝ)⁻¹ by norm_num)
    have hpow : ((67/100:ℝ)^5)^((5:ℝ)⁻¹) = 67/100 := by
      simpa only [Nat.cast_ofNat] using
        (Real.pow_rpow_inv_natCast (by norm_num : 0≤(67/100:ℝ)) (by decide : (5:ℕ)≠0))
    rw [hpow] at hr
    norm_num only [Nat.cast_ofNat]
    linarith only [quintic_universal_bounds.2,hr]
  exact False.elim (quintic_middle_from_line hline q hq hdq hc
    (le_of_not_ge hs) (le_of_not_ge hl) hm)
end EHP
