import Conjectures.Erdos.P114.M2575
import Conjectures.Erdos.P114.M0718
import Conjectures.Erdos.P114.M0759
import Conjectures.Erdos.P114.M2579
section
noncomputable section
open Polynomial Complex Metric Set
open scoped ENNReal
namespace EHP
open Certificates
private theorem quintic_moved_tail (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 5)
    (hc : IsCentered p) (τ : ℝ) (hτ : 0 < τ) (ht : τ ≤ 1/143)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      p.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ)) :
    curvedTailRelativeChange p τ 3 ≤ 27/100 := by
  have hsmall : τ ≤ 1/100 := ht.trans (by norm_num)
  have hrow := moved_small_degree_curved_tail 5 (9/50) (11/10) (Or.inl ⟨rfl,rfl⟩)
    p hp hd hc τ hτ hsmall hcv (by norm_num) (quintic_universal_bounds.1.trans (by norm_num))
  have hb : realBetaIntegral (1/10) (1/2) ≤ 12 := by
    linarith only [short_arc_beta_bound (1/10) (by norm_num),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hz : τ^(4/5:ℝ) ≤ 19/1000 := by
    apply (Real.rpow_le_rpow hτ.le ht (by norm_num : (0:ℝ)≤4/5)).trans
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5, ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/143)]
    norm_num [Real.rpow_natCast]
  obtain ⟨hs, hs'⟩ := moved_cutoff_three_radius τ hτ hsmall
  have hs₀ : 0 ≤ curvedRayStart τ 3 := by linarith only [hs]
  have hpwr : (curvedRayStart τ 3)^(6/5:ℝ) ≤ 15/4 := by
    apply (Real.rpow_le_rpow hs₀ hs' (by norm_num : (0:ℝ)≤6/5)).trans
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5, ←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num [Real.rpow_natCast]
  norm_num at hrow
  have hi : 0 ≤ realBetaIntegral (1/10) (1/2) :=
    (realBetaIntegral_pos _ _ (by norm_num) (by norm_num)).le
  have hfactor : (2/5:ℝ)*τ+27/250 ≤ (2/5)*(1/143)+27/250 := by linarith only [ht]
  have hfirst := mul_le_mul (mul_le_mul hfactor hb hi (by norm_num))
    hz (Real.rpow_nonneg hτ.le _) (by norm_num)
  have hsecond := mul_le_mul ht hpwr (Real.rpow_nonneg hs₀ _) (by norm_num)
  linarith only [hrow,hfirst,hsecond]
private theorem quintic_short_family_reduced (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/143)
    (hline : CollinearLineBound 5 (9/10)) : ShortArcFamilyStrict 5 τ := by
  have ht' : τ ≤ 1/100 := ht.trans (by norm_num)
  have hs := (moved_cutoff_three_radius τ hτ ht').1
  refine short_arc_family_of_moved_bounds 5 (by decide) τ (9/10) (23/50) (4/25) (27/100)
    hτ (by linarith only [ht]) (by linarith only [hs]) hline (by norm_num) ?_ ?_
    (fun p hp hd hc hcv => quintic_moved_tail p hp hd hc τ hτ ht hcv)
  · have hh := quintic_core_error_bound τ (1/143) hτ.le ht (by norm_num)
    convert hh.trans (show ((100/33:ℝ)*(1/143)+((100/33)*(1/143))^2)*20+
      (6/11)*((1/143)^2*27) ≤ 23/50 by norm_num) using 1; norm_num
  · have hh := quintic_straight_error_bound τ _ hτ.le ht'
      (mobius_energy_bounds 5 (by decide)).1 quintic_universal_bounds.1
    have hbound : 7*τ/(1/3-τ) ≤ 4/25 := by
      apply (div_le_iff₀ (by linarith only [ht] : 0<1/3-τ)).mpr
      linarith only [ht]
    dsimp only
    convert hh.trans hbound using 1; norm_num
theorem quintic_short_arc_of_reduced_line (hline : CollinearLineBound 5 (9/10))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hs : diam (criticalValues p)/2≤1/72) :
    length p < length (model 5) := by
  apply short_arc_strict_of_chord_family 5 (by decide) (1/72) (by norm_num) _ p hp hd hc hu hpos hs
  intro τ hτ htt hch
  have hsq := pow_le_pow_left₀ hτ.le htt 2
  have hch' := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hch
  exact quintic_short_family_reduced τ hτ (by linarith only [hsq,hch']) hline
theorem quintic_comparison_and_equality_of_reduced_line (hline : CollinearLineBound 5 (9/10))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 5 (by decide) _ p hp hd
  intro q hq hdq hc hu hpos hm
  by_cases short : diam (criticalValues q)/2 ≤ 1/72
  · exact quintic_short_arc_of_reduced_line hline q hq hdq hc hu hpos short
  by_cases long : 1/3 ≤ diam (criticalValues q)/2
  · apply strict_circle_length_of_line_contribution 5 (by decide) (9/10) (by norm_num) hline q hq hdq hc hu
    have hr := Real.rpow_le_rpow (by norm_num : 0≤(79/100:ℝ)^5)
      ((show (79/100:ℝ)^5≤1/3 by norm_num).trans long) (show 0≤(5:ℝ)⁻¹ by norm_num)
    have he : ((79/100:ℝ)^5)^((5:ℝ)⁻¹) = 79/100 := by
      simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast
        (by norm_num : 0≤(79/100:ℝ)) (by decide : (5:ℕ)≠0)
    rw [he] at hr
    norm_num only [Nat.cast_ofNat]
    linarith only [quintic_universal_bounds.2,hr]
  have exclude : ¬(∀ r : ℂ[X], r.Monic → r.natDegree=5 → length r ≤ length q) := by
    refine not_maximizing_of_diameter_cover_with_chord_mean 5 (by decide) 8
      FiniteCircle.quinticReducedLineCells FiniteCircle.quinticReducedLineCells_checked
      (99/50) (148/125) (9/10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) quintic_universal_bounds.1 ?_ ?_ hline ?_ ?_
      q hq hdq hc hpos ?_ ?_
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using quintic_rational_chord_bound
    · rw [circleCoefficient_cast]
      norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
        pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
    · intro δ _ hδ hδ₀ _
      have hi : δ≤1/3 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hδ
      have H := pow_le_pow_left₀ hδ₀ hi 2
      norm_num [chordMeanFactor] at H ⊢
      linarith only [H]
    · convert quintic_universal_bounds.2 using 1; norm_num
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (le_of_not_ge short)
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (le_of_not_ge long)
  exact False.elim (exclude hm)
end EHP
end
end
section
noncomputable section
open Polynomial Set
open scoped ENNReal
namespace EHP
theorem quintic_reduced_area_large_first (α β f : ℝ) (hf : 13/9 ≤ f) :
    ENNReal.ofReal (36/17) < quinticPhaseArea α β f 1 := by
  have hp : 0 < f := by linarith only [hf]
  have h : 36/17 ≤ Real.sqrt f*(17623/10000) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow, Real.sq_sqrt hp.le]
    linarith only [hf]
  exact (ENNReal.ofReal_le_ofReal h).trans_lt (quintic_phase_area_sqrt_minimum α β f 1 hp)
private theorem quintic_scaled_phase_area (α β f g : ℝ) (hf : 0≤f) (hg : 0≤g) (hp : 0<f+g)
    (hB : ∀ a b q : ℝ, 0≤q → ENNReal.ofReal (36/17) < quinticPhaseArea a b q 1) :
    ENNReal.ofReal ((72/85)*max (7/4*Real.sqrt f) (5/2*g^(1/3:ℝ))) <
      quinticPhaseArea α β f g := by
  let b := g^(1/3:ℝ)
  have hb : 0 ≤ b := Real.rpow_nonneg hg _
  have hb₃ : b^3 = g := by
    dsimp [b]
    rw [←Real.rpow_natCast _ 3, ←Real.rpow_mul hg]
    norm_num
  by_cases h : 5/2*b ≤ 7/4*Real.sqrt f
  · have hfpos : 0 < f := by
      by_contra! hz
      have hf₀ := le_antisymm hz hf
      rw [hf₀, Real.sqrt_zero, mul_zero] at h
      have hb₀ : b=0 := by linarith only [h,hb]
      rw [hb₀, zero_pow (by decide : 3 ≠ 0)] at hb₃
      linarith only [hp,hf₀,hb₃]
    rw [max_eq_left h]
    exact (ENNReal.ofReal_le_ofReal (by
      linarith only [Real.sqrt_nonneg f] :
        (72/85:ℝ)*(7/4*Real.sqrt f) ≤ Real.sqrt f*(17623/10000))).trans_lt
      (quintic_phase_area_sqrt_minimum α β f g hfpos)
  · have hbpos : 0 < b := by linarith only [lt_of_not_ge h, Real.sqrt_nonneg f]
    let q := f/b^2
    have hq : 0 ≤ q := div_nonneg hf (sq_nonneg b)
    have he := quintic_phase_area_scale α β q 1 b hbpos
    have hqf : b^2*q=f := by dsimp [q]; field_simp
    rw [hqf, mul_one, hb₃] at he
    rw [max_eq_right (le_of_not_ge h), he, show (72/85:ℝ)*(5/2*b)=b*(36/17) by ring,
      ENNReal.ofReal_mul hb]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hbpos).ne' ENNReal.ofReal_ne_top
      (hB α β q hq)
theorem quintic_comparison_and_equality_of_reduced_area
    (area : ∀ a ∈ Icc (0:ℝ) (Real.pi/2), ∀ b ∈ Icc (0:ℝ) Real.pi,
      ∀ q ∈ Ioo (1/2:ℝ) (13/9), ENNReal.ofReal (36/17) < quinticPhaseArea a b q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  have hB (a b q : ℝ) (hq : 0≤q) : ENNReal.ofReal (36/17) < quinticPhaseArea a b q 1 := by
    by_cases small : q ≤ 1/2
    · exact (ENNReal.ofReal_le_ofReal (show (36/17:ℝ)≤5/2 by norm_num)).trans_lt
        (Certificates.QuinticHalf.area_small_half a b q ⟨hq, small⟩)
    by_cases large : 13/9 ≤ q
    · exact quintic_reduced_area_large_first a b q large
    obtain ⟨α, hα, β, hβ, h⟩ := quintic_phase_representative a b
    rw [h]
    exact area α hα β hβ q ⟨lt_of_not_ge small, lt_of_not_ge large⟩
  apply quintic_comparison_and_equality_of_reduced_line _ p hp hd
  have hscale : (72/85:ℝ)*(17/16)=9/10 := by norm_num
  rw [←hscale]
  apply quintic_line_of_scaled_shape_deficit _ (by norm_num) quintic_shape_bound
  intro q hq hdq hc w e he hpos
  have hh := cubic_phase_area_bound q hq (by omega) hc w e he
  simp only [hdq,show (5:ℕ)-2=3 by decide,show (5:ℕ)-3=2 by decide,
    show (5:ℕ).choose 2=10 by decide,show (5:ℕ).choose 3=10 by decide] at hh
  norm_num only [Nat.cast_ofNat] at hh
  let A : ℂ := 3*q.coeff 3/10
  let B : ℂ := q.coeff 2/10
  let α := 5*(A.arg/2)-e.arg
  let β := B.arg-3*(A.arg/2)
  change quinticPhaseArea α β ‖A‖ ‖B‖ ≤ ENNReal.ofReal (affineLineDeficit q w e) at hh
  have hlt := (quintic_scaled_phase_area α β ‖A‖ ‖B‖ (norm_nonneg _) (norm_nonneg _) hpos hB).trans_le hh
  by_contra! hn
  exact hlt.not_ge (ENNReal.ofReal_le_ofReal hn)
theorem quintic_comparison_and_equality_of_reduced_midpoint_counts
    (counts : ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi,
      ∀ q ∈ Ioo (1/2:ℝ) (13/9), 25992 ≤ quinticMidpointCount α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply quintic_comparison_and_equality_of_reduced_area _ p hp hd
  intro α hα β hβ q hq
  apply quintic_area_of_positive_midpoints α β q 1 (36/17) 22088 (by norm_num) _ (counts α hα β hβ q hq)
  push_cast
  linarith only [Real.pi_gt_d6]
end EHP
end
end
