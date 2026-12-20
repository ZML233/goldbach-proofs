import Conjectures.Erdos.P114.M0704
import Conjectures.Erdos.P114.M0313
import Conjectures.Erdos.P114.M0513
import Conjectures.Erdos.P114.M0581
import Conjectures.Erdos.P114.M0679
import Conjectures.Erdos.P114.M0676
import Conjectures.Erdos.P114.M0646
import Conjectures.Erdos.P114.M0705
import Conjectures.Erdos.P114.M0708
section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates EHP.Certificates.ConditionalDescent
namespace EHP
theorem nonic_coefficients_of_small_affine_deficit (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=9) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hsmall : affineLineDeficit p w u ≤ 41/50) :
    ∀ j, 2≤j → j≤9 → ‖p.coeff j‖ ≤ (nonicDescentCaps j:ℝ) := by
  have hinit : CoefficientsWithin p 9 #[] := by intro j _ hj; simp at hj
  have hsmall' : affineLineDeficit p w u ≤ ((41/50:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hsmall
  have h4 := step9_4.propagate 9 #[] (41/50) (by norm_num) checked9_4 p hp hd hc w u hu hsmall' hinit
  have h3 := step9_3.propagate 9 bounds9_4 (41/50) (by norm_num) checked9_3 p hp hd hc w u hu hsmall' h4
  have h2 : CoefficientsWithin p 9 bounds9_2 :=
    step9_2.propagate 9 bounds9_3 (41/50) (by norm_num) checked9_2 p hp hd hc w u hu hsmall' h3
  have hround : ∀ i : Fin 6, descentEntry bounds9_2 (9-(i.val+2)) ≤ nonicDescentCaps (i.val+2) := by
    decide +kernel
  intro j hj hj'
  by_cases h7 : j≤7
  · have hsize : bounds9_2.size=8 := by decide
    have h := h2 (9-j) (by omega) (by rw [hsize]; omega)
    rw [show 9-(9-j)=j by omega] at h
    have hi := hround ⟨j-2,by omega⟩
    simp only [Nat.sub_add_cancel hj] at hi
    exact h.trans (Rat.cast_le.mpr hi)
  · have h₈ : p.coeff 8=0 := by simpa only [IsCentered,hd] using hc
    have h₉ : p.coeff 9=1 := hd ▸ hp.coeff_natDegree
    rcases (by omega : j=8 ∨ j=9) with rfl|rfl <;> norm_num [nonicDescentCaps,h₈,h₉]
theorem nonic_linear_coefficient_from_signed_variance (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=9) (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (hcap : ∀ j, 2≤j → j≤7 → ‖p.coeff j‖ ≤ (nonicDescentCaps j:ℝ)) :
    4/13 < ‖p.coeff 1‖ := by
  by_contra! h₁
  have hc' : p.coeff 8=0 := by simpa only [IsCentered,hd] using hc
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 9 (by decide) hp hd hdiam v a ha hcol
  rw [SignedVariance.expansion9 p hc' S hS] at hV
  have hall (i : Fin 7) : ‖p.coeff (i.val+1)‖ ≤ (nonicDescentCaps (i.val+1):ℝ) := by
    by_cases hi : i.val=0
    · simpa [hi,nonicDescentCaps] using h₁
    · exact hcap _ (by omega) (by omega)
  have hu := norm_variancePolynomialValue_le _ _ hall SignedVariance.terms9
  exact (not_lt_of_ge (hV.trans hu)) (by exact_mod_cast nonic_descent_variance_lt_two)
theorem nonic_affine_line_comparison (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9)
    (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (w u : ℂ) (hu : ‖u‖=1) : 41/50 < affineLineDeficit p w u := by
  by_contra! hsmall
  have hcap := nonic_coefficients_of_small_affine_deficit p hp hd hc w u hu hsmall
  have h₁ := nonic_linear_coefficient_from_signed_variance p hp hd hc hdiam v a ha hcol
    (fun j hj hj' => hcap j hj (by omega))
  obtain ⟨q,hq,hdq,hcq,hnorm,_,_,hline⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  have hq₁ : ((4/13:ℚ):ℝ) ≤ ‖q.coeff 1‖ := by
    rw [hnorm 1 (by decide)]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h₁.le
  have hqcap (j : ℕ) (hj : 2≤j) (hj' : j≤9) : ‖q.coeff j‖ ≤ (nonicDescentCaps j:ℝ) :=
    (hnorm j (by omega)).le.trans (hcap j hj hj')
  have h := nonic_line_deficit_of_grid nonicDescentCaps (4/13) 512 (by decide) q hq
    (hdq.trans hd) hcq hq₁ hqcap NonicDescentStrips.cellHeight 9661
    (fun k _ i _ => NonicDescentStrips.height_checked _ _ (stripGridX_lt i) (stripGridY_lt k i))
    (fun k hk => NonicDescentStrips.area_checked ⟨k,hk⟩)
  rw [hline] at h
  push_cast at h
  linarith only [h, hsmall, Real.pi_gt_d2]
theorem collinear_line_bound_nine : CollinearLineBound 9 (41/50) := by
  intro p hp hd hc hdiam w u hu hcol
  exact nonic_affine_line_comparison p hp hd hc hdiam w u
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol w u hu
end EHP
end
end
section
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP
theorem strict_circle_length_of_line_contribution (n : ℕ) (hn : 2 ≤ n)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hgap : mobiusUniversalBound n <
      (length (model n)).toReal + L * (diam (criticalValues p)/2)^(n:ℝ)⁻¹) :
    length p < length (model n) := by
  have upper := collinear_circle_mass n hn L hL hline p hp hd hc hu
  have hdrop : length p + ENNReal.ofReal (L * (diam (criticalValues p)/2)^(n:ℝ)⁻¹) ≤
      ENNReal.ofReal (mobiusUniversalBound n) :=
    (add_le_add (le_add_right le_rfl) le_rfl).trans upper
  have hfin := (length_lt_top p (by omega)).ne
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdrop
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hL (Real.rpow_nonneg (div_nonneg diam_nonneg (by norm_num)) _)),
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at h
  by_contra! hbad
  linarith only [h, hgap, ENNReal.toReal_mono hfin hbad]
theorem nonic_short_arc_cutoff : ShortArcCutoff 9 (1/3601) (41/50) := by
  apply shortArcCutoff_of_parameter_bound 9 (by decide) (1/3601) (41/50) (1/7200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : ((1/7200:ℝ)^(8/9:ℝ))^9 = (1/7200:ℝ)^8 := by
    rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/7200)]
    norm_num [Real.rpow_natCast]
  have hr : (1/7200:ℝ)^(8/9:ℝ) ≤ 1/2500 := by
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by norm_num)
    rw [hp]
    norm_num
  norm_num only [Nat.cast_ofNat, show 1-(9:ℝ)⁻¹=8/9 by norm_num,
    show Real.sqrt 9 = 3 by norm_num]
  linarith only [hr]
theorem nonic_short_arc_strict (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hpos : 0 < diam (criticalValues p)) (hsmall : diam (criticalValues p)/2 ≤ 1/3601) :
    length p < length (model 9) :=
  short_arc_strict_of_chord_cutoff 9 (by decide) _ _ nonic_short_arc_cutoff
    (collinear_real_normalized_bound 9 (by decide) _ collinear_line_bound_nine)
    p hp hd hc hu hpos hsmall
theorem nonic_large_diameter_strict (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (89/100:ℝ)^9 ≤ diam (criticalValues p)/2) :
    length p < length (model 9) := by
  apply strict_circle_length_of_line_contribution 9 (by decide) (41/50) (by norm_num)
    collinear_line_bound_nine p hp hd hc hu
  have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (89/100:ℝ)^9) hδ
    (show 0 ≤ (9:ℝ)⁻¹ by norm_num)
  rw [show ((89/100:ℝ)^9)^(9:ℝ)⁻¹ = 89/100 from
    Real.pow_rpow_inv_natCast (by norm_num) (by decide : 9 ≠ 0)] at h
  norm_num only [Nat.cast_ofNat]
  linarith only [nonic_universal_gap, h]
end EHP
end
end
