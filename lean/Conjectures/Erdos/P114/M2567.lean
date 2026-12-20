import Conjectures.Erdos.P114.M1373
import Conjectures.Erdos.P114.M0467
import Conjectures.Erdos.P114.M0634
import Conjectures.Erdos.P114.M2506
import Conjectures.Erdos.P114.M2474
import Conjectures.Erdos.P114.M1378
import Conjectures.Erdos.P114.M2509
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem quartic_first_exterior_energy (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    (9 * Real.pi / 32) * ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 ≤
      sourceCoefficientExcess p 4 (fun _ => deformationQuotient p) 1 := by
  have hn : 0 < p.natDegree := by omega
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn hcv
  have hge (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) := (hg t ht).1
  obtain ⟨H, hH0, _hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn g hg0 hga hge
  have hHe (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) := (hH t ht).1
  have Henergy := first_exterior_coefficient_energy p hp (by omega) hcv
    g H hg0 hga hge hH0 hHa hHe
  rw [hd, quartic_exterior_sqrt_coefficient p hp hd hc g H hg0 hga hge hH0 hHa hHe] at Henergy
  norm_num only [Nat.cast_ofNat] at Henergy
  convert! Henergy using 2; ring
theorem quartic_coefficient_mass_bound (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal ((9 * Real.pi / 32) *
      ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2) +
      ENNReal.ofReal ((29 / 20 : ℝ) *
        (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹)) ≤
      ENNReal.ofReal (mobiusUniversalBound 4) := by
  have Hmass := length_add_first_excess_diameter_le_of_line_bound 4 (by norm_num)
    (29 / 20) (by norm_num) (by
      intro q hq hdq _hc hpair w₀ u hu hline
      have H := (quartic_line_comparison q hq hdq hpair w₀ u hu hline).le
      rw [sqrt_sqrt_eq_rpow_quarter _ (div_nonneg Metric.diam_nonneg (by norm_num))] at H
      exact H) p hp hd hc hcv
  norm_num only [Nat.cast_ofNat] at Hmass ⊢
  apply le_trans _ Hmass
  gcongr
  exact quartic_first_exterior_energy p hp hd hc (fun ζ hζ => (hcv ζ hζ).le)
theorem quartic_coefficient_mass_bound_real (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    (length p).toReal + (9 * Real.pi / 32) *
      ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 +
      (29 / 20 : ℝ) * (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) ≤
      mobiusUniversalBound 4 := by
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (quartic_coefficient_mass_bound p hp hd hc hcv)
  have hU : 0 ≤ mobiusUniversalBound 4 := by
    have H0 := quartic_circle_mass_bound_real p hp hd hc hcv
    exact le_trans (by positivity) H0
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨(length_lt_top p (by omega)).ne, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (length_lt_top p (by omega)).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hU] at H
  exact H
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set
namespace EHP
theorem three_unit_values_sum_lower (v₁ v₂ v₃ : ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδu : δ ≤ 1 / 15)
    (hv1 : ‖v₁‖ = 1) (hv2 : ‖v₂‖ = 1) (hv3 : ‖v₃‖ = 1)
    (h12 : ‖v₁ - v₂‖ ≤ 2 * δ) (h13 : ‖v₁ - v₃‖ ≤ 2 * δ)
    (h23 : ‖v₂ - v₃‖ ≤ 2 * δ) :
    (149 / 50 : ℝ) ≤ ‖v₁ + v₂ + v₃‖ := by
  have hi : ‖v₁ + v₂ + v₃‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 + ‖v₁ - v₃‖ ^ 2 + ‖v₂ - v₃‖ ^ 2 =
      3 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im]
    ring
  rw [hv1, hv2, hv3] at hi
  have H12 := pow_le_pow_left₀ (norm_nonneg _) h12 2
  have H13 := pow_le_pow_left₀ (norm_nonneg _) h13 2
  have H23 := pow_le_pow_left₀ (norm_nonneg _) h23 2
  have Hδ := pow_le_pow_left₀ hδ hδu 2
  nlinarith [norm_nonneg (v₁ + v₂ + v₃)]
theorem quartic_small_diameter_coefficient_lower (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : Metric.diam (criticalValues p) / 2 ≤ (1 / 15 : ℝ)) :
    (73 / 200 : ℝ) ≤ ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ := by
  obtain ⟨s, t, hroots, _hA, _hB⟩ := centered_quartic_critical_parameters p hp hd hc
  have hne : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hcrit (ζ : ℂ) (hζ : ζ ∈ ({s, t, -s - t} : Multiset ℂ)) : IsCriticalPoint p ζ :=
    (mem_roots hne).mp (by simpa only [hroots] using hζ)
  have hs := hcrit s (by simp)
  have ht := hcrit t (by simp)
  have hu := hcrit (-s - t) (by simp)
  let δ := Metric.diam (criticalValues p) / 2
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hbound (ζ η : ℂ) (hζ : IsCriticalPoint p ζ) (hη : IsCriticalPoint p η) :
      ‖p.eval ζ - p.eval η‖ ≤ 2 * δ := by
    have H := Metric.dist_le_diam_of_mem (criticalValues_finite p (by omega)).isBounded
      (show p.eval ζ ∈ criticalValues p from ⟨ζ, hζ, rfl⟩)
      (show p.eval η ∈ criticalValues p from ⟨η, hη, rfl⟩)
    rw [dist_eq_norm] at H
    dsimp only [δ]
    linarith
  have HS := three_unit_values_sum_lower (p.eval s) (p.eval t) (p.eval (-s - t)) δ hδ0 hδ
    (hcv s hs) (hcv t ht) (hcv (-s - t) hu)
    (hbound s t hs ht) (hbound s (-s - t) hs hu) (hbound t (-s - t) ht hu)
  have Hsum : (149 / 50 : ℝ) ≤ ‖(p.derivative.roots.map p.eval).sum‖ := by
    rw [hroots]
    simpa [add_assoc] using HS
  have Hcoeff := quartic_quadratic_coefficient_diameter p hp hd hc
  have he : (p.derivative.roots.map p.eval).sum / 8 =
      (3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128) - (p.coeff 2) ^ 2 / 128 := by
    rw [quartic_sum_critical_values p hp hd hc]
    ring
  have Hnorm := norm_sub_le (3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128)
    ((p.coeff 2) ^ 2 / 128)
  rw [← he] at Hnorm
  simp only [norm_div, norm_pow] at Hnorm
  norm_num only [norm_ofNat] at Hnorm
  linarith
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric
open scoped ENNReal
namespace EHP
theorem quartic_middle_diameter_gap (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδl : (128 / 4097 : ℝ) ≤ Metric.diam (criticalValues p) / 2)
    (hδu : Metric.diam (criticalValues p) / 2 ≤ (1 / 15 : ℝ)) :
    (3 / 40 : ℝ) * (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) <
      (length (model 4)).toReal - (length p).toReal := by
  have Hcoeff := quartic_small_diameter_coefficient_lower p hp hd hc hcv hδu
  have hpi : (314 / 100 : ℝ) ≤ Real.pi := by
    convert! Real.pi_gt_d2.le using 1; norm_num
  have HE : (47 / 400 : ℝ) < (9 * Real.pi / 32) *
      ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 := by
    calc
      (47 / 400 : ℝ) < (9 * (314 / 100) / 32) * (73 / 200) ^ 2 := by norm_num
      _ ≤ _ := by
        gcongr
  let δ := Metric.diam (criticalValues p) / 2
  let t : ℝ := δ ^ ((4 : ℝ)⁻¹)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hδ0 _
  have ht4 : t ^ 4 = δ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0]
    norm_num
  have hsmall : (21 / 50 : ℝ) < t := by
    apply lt_of_pow_lt_pow_left₀ 4 ht
    rw [ht4]
    exact lt_of_lt_of_le (by norm_num) hδl
  have Hmass := quartic_coefficient_mass_bound_real p hp hd hc hcv
  have Hgap := quartic_universal_model_gap
  change (length p).toReal + _ + (29 / 20 : ℝ) * t ≤ mobiusUniversalBound 4 at Hmass
  change (3 / 40 : ℝ) * t < _
  linarith
theorem quartic_diameter_ge_cutoff_gap (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (128 / 4097 : ℝ) ≤ Metric.diam (criticalValues p) / 2) :
    (3 / 40 : ℝ) * (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) <
      (length (model 4)).toReal - (length p).toReal := by
  by_cases hlarge : (1 / 15 : ℝ) ≤ Metric.diam (criticalValues p) / 2
  · exact quartic_large_diameter_gap p hp hd hc hcv hlarge
  · exact quartic_middle_diameter_gap p hp hd hc hcv hδ (le_of_not_ge hlarge)
theorem quartic_diameter_ge_cutoff_strict (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (128 / 4097 : ℝ) ≤ Metric.diam (criticalValues p) / 2) :
    length p < length (model 4) := by
  have H := quartic_diameter_ge_cutoff_gap p hp hd hc hcv hδ
  have hnonneg : 0 ≤ (3 / 40 : ℝ) *
      (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) := by positivity
  have Hreal : (length p).toReal < (length (model 4)).toReal := by linarith
  exact (ENNReal.toReal_lt_toReal (length_lt_top p (by omega)).ne
    (length_lt_top (model 4) (by
      change 0 < (X ^ 4 - C (1 : ℂ)).natDegree
      rw [natDegree_X_pow_sub_C]
      norm_num)).ne).mp Hreal
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric
open scoped ENNReal
namespace EHP
theorem quartic_middle_fixed_gap (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδl : (16 / 625 : ℝ) ≤ Metric.diam (criticalValues p) / 2)
    (hδu : Metric.diam (criticalValues p) / 2 ≤ (1 / 15 : ℝ)) :
    (1 / 400 : ℝ) < (length (model 4)).toReal - (length p).toReal := by
  have Hcoeff := quartic_small_diameter_coefficient_lower p hp hd hc hcv hδu
  have hpi : (314 / 100 : ℝ) ≤ Real.pi := by
    convert! Real.pi_gt_d2.le using 1; norm_num
  have HE : (47 / 400 : ℝ) < (9 * Real.pi / 32) *
      ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 := by
    calc
      (47 / 400 : ℝ) < (9 * (314 / 100) / 32) * (73 / 200) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  let δ := Metric.diam (criticalValues p) / 2
  let t : ℝ := δ ^ ((4 : ℝ)⁻¹)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hδ0 _
  have ht4 : t ^ 4 = δ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0]
    norm_num
  have htmin : (2 / 5 : ℝ) ≤ t := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) ht
    rw [ht4]
    convert! hδl using 1; norm_num
  have Hmass := quartic_coefficient_mass_bound_real p hp hd hc hcv
  have Hgap := quartic_universal_model_gap
  change (length p).toReal + _ + (29 / 20 : ℝ) * t ≤ mobiusUniversalBound 4 at Hmass
  linarith
theorem quartic_diameter_ge_improved_cutoff_strict (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (16 / 625 : ℝ) ≤ Metric.diam (criticalValues p) / 2) :
    length p < length (model 4) := by
  by_cases hlarge : (1 / 15 : ℝ) ≤ Metric.diam (criticalValues p) / 2
  · exact quartic_large_diameter_strict p hp hd hc hcv hlarge
  · have H := quartic_middle_fixed_gap p hp hd hc hcv hδ (le_of_not_ge hlarge)
    have Hreal : (length p).toReal < (length (model 4)).toReal := by linarith
    exact (ENNReal.toReal_lt_toReal (length_lt_top p (by omega)).ne
      (length_lt_top (model 4) (by
        change 0 < (X ^ 4 - C (1 : ℂ)).natDegree
        rw [natDegree_X_pow_sub_C]
        norm_num)).ne).mp Hreal
end EHP
end
end
