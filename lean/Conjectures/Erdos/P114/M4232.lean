import Conjectures.Erdos.P114.M2821
import Conjectures.Erdos.P114.M4218
import Conjectures.Erdos.P114.M2747
import Conjectures.Erdos.P114.M2808
import Conjectures.Erdos.P114.M2809
noncomputable section
open Polynomial Metric Set
open EHP.Certificates EHP.Certificates.SmallPairedDescent EHP.Certificates.PairedFirstDerivative
namespace EHP
private theorem complete_coefficient_box (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hd : p.natDegree = n) (hc : IsCentered p) (box : ℕ → ℚ)
    (center : box (n-1) = 0) (lead : box n = 1)
    (caps : ∀ j, 2 ≤ j → j < n-1 → ‖p.coeff j‖ ≤ (box j : ℝ)) :
    ∀ j, 1 < j → j ≤ n → ‖p.coeff j‖ ≤ (box j : ℝ) := by
  intro j hj hjn
  by_cases low : j < n-1
  · exact caps j hj low
  by_cases top : j = n
  · subst j
    have h : p.coeff n = 1 := hd ▸ hp.coeff_natDegree
    simp [h, lead]
  · have idx : j = n-1 := by omega
    have h : p.coeff (n-1) = 0 := by simpa only [IsCentered,hd] using hc
    simp [idx, h, center]
theorem sextic_affine_deficit_of_paired_bounds (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 6) (hc : IsCentered p) (hdiam : diam (criticalValues p) = 2)
    (v a : ℂ) (ha : a ≠ 0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (h₄ : ‖p.coeff 4‖ ≤ 9/20) (h₃ : ‖p.coeff 3‖ ≤ 9/20) (w u : ℂ) (hu : ‖u‖ = 1) :
    73/100 < affineLineDeficit p w u := by
  by_contra! hs
  have hcenter : p.coeff 5 = 0 := by simpa only [IsCentered, hd] using hc
  have seeds : CoefficientsWithin p 6 seeds6 := by
    intro j hj hlt
    have hs' : seeds6.size = 4 := by decide
    rw [hs'] at hlt
    interval_cases j <;> norm_num [descentEntry, seeds6, hcenter] at * <;> assumption
  have small : affineLineDeficit p w u ≤ ((73/100 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hs
  have coeffs := step6_2.propagate_radial 6 seeds6 (73/100) (by norm_num)
    contour6_2 checked6_2 p hp hd hc w u hu small seeds
  have caps := coefficients_of_descent_array p 6 bounds6_2 box6 coeffs (by decide) (by decide +kernel)
  have linear := sextic_linear_lower_of_variance_caps p hp hd hc hdiam v a ha hcol
    (fun i => box6 (i.val+1)) boxVariance6 (fun i hi =>
      caps _ (by have : i.val ≠ 0 := fun he => hi (Fin.ext he); omega) (by omega))
  have bound := affine_deficit_of_paired_hasse_grid grid6 (by decide) (by decide) (by decide)
    (by decide) 5 1 (by decide) (by decide) box6 (box6 1) 0 (by norm_num [box6]) le_rfl
    table6.heights heightsChecked6 8836 areaChecked6 p hp hd hc
    (complete_coefficient_box p hp 6 hd hc box6 (by decide) (by decide) caps)
    linear.le (by simpa only [Rat.cast_zero] using norm_nonneg (p.coeff 4)) w u hu
  change Real.pi/144 * (8836/256) ≤ _ at bound
  linarith only [bound, hs, Real.pi_gt_d2]
theorem septic_affine_deficit_of_paired_bounds (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 7) (hc : IsCentered p) (hdiam : diam (criticalValues p) = 2)
    (v a : ℂ) (ha : a ≠ 0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (h₅ : ‖p.coeff 5‖ ≤ 1/2) (w u : ℂ) (hu : ‖u‖ = 1) :
    367/500 < affineLineDeficit p w u := by
  by_contra! hs
  have hcenter : p.coeff 6 = 0 := by simpa only [IsCentered, hd] using hc
  have seeds : CoefficientsWithin p 7 seeds7 := by
    intro j hj hlt
    have hs' : seeds7.size = 3 := by decide
    rw [hs'] at hlt
    interval_cases j <;> norm_num [descentEntry, seeds7, hcenter] at *; assumption
  have small : affineLineDeficit p w u ≤ ((367/500 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hs
  have s4 := step7_4.propagate_radial 7 seeds7 (367/500) (by norm_num)
    contour7_4 checked7_4 p hp hd hc w u hu small seeds
  have s3 := step7_3.propagate_radial 7 bounds7_4 (367/500) (by norm_num)
    contour7_3 checked7_3 p hp hd hc w u hu small s4
  have coeffs := step7_2.propagate_radial 7 bounds7_3 (367/500) (by norm_num)
    contour7_2 checked7_2 p hp hd hc w u hu small s3
  have caps := coefficients_of_descent_array p 7 bounds7_2 box7 coeffs (by decide) (by decide +kernel)
  have linear := septic_linear_lower_of_variance_caps p hp hd hc hdiam v a ha hcol
    (fun i => box7 (i.val+1)) boxVariance7 (fun i hi =>
      caps _ (by have : i.val ≠ 0 := fun he => hi (Fin.ext he); omega) (by omega))
  have bound := affine_deficit_of_paired_hasse_grid grid7 (by decide) (by decide) (by decide)
    (by decide) 6 1 (by decide) (by decide) box7 (box7 1) 0 (by norm_num [box7]) le_rfl
    table7.heights heightsChecked7 10128 areaChecked7 p hp hd hc
    (complete_coefficient_box p hp 7 hd hc box7 (by decide) (by decide) caps)
    linear.le (by simpa only [Rat.cast_zero] using norm_nonneg (p.coeff 5)) w u hu
  change Real.pi/168 * (10128/256) ≤ _ at bound
  linarith only [bound, hs, Real.pi_gt_d2]
theorem sextic_comparison_and_equality_of_remaining_paired_range
    (remaining : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q → diam (criticalValues q)=2 →
      ‖q.coeff 2‖ ≤ 1173/1000 → ‖q.coeff 3‖ ≤ 1073/1000 → ‖q.coeff 4‖ ≤ 1219/1000 →
      (9/20 < ‖q.coeff 4‖ ∨ 9/20 < ‖q.coeff 3‖) →
      ∀ w u : ℂ, ‖u‖=1 → criticalValues q ⊆ range (fun t : ℝ => w+u*(t:ℂ)) →
        73/100 < affineLineDeficit q w u)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p ≤ length (model 6) ∧ (length p = length (model 6) ↔ IsExtremalForm 6 p) := by
  apply sextic_comparison_and_equality_of_remaining_moment_range _ p hp hd
  intro q hq hdq hc hdiam h₂ h₃ h₄ _ w u hu hcol
  by_cases h : ‖q.coeff 4‖ ≤ 9/20 ∧ ‖q.coeff 3‖ ≤ 9/20
  · exact sextic_affine_deficit_of_paired_bounds q hq hdq hc hdiam w u
      (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol h.1 h.2 w u hu
  · have outside : 9/20 < ‖q.coeff 4‖ ∨ 9/20 < ‖q.coeff 3‖ := by
      by_cases h₄' : ‖q.coeff 4‖ ≤ 9/20
      · exact Or.inr (lt_of_not_ge fun h₃' => h ⟨h₄', h₃'⟩)
      · exact Or.inl (lt_of_not_ge h₄')
    exact remaining q hq hdq hc hdiam h₂ h₃ h₄ outside w u hu hcol
theorem septic_comparison_and_equality_of_remaining_paired_range
    (remaining : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q → diam (criticalValues q)=2 →
      ‖q.coeff 2‖ ≤ 425/1000 → ‖q.coeff 3‖ ≤ 271/1000 → ‖q.coeff 4‖ ≤ 660/1000 →
      ‖q.coeff 5‖ ∈ Ioc (1/2:ℝ) (853/1000) →
      ∀ w u : ℂ, ‖u‖=1 → criticalValues q ⊆ range (fun t : ℝ => w+u*(t:ℂ)) →
        367/500 < affineLineDeficit q w u)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p = length (model 7) ↔ IsExtremalForm 7 p) := by
  apply septic_comparison_and_equality_of_remaining_moment_range _ p hp hd
  intro q hq hdq hc hdiam h₂ h₃ h₄ h₅ w u hu hcol
  by_cases h : ‖q.coeff 5‖ ≤ 1/2
  · exact septic_affine_deficit_of_paired_bounds q hq hdq hc hdiam w u
      (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol h w u hu
  · exact remaining q hq hdq hc hdiam h₂ h₃ h₄ ⟨lt_of_not_ge h,h₅.2⟩ w u hu hcol
end EHP
