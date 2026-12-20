import Conjectures.Erdos.P114.M2815
import Conjectures.Erdos.P114.M4198
import Conjectures.Erdos.P114.M2813
import Conjectures.Erdos.P114.M2774
import Conjectures.Erdos.P114.M2745
noncomputable section
open Polynomial Metric Set
open EHP.Certificates EHP.Certificates.SmallMomentDescent EHP.Certificates.SmallDegreeMomentStrips
namespace EHP
theorem coefficients_of_descent_array (p : ℂ[X]) (n : ℕ) (a : Array ℕ) (b : ℕ → ℚ)
    (caps : CoefficientsWithin p n a) (hlen : a.size=n-1)
    (rounding : ∀ i : Fin (n-3), descentEntry a (n-(i.val+2)) ≤ b (i.val+2)) :
    ∀ j, 2 ≤ j → j < n-1 → ‖p.coeff j‖ ≤ (b j:ℝ) := by
  intro j hj hj'
  have h := caps (n-j) (by omega) (by rw [hlen]; omega)
  rw [show n-(n-j)=j by omega] at h
  have hr := rounding ⟨j-2,by omega⟩
  simp only [Nat.sub_add_cancel hj] at hr
  exact h.trans (Rat.cast_le.mpr hr)
theorem sextic_affine_deficit_of_moment_bounds (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=6) (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (h₄ : ‖p.coeff 4‖ ≤ 2/5) (h₃ : ‖p.coeff 3‖ ≤ 2/5) (w u : ℂ) (hu : ‖u‖=1) :
    73/100 < affineLineDeficit p w u := by
  by_contra! hs
  have hcenter : p.coeff 5=0 := by simpa only [IsCentered,hd] using hc
  have init : CoefficientsWithin p 6 seeds6 := by
    intro j hj ht
    have hsize : seeds6.size=4 := by decide
    rw [hsize] at ht
    interval_cases j <;> norm_num [descentEntry,seeds6,hcenter] at * <;> assumption
  have hh : affineLineDeficit p w u ≤ ((73/100:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hs
  have result : CoefficientsWithin p 6 bounds6_2 := step6_2.propagate_radial 6 seeds6 (73/100)
    (by norm_num) contour6_2 checked6_2 p hp hd hc w u hu hh init
  have caps := coefficients_of_descent_array p 6 bounds6_2 box6 result (by decide) (by decide +kernel)
  have linear := sextic_linear_lower_of_variance_caps p hp hd hc hdiam v a ha hcol
    (fun i => box6 (i.val+1)) boxVariance6 (fun i hi =>
      caps _ (by have : i.val ≠ 0 := fun he => hi (Fin.ext he); omega) (by omega))
  have bound := affine_deficit_of_moment_strip_grid 5 (by decide) box6 (by decide) (by decide)
    16 96 256 2871 (by decide) (by decide) (by decide) height6 heightsChecked6 areaChecked6
    p hp hd hc linear.le caps w u hu
  linarith only [bound,hs,Real.pi_gt_d2]
theorem septic_affine_deficit_of_moment_bounds (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=7) (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (h₅ : ‖p.coeff 5‖ ≤ 21/50) (w u : ℂ) (hu : ‖u‖=1) :
    367/500 < affineLineDeficit p w u := by
  by_contra! hs
  have hcenter : p.coeff 6=0 := by simpa only [IsCentered,hd] using hc
  have init : CoefficientsWithin p 7 seeds7 := by
    intro j hj ht
    have hsize : seeds7.size=3 := by decide
    rw [hsize] at ht
    interval_cases j <;> norm_num [descentEntry,seeds7,hcenter] at *; assumption
  have hh : affineLineDeficit p w u ≤ ((367/500:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hs
  have s4 := step7_4.propagate_radial 7 seeds7 (367/500) (by norm_num)
    contour7_4 checked7_4 p hp hd hc w u hu hh init
  have s3 := step7_3.propagate_radial 7 bounds7_4 (367/500) (by norm_num)
    contour7_3 checked7_3 p hp hd hc w u hu hh s4
  have s2 : CoefficientsWithin p 7 bounds7_2 := step7_2.propagate_radial 7 bounds7_3 (367/500)
    (by norm_num) contour7_2 checked7_2 p hp hd hc w u hu hh s3
  have caps := coefficients_of_descent_array p 7 bounds7_2 box7 s2 (by decide) (by decide +kernel)
  have linear := septic_linear_lower_of_variance_caps p hp hd hc hdiam v a ha hcol
    (fun i => box7 (i.val+1)) boxVariance7 (fun i hi =>
      caps _ (by have : i.val ≠ 0 := fun he => hi (Fin.ext he); omega) (by omega))
  have bound := affine_deficit_of_moment_strip_grid 6 (by decide) box7 (by decide) (by decide)
    16 112 256 3375 (by decide) (by decide) (by decide) height7 heightsChecked7 areaChecked7
    p hp hd hc linear.le caps w u hu
  linarith only [bound,hs,Real.pi_gt_d2]
theorem sextic_comparison_and_equality_of_remaining_moment_range
    (remaining : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q → diam (criticalValues q)=2 →
      ‖q.coeff 2‖ ≤ 1173/1000 → ‖q.coeff 3‖ ≤ 1073/1000 → ‖q.coeff 4‖ ≤ 1219/1000 →
      (2/5 < ‖q.coeff 4‖ ∨ 2/5 < ‖q.coeff 3‖) →
      ∀ w u : ℂ, ‖u‖=1 → criticalValues q ⊆ range (fun t : ℝ => w+u*(t:ℂ)) →
        73/100 < affineLineDeficit q w u)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p ≤ length (model 6) ∧ (length p = length (model 6) ↔ IsExtremalForm 6 p) := by
  apply sextic_comparison_and_equality_of_line _ p hp hd
  intro q hq hdq hc hdiam w u hu hcol
  by_contra! hs
  obtain ⟨h2,h3,h4⟩ := sextic_coefficients_of_small_deficit q hq hdq hc w u hu hs
  apply (not_lt_of_ge hs)
  by_cases both : ‖q.coeff 4‖ ≤ 2/5 ∧ ‖q.coeff 3‖ ≤ 2/5
  · exact sextic_affine_deficit_of_moment_bounds q hq hdq hc hdiam w u
      (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol both.1 both.2 w u hu
  · have outside : 2/5 < ‖q.coeff 4‖ ∨ 2/5 < ‖q.coeff 3‖ := by
      by_cases h : ‖q.coeff 4‖ ≤ 2/5
      · exact Or.inr (lt_of_not_ge (fun h' => both ⟨h,h'⟩))
      · exact Or.inl (lt_of_not_ge h)
    exact remaining q hq hdq hc hdiam h2 h3 h4 outside w u hu hcol
theorem septic_comparison_and_equality_of_remaining_moment_range
    (remaining : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q → diam (criticalValues q)=2 →
      ‖q.coeff 2‖ ≤ 425/1000 → ‖q.coeff 3‖ ≤ 271/1000 → ‖q.coeff 4‖ ≤ 660/1000 →
      ‖q.coeff 5‖ ∈ Ioc (21/50:ℝ) (853/1000) →
      ∀ w u : ℂ, ‖u‖=1 → criticalValues q ⊆ range (fun t : ℝ => w+u*(t:ℂ)) →
        367/500 < affineLineDeficit q w u)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p = length (model 7) ↔ IsExtremalForm 7 p) := by
  apply septic_comparison_and_equality_of_line _ p hp hd
  intro q hq hdq hc hdiam w u hu hcol
  by_contra! hs
  obtain ⟨h2,h3,h4,h5⟩ := septic_coefficients_of_small_deficit q hq hdq hc w u hu hs
  apply (not_lt_of_ge hs)
  by_cases small : ‖q.coeff 5‖ ≤ 21/50
  · exact septic_affine_deficit_of_moment_bounds q hq hdq hc hdiam w u
      (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol small w u hu
  · exact remaining q hq hdq hc hdiam h2 h3 h4 ⟨lt_of_not_ge small,h5⟩ w u hu hcol
end EHP
