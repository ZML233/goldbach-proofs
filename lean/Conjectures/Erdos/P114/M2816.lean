import Conjectures.Erdos.P114.M2784
import Conjectures.Erdos.P114.M2757
import Conjectures.Erdos.P114.M0462
import Conjectures.Erdos.P114.M0679
import Conjectures.Erdos.P114.M2775
noncomputable section
open Polynomial Complex Finset Metric Set
open EHP.Certificates EHP.Certificates.SmallDegreeStrips
namespace EHP
theorem sextic_affine_deficit_of_coefficient_box
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (hdiam : diam (criticalValues p) = 2) (v a : ℂ) (ha : a ≠ 0)
    (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (hcap : ∀ j, 2 ≤ j → j ≤ 4 → ‖p.coeff j‖ ≤ (box6 j : ℝ))
    (w u : ℂ) (hu : ‖u‖=1) : 73/100 < affineLineDeficit p w u := by
  have h₁ := sextic_linear_lower_of_variance_caps p hp hd hc hdiam v a ha hcol
    (fun i => box6 (i.val+1)) boxVariance6 (fun i hi =>
      hcap _ (by have : i.val ≠ 0 := fun he => hi (Fin.ext he); omega) (by omega))
  obtain ⟨q,hq,hdq,hcq,hnorm,_,_,hline⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  have hqd : q.natDegree = 6 := hdq.trans hd
  have hl : (box6 1 : ℝ) ≤ ‖q.coeff 1‖ := by
    rw [hnorm 1 (by decide)]
    exact h₁.le
  have hfull (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 6) : ‖q.coeff j‖ ≤ (box6 j : ℝ) := by
    by_cases hh : j ≤ 4
    · exact (hnorm j (by omega)).le.trans (hcap _ hj hh)
    · have hc' : q.coeff 5 = 0 := by simpa only [IsCentered,hqd] using hcq
      have hmon : q.coeff 6 = 1 := hqd ▸ hq.coeff_natDegree
      rcases (by omega : j=5 ∨ j=6) with rfl | rfl <;> norm_num [hc',hmon,box6]
  have bound := line_lower_of_coefficient_strip_grid q hq 5 (by decide) hqd hcq
    12 72 128 1189 (by decide) (by decide) (by decide) (box6 1) hl (height6)
    (fun x y hx hy hb z hz h hh hX hS => by
      have test := sliceProductTest_cast 5 box6 _ _ _
        (heightsChecked6 ⟨x,hx⟩ ⟨y,hy⟩ hb)
      push_cast at test
      exact nonsplit_of_sliceProductTest q hq 5 (by decide) hqd z hz h _ _ _ hh _
        hfull hX hS test) areaChecked6
  rw [hline] at bound
  linarith only [bound,Real.pi_gt_d2]
theorem septic_affine_deficit_of_coefficient_box
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 7) (hc : IsCentered p)
    (hdiam : diam (criticalValues p) = 2) (v a : ℂ) (ha : a ≠ 0)
    (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (hcap : ∀ j, 2 ≤ j → j ≤ 5 → ‖p.coeff j‖ ≤ (box7 j : ℝ))
    (w u : ℂ) (hu : ‖u‖=1) : 367/500 < affineLineDeficit p w u := by
  have h₁ := septic_linear_lower_of_variance_caps p hp hd hc hdiam v a ha hcol
    (fun i => box7 (i.val+1)) boxVariance7 (fun i hi =>
      hcap _ (by have : i.val ≠ 0 := fun he => hi (Fin.ext he); omega) (by omega))
  obtain ⟨q,hq,hdq,hcq,hnorm,_,_,hline⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  have hqd : q.natDegree = 7 := hdq.trans hd
  have hl : (box7 1 : ℝ) ≤ ‖q.coeff 1‖ := by
    rw [hnorm 1 (by decide)]
    exact h₁.le
  have hfull (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 7) : ‖q.coeff j‖ ≤ (box7 j : ℝ) := by
    by_cases hh : j ≤ 5
    · exact (hnorm j (by omega)).le.trans (hcap _ hj hh)
    · have hc' : q.coeff 6 = 0 := by simpa only [IsCentered,hqd] using hcq
      have hmon : q.coeff 7 = 1 := hqd ▸ hq.coeff_natDegree
      rcases (by omega : j=6 ∨ j=7) with rfl | rfl <;> norm_num [hc',hmon,box7]
  have bound := line_lower_of_coefficient_strip_grid q hq 6 (by decide) hqd hcq
    16 112 256 3371 (by decide) (by decide) (by decide) (box7 1) hl (height7)
    (fun x y hx hy hb z hz h hh hX hS => by
      have test := sliceProductTest_cast 6 box7 _ _ _
        (heightsChecked7 ⟨x,hx⟩ ⟨y,hy⟩ hb)
      push_cast at test
      exact nonsplit_of_sliceProductTest q hq 6 (by decide) hqd z hz h _ _ _ hh _
        hfull hX hS test) areaChecked7
  rw [hline] at bound
  linarith only [bound,Real.pi_gt_d2]
end EHP
