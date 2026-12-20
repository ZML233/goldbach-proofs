import Conjectures.Erdos.P114.M2816
import Conjectures.Erdos.P114.M0704
import Conjectures.Erdos.P114.M2749
import Conjectures.Erdos.P114.M4091
noncomputable section
open Polynomial Metric Set
open EHP.Certificates EHP.Certificates.SmallRadialDescent EHP.Certificates.SmallDegreeStrips
namespace EHP
private theorem sextic_box_of_small_upper_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=6) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hs : affineLineDeficit p w u ≤ 73/100) (h₄ : ‖p.coeff 4‖ ≤ 1/4) (h₃ : ‖p.coeff 3‖ ≤ 1/4) :
    ∀ j, 2 ≤ j → j ≤ 4 → ‖p.coeff j‖ ≤ (box6 j:ℝ) := by
  have hcenter : p.coeff 5 = 0 := by simpa only [IsCentered,hd] using hc
  have init : CoefficientsWithin p 6 seeds6 := by
    intro j hj hj'
    have hsiz : seeds6.size=4 := by decide
    rw [hsiz] at hj'
    interval_cases j <;> norm_num [descentEntry,seeds6,hcenter] at * <;> assumption
  have hs' : affineLineDeficit p w u ≤ ((73/100:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hs
  have stage2 : CoefficientsWithin p 6 bounds6_2 := step6_2.propagate_radial 6 seeds6 (73/100) (by norm_num)
    contour6_2 checked6_2 p hp hd hc w u hu hs' init
  have roundDown : ∀ i : Fin 3, descentEntry bounds6_2 (6-(i.val+2)) ≤ box6 (i.val+2) := by
    decide +kernel
  have hsize : bounds6_2.size=5 := by decide
  intro j hj hj'
  have h := stage2 (6-j) (by omega) (by rw [hsize]; omega)
  rw [show 6-(6-j)=j by omega] at h
  have he := roundDown ⟨j-2,by omega⟩
  simp only [Nat.sub_add_cancel hj] at he
  exact h.trans (Rat.cast_le.mpr he)
theorem sextic_affine_deficit_of_small_upper_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=6) (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a ≠ 0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (h₄ : ‖p.coeff 4‖ ≤ 1/4) (h₃ : ‖p.coeff 3‖ ≤ 1/4) (w u : ℂ) (hu : ‖u‖=1) :
    73/100 < affineLineDeficit p w u := by
  by_contra! hs
  have caps := sextic_box_of_small_upper_coefficients p hp hd hc w u hu hs h₄ h₃
  exact (not_lt_of_ge hs) (sextic_affine_deficit_of_coefficient_box p hp hd hc hdiam
    v a ha hcol caps w u hu)
private theorem septic_box_of_small_upper_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=7) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hs : affineLineDeficit p w u ≤ 367/500) (h₅ : ‖p.coeff 5‖ ≤ 3/10) :
    ∀ j, 2 ≤ j → j ≤ 5 → ‖p.coeff j‖ ≤ (box7 j:ℝ) := by
  have hcenter : p.coeff 6 = 0 := by simpa only [IsCentered,hd] using hc
  have init : CoefficientsWithin p 7 seeds7 := by
    intro j hj hj'
    have hsiz : seeds7.size=3 := by decide
    rw [hsiz] at hj'
    interval_cases j <;> norm_num [descentEntry,seeds7,hcenter] at *; assumption
  have hs' : affineLineDeficit p w u ≤ ((367/500:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hs
  have stage4 := step7_4.propagate_radial 7 seeds7 (367/500) (by norm_num)
    contour7_4 checked7_4 p hp hd hc w u hu hs' init
  have stage3 := step7_3.propagate_radial 7 bounds7_4 (367/500) (by norm_num)
    contour7_3 checked7_3 p hp hd hc w u hu hs' stage4
  have stage2 : CoefficientsWithin p 7 bounds7_2 := step7_2.propagate_radial 7 bounds7_3 (367/500) (by norm_num)
    contour7_2 checked7_2 p hp hd hc w u hu hs' stage3
  have roundDown : ∀ i : Fin 4, descentEntry bounds7_2 (7-(i.val+2)) ≤ box7 (i.val+2) := by
    decide +kernel
  have hsize : bounds7_2.size=6 := by decide
  intro j hj hj'
  have h := stage2 (7-j) (by omega) (by rw [hsize]; omega)
  rw [show 7-(7-j)=j by omega] at h
  have he := roundDown ⟨j-2,by omega⟩
  simp only [Nat.sub_add_cancel hj] at he
  exact h.trans (Rat.cast_le.mpr he)
theorem septic_affine_deficit_of_small_upper_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=7) (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a ≠ 0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (h₅ : ‖p.coeff 5‖ ≤ 3/10) (w u : ℂ) (hu : ‖u‖=1) :
    367/500 < affineLineDeficit p w u := by
  by_contra! hs
  have caps := septic_box_of_small_upper_coefficients p hp hd hc w u hu hs h₅
  exact (not_lt_of_ge hs) (septic_affine_deficit_of_coefficient_box p hp hd hc hdiam
    v a ha hcol caps w u hu)
theorem sextic_line_bound_of_remaining_coefficients
    (remaining : ∀ p : ℂ[X], p.Monic → p.natDegree=6 → IsCentered p →
      diam (criticalValues p)=2 → (1/4 < ‖p.coeff 4‖ ∨ 1/4 < ‖p.coeff 3‖) →
      ∀ w u : ℂ, ‖u‖=1 → criticalValues p ⊆ range (fun t : ℝ => w+u*(t:ℂ)) →
      73/100 < affineLineDeficit p w u) : CollinearLineBound 6 (73/100) := by
  intro p hp hd hc hdiam w u hu hcol
  by_cases h₄ : ‖p.coeff 4‖ ≤ 1/4
  · by_cases h₃ : ‖p.coeff 3‖ ≤ 1/4
    · exact sextic_affine_deficit_of_small_upper_coefficients p hp hd hc hdiam w u
        (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol h₄ h₃ w u hu
    · exact remaining p hp hd hc hdiam (Or.inr (lt_of_not_ge h₃)) w u hu hcol
  · exact remaining p hp hd hc hdiam (Or.inl (lt_of_not_ge h₄)) w u hu hcol
theorem septic_comparison_and_equality_of_remaining_coefficients
    (remaining : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q →
      diam (criticalValues q)=2 → 3/10 < ‖q.coeff 5‖ →
      ∀ w u : ℂ, ‖u‖=1 → criticalValues q ⊆ range (fun t : ℝ => w+u*(t:ℂ)) →
      367/500 < affineLineDeficit q w u)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p = length (model 7) ↔ IsExtremalForm 7 p) := by
  apply septic_comparison_and_equality_of_line _ p hp hd
  intro q hq hdq hc hdiam w u hu hcol
  by_cases h₅ : ‖q.coeff 5‖ ≤ 3/10
  · exact septic_affine_deficit_of_small_upper_coefficients q hq hdq hc hdiam w u
      (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol h₅ w u hu
  · exact remaining q hq hdq hc hdiam (lt_of_not_ge h₅) w u hu hcol
end EHP
