import Conjectures.Erdos.P114.M0704
import Conjectures.Erdos.P114.M2599
import Conjectures.Erdos.P114.M2744
import Conjectures.Erdos.P114.M2636
import Conjectures.Erdos.P114.M2604
import Conjectures.Erdos.P114.M2602
import Conjectures.Erdos.P114.M2697
import Conjectures.Erdos.P114.M2739
import Conjectures.Erdos.P114.M2837
import Conjectures.Erdos.P114.M2836
import Conjectures.Erdos.P114.M4288
import Conjectures.Erdos.P114.M4309
section
noncomputable section
open Polynomial Metric
open EHP.Certificates EHP.Certificates.SexticSmallThird
namespace EHP
private theorem sextic_quadratic_of_radial_step (old : Array ℕ) (s : ConditionalDescentStep)
    (r : RadialSamplingRow) (hcheck : s.radialCheck 6 old (73/100) r)
    (size : old.size = 4) (size' : 4 < s.after.size) (b : ℚ)
    (upper : descentEntry s.after 4 ≤ b)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (fourth : ‖p.coeff 4‖ ≤ (descentEntry old 2 : ℝ))
    (third : ‖p.coeff 3‖ ≤ (descentEntry old 3 : ℝ))
    (w u : ℂ) (hu : ‖u‖ = 1) (small : affineLineDeficit p w u ≤ 73/100) :
    ‖p.coeff 2‖ ≤ (b:ℝ) := by
  have center : p.coeff 5 = 0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have inputs : CoefficientsWithin p 6 old := by
    intro j hj stop
    rw [size] at stop
    interval_cases j
    · simp only [Nat.reduceSub,center,norm_zero]
      unfold descentEntry
      positivity
    · exact fourth
    · exact third
  have outputs := s.propagate_radial 6 old (73/100) (by norm_num) r hcheck p hp hd hc w u hu
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using small) inputs
  exact (outputs 4 (by decide) size').trans (by exact_mod_cast upper)
theorem sextic_quadratic_of_small_fourth_and_third
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (fourth : ‖p.coeff 4‖ ≤ 3/5) (third : ‖p.coeff 3‖ ≤ 3/5)
    (w u : ℂ) (hu : ‖u‖ = 1) (small : affineLineDeficit p w u ≤ 73/100) :
    ‖p.coeff 2‖ ≤ 709/1000 := by
  have h := sextic_quadratic_of_radial_step _ _ _ SmallFourth.checked6_2 (by decide) (by decide)
    (709/1000) (by decide +kernel) p hp hd hc
    (by norm_num [descentEntry,SmallFourth.seeds6] at *; assumption)
    (by norm_num [descentEntry,SmallFourth.seeds6] at *; assumption) w u hu small
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h
theorem sextic_quadratic_of_middle_fourth_and_small_third
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (fourth : ‖p.coeff 4‖ ≤ 3/4) (third : ‖p.coeff 3‖ ≤ 3/5)
    (w u : ℂ) (hu : ‖u‖ = 1) (small : affineLineDeficit p w u ≤ 73/100) :
    ‖p.coeff 2‖ ≤ 786/1000 := by
  have h := sextic_quadratic_of_radial_step _ _ _ MiddleFourth.checked6_2 (by decide) (by decide)
    (786/1000) (by decide +kernel) p hp hd hc
    (by norm_num [descentEntry,MiddleFourth.seeds6] at *; assumption)
    (by norm_num [descentEntry,MiddleFourth.seeds6] at *; assumption) w u hu small
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h
theorem sextic_linear_of_critical_pair_cover (M : ℕ → ℚ) (pos : ∀ j, 0 ≤ M j)
    (tree : CriticalPair.Covered 6 M (1999/1000) CriticalPair.root)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (diameter : diam (criticalValues p) = 2)
    (quadratic : ‖p.coeff 2‖ ≤ (M 2 : ℝ)) (third : ‖p.coeff 3‖ ≤ (M 3 : ℝ))
    (fourth : ‖p.coeff 4‖ ≤ (M 4 : ℝ)) : (M 1 : ℝ) < ‖p.coeff 1‖ := by
  by_contra! linear
  have center : p.coeff 5 = 0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have caps (j : ℕ) (hj : 0 < j) (hlt : j < 6) : ‖p.coeff j‖ ≤ (M j : ℝ) := by
    interval_cases j
    · exact linear
    · exact quadratic
    · exact third
    · exact fourth
    · rw [center,norm_zero]
      exact_mod_cast pos 5
  have bound := CriticalPair.diameter_of_cover pos tree p hp (by decide) hd caps (by norm_num)
  rw [diameter] at bound
  norm_num at bound
end EHP
end
end
section
noncomputable section
open Polynomial Metric
open EHP.Certificates.SexticSmallThird
namespace EHP
theorem sextic_linear_of_small_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 6) (hc : IsCentered p) (diameter : diam (criticalValues p) = 2)
    (quadratic : ‖p.coeff 2‖ ≤ 715/1000) (cubic : ‖p.coeff 3‖ ≤ 3/5)
    (quartic : ‖p.coeff 4‖ ≤ 3/5) : 670/1000 < ‖p.coeff 1‖ := by
  have nonnegative (j : ℕ) : 0 ≤ SmallFourth.caps j := by
    unfold SmallFourth.caps
    split <;> norm_num
  have lower := sextic_linear_of_critical_pair_cover _ nonnegative SmallFourth.disk p hp hd hc
    diameter (by norm_num [SmallFourth.caps]; linarith only [quadratic])
    (by norm_num [SmallFourth.caps]; linarith only [cubic])
    (by norm_num [SmallFourth.caps]; linarith only [quartic])
  norm_num [SmallFourth.caps] at lower ⊢
  exact lower
theorem sextic_linear_of_middle_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 6) (hc : IsCentered p) (diameter : diam (criticalValues p) = 2)
    (quadratic : ‖p.coeff 2‖ ≤ 786/1000) (cubic : ‖p.coeff 3‖ ≤ 3/5)
    (quartic : ‖p.coeff 4‖ ≤ 3/4) : 575/1000 < ‖p.coeff 1‖ := by
  have nonnegative (j : ℕ) : 0 ≤ MiddleFourthSharp.caps j := by
    unfold MiddleFourthSharp.caps
    split <;> norm_num
  have lower := sextic_linear_of_critical_pair_cover _ nonnegative MiddleFourthSharp.disk p hp hd hc
    diameter (by norm_num [MiddleFourthSharp.caps]; linarith only [quadratic])
    (by norm_num [MiddleFourthSharp.caps]; linarith only [cubic])
    (by norm_num [MiddleFourthSharp.caps]; linarith only [quartic])
  norm_num [MiddleFourthSharp.caps] at lower ⊢
  exact lower
end EHP
end
end
section
noncomputable section
open Polynomial Metric
open EHP.Certificates EHP.Certificates.FineStrip EHP.Certificates.SexticLinearStrips
namespace EHP
private theorem sextic_strip_caps (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6)
    (hc : IsCentered p) (caps : ℕ → ℚ)
    (a₂ : ‖p.coeff 2‖ ≤ (caps 2 : ℝ)) (a₃ : ‖p.coeff 3‖ ≤ (caps 3 : ℝ))
    (a₄ : ‖p.coeff 4‖ ≤ (caps 4 : ℝ)) (c₅ : caps 5 = 0) (c₆ : caps 6 = 1) :
    ∀ j, 1 < j → j ≤ 5+1 → ‖p.coeff j‖ ≤ (caps j : ℝ) := by
  have h₅ : p.coeff 5 = 0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have h₆ : p.coeff 6 = 1 := by simpa only [hd] using hp.coeff_natDegree
  intro j hj hk
  interval_cases j
  · exact a₂
  · exact a₃
  · exact a₄
  · simp [h₅,c₅]
  · simp [h₆,c₆]
theorem sextic_low_third_of_strip_covers
    (heights₁ : ∀ s, SmallFourth.grid.valid 5 1 SmallFourth.caps SmallFourth.linear SmallFourth.top
      s (SmallFourth.table.height s))
    (tree₁ : SmallFourth.Box 0 256 0 768)
    (heights₂ : ∀ s, MiddleFourth.grid.valid 5 1 MiddleFourth.caps MiddleFourth.linear MiddleFourth.top
      s (MiddleFourth.table.height s))
    (tree₂ : MiddleFourth.Box 0 256 0 768)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (diameter : diam (criticalValues p) = 2)
    (fourth : ‖p.coeff 4‖ ≤ 3/4) (third : ‖p.coeff 3‖ ≤ 3/5)
    (w u : ℂ) (hu : ‖u‖ = 1) : 73/100 < affineLineDeficit p w u := by
  by_contra! small
  by_cases lowerFourth : ‖p.coeff 4‖ ≤ 3/5
  · have quad := sextic_quadratic_of_small_fourth_and_third p hp hd hc lowerFourth third w u hu small
    have lower := sextic_linear_of_small_coefficients p hp hd hc diameter
      (by linarith only [quad]) third lowerFourth
    have lin : (SmallFourth.linear : ℝ) ≤ ‖p.coeff 1‖ := by
      norm_num [SmallFourth.linear] at lower ⊢
      exact lower.le
    have cap := sextic_strip_caps p hp hd hc SmallFourth.caps
      (by norm_num [SmallFourth.caps]; linarith only [quad])
      (by norm_num [SmallFourth.caps]; linarith only [third])
      (by norm_num [SmallFourth.caps]; linarith only [lowerFourth])
      rfl (by norm_num [SmallFourth.caps])
    have area := affine_deficit_of_fine_strip_cover SmallFourth.grid (by decide) (by decide)
      (by decide) (by decide) 5 1 (by decide) (by decide) SmallFourth.caps SmallFourth.linear
      SmallFourth.top (by norm_num [SmallFourth.top]) SmallFourth.table.height heights₁
      SmallFourth.units 256 (by decide) tree₁ p hp hd hc cap lin (by simp [SmallFourth.top]) w u hu
    change Real.pi/768*(91371/512) ≤ _ at area
    linarith only [small,area,Real.pi_gt_d6]
  · have quad := sextic_quadratic_of_middle_fourth_and_small_third p hp hd hc fourth third w u hu small
    have lower := sextic_linear_of_middle_coefficients p hp hd hc diameter quad third fourth
    have lin : (MiddleFourth.linear : ℝ) ≤ ‖p.coeff 1‖ := by
      norm_num [MiddleFourth.linear] at lower ⊢
      exact lower.le
    have cap := sextic_strip_caps p hp hd hc MiddleFourth.caps
      (by norm_num [MiddleFourth.caps]; linarith only [quad])
      (by norm_num [MiddleFourth.caps]; linarith only [third])
      (by norm_num [MiddleFourth.caps]; linarith only [fourth])
      rfl (by norm_num [MiddleFourth.caps])
    have bot : (MiddleFourth.top : ℝ) ≤ ‖p.coeff 4‖ := by
      norm_num [MiddleFourth.top]; linarith only [lt_of_not_ge lowerFourth]
    have area := affine_deficit_of_fine_strip_cover MiddleFourth.grid (by decide) (by decide)
      (by decide) (by decide) 5 1 (by decide) (by decide) MiddleFourth.caps MiddleFourth.linear
      MiddleFourth.top (by norm_num [MiddleFourth.top]) MiddleFourth.table.height heights₂
      MiddleFourth.units 256 (by decide) tree₂ p hp hd hc cap lin bot w u hu
    change Real.pi/768*(182741/1024) ≤ _ at area
    linarith only [small,area,Real.pi_gt_d6]
end EHP
end
end
section
noncomputable section
open Polynomial Metric
namespace EHP
theorem sextic_affine_deficit_of_small_third
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (diameter : diam (criticalValues p) = 2)
    (fourth : ‖p.coeff 4‖ ≤ 3/4) (third : ‖p.coeff 3‖ ≤ 3/5)
    (w u : ℂ) (hu : ‖u‖ = 1) : 73/100 < affineLineDeficit p w u :=
  sextic_low_third_of_strip_covers
    Certificates.SexticLinearStrips.SmallFourth.heights Certificates.SexticLinearStrips.SmallFourth.cover
    Certificates.SexticLinearStrips.MiddleFourth.heights Certificates.SexticLinearStrips.MiddleFourth.cover
    p hp hd hc diameter fourth third w u hu
end EHP
end
end
