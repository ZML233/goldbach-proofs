import Conjectures.Erdos.P114.M2731
import Conjectures.Erdos.P114.M4232
import Conjectures.Erdos.P114.M2732
import Conjectures.Erdos.P114.M2835
import Conjectures.Erdos.P114.M2834
section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates
namespace EHP
def septicCriticalCaps (v t : ℚ) : ℕ→ℚ
  | 1 => v
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => t
  | _ => 0
theorem critical_pair_forces_linear (v t : ℚ) (hv : 0≤v) (ht : 0≤t)
    (cert : CriticalPair.Covered 7 (septicCriticalCaps v t) (1999/1000) CriticalPair.root)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (diameter : diam (criticalValues p)=2)
    (a₂ : ‖p.coeff 2‖≤425/1000) (a₃ : ‖p.coeff 3‖≤271/1000)
    (a₄ : ‖p.coeff 4‖≤660/1000) (a₅ : ‖p.coeff 5‖≤(t:ℝ)) :
    (v:ℝ)<‖p.coeff 1‖ := by
  by_contra! a₁
  have zero : p.coeff 6=0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have nonneg (j : ℕ) : 0≤septicCriticalCaps v t j := by
    unfold septicCriticalCaps
    split <;> first | assumption | norm_num
  have cap (j : ℕ) (hj : 0<j) (hk : j<7) : ‖p.coeff j‖≤(septicCriticalCaps v t j:ℝ) := by
    interval_cases j
    · exact a₁
    · simpa [septicCriticalCaps] using a₂
    · simpa [septicCriticalCaps] using a₃
    · simpa [septicCriticalCaps] using a₄
    · exact a₅
    · simp [septicCriticalCaps,zero]
  have h := CriticalPair.diameter_of_cover nonneg cert p hp (by decide) hd cap (by norm_num)
  rw [diameter] at h
  norm_num at h
theorem septic_linear_gt_two_fifths (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7)
    (hc : IsCentered p) (diameter : diam (criticalValues p)=2)
    (a₂ : ‖p.coeff 2‖≤425/1000) (a₃ : ‖p.coeff 3‖≤271/1000)
    (a₄ : ‖p.coeff 4‖≤660/1000) (a₅ : ‖p.coeff 5‖≤853/1000) : 2/5<‖p.coeff 1‖ := by
  have C : CriticalPair.Covered 7 (septicCriticalCaps (400/1000) (853/1000))
      (1999/1000) CriticalPair.root := Certificates.SepticCriticalPairs.Full.disk
  have lower := critical_pair_forces_linear _ _ (by norm_num) (by norm_num) C p hp hd hc
    diameter a₂ a₃ a₄ (by simpa using a₅)
  norm_num at lower ⊢
  exact lower
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates
namespace EHP
theorem septic_linear_gt_fortyseven_hundredths (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7)
    (hc : IsCentered p) (diameter : diam (criticalValues p)=2)
    (a₂ : ‖p.coeff 2‖≤425/1000) (a₃ : ‖p.coeff 3‖≤271/1000)
    (a₄ : ‖p.coeff 4‖≤660/1000) (a₅ : ‖p.coeff 5‖≤755/1000) : 47/100<‖p.coeff 1‖ := by
  have C : CriticalPair.Covered 7 (septicCriticalCaps (470/1000) (755/1000))
      (1999/1000) CriticalPair.root := Certificates.SepticCriticalPairs.SmallTop.disk
  have lower := critical_pair_forces_linear _ _ (by norm_num) (by norm_num) C p hp hd hc
    diameter a₂ a₃ a₄ (by simpa using a₅)
  norm_num at lower ⊢
  exact lower
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates.FineStrip EHP.Certificates.SepticFineStrips
namespace EHP
private theorem fine_septic_caps (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 7)
    (hc : IsCentered p) (caps : ℕ → ℚ)
    (c₂ : caps 2 = 425/1000) (c₃ : caps 3 = 271/1000) (c₄ : caps 4 = 660/1000)
    (c₆ : caps 6 = 0) (c₇ : caps 7 = 1)
    (a₂ : ‖p.coeff 2‖ ≤ 425/1000) (a₃ : ‖p.coeff 3‖ ≤ 271/1000)
    (a₄ : ‖p.coeff 4‖ ≤ 660/1000) (a₅ : ‖p.coeff 5‖ ≤ (caps 5 : ℝ)) :
    ∀ j, 1 < j → j ≤ 6+1 → ‖p.coeff j‖ ≤ (caps j : ℝ) := by
  have zero : p.coeff 6 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have one : p.coeff 7 = 1 := by simpa only [hd] using hp.coeff_natDegree
  intro j hj hk
  interval_cases j
  · simpa [c₂] using a₂
  · simpa [c₃] using a₃
  · simpa [c₄] using a₄
  · exact a₅
  · simp [zero,c₆]
  · simp [one,c₇]
theorem septic_comparison_of_fine_strips
    (smallHeights : ∀ s, SmallTop.grid.valid 6 1 SmallTop.caps SmallTop.linear SmallTop.top
      s (SmallTop.table.height s))
    (smallCover : SmallTop.Box 0 293 0 1024)
    (largeHeights : ∀ s, LargeTop.grid.valid 6 1 LargeTop.caps LargeTop.linear LargeTop.top
      s (LargeTop.table.height s))
    (largeCover : LargeTop.Box 0 586 0 2048)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 7) :
    length p ≤ length (model 7) ∧ (length p = length (model 7) ↔ IsExtremalForm 7 p) := by
  apply septic_comparison_and_equality_of_remaining_paired_range _ p hp hd
  intro q hq dq hc diam h₂ h₃ h₄ h₅ w u hu _
  by_cases small : ‖q.coeff 5‖ ≤ 755/1000
  · have lower := septic_linear_gt_fortyseven_hundredths q hq dq hc diam h₂ h₃ h₄ small
    have lin : (SmallTop.linear : ℝ) ≤ ‖q.coeff 1‖ := by
      norm_num [SmallTop.linear] at lower ⊢
      exact lower.le
    have cap := fine_septic_caps q hq dq hc SmallTop.caps rfl rfl rfl rfl (by norm_num [SmallTop.caps])
      h₂ h₃ h₄ (by simpa [SmallTop.caps] using small)
    have top : (SmallTop.top : ℝ) ≤ ‖q.coeff 5‖ := by
      norm_num [SmallTop.top]
      linarith only [h₅.1]
    have area := affine_deficit_of_fine_strip_cover SmallTop.grid (by decide) (by decide)
      (by decide) (by decide) 6 1 (by decide) (by decide) SmallTop.caps SmallTop.linear
      SmallTop.top (by norm_num [SmallTop.top]) SmallTop.table.height smallHeights
      SmallTop.units 293 (by decide) smallCover q hq dq hc cap lin top w u hu
    refine lt_of_lt_of_le ?_ area
    change 367/500 < Real.pi/1024*(244989/1024)
    linarith only [Real.pi_gt_d6]
  · have lower := septic_linear_gt_two_fifths q hq dq hc diam h₂ h₃ h₄ h₅.2
    have lin : (LargeTop.linear : ℝ) ≤ ‖q.coeff 1‖ := by
      norm_num [LargeTop.linear] at lower ⊢
      exact lower.le
    have cap := fine_septic_caps q hq dq hc LargeTop.caps rfl rfl rfl rfl (by norm_num [LargeTop.caps])
      h₂ h₃ h₄ (by simpa [LargeTop.caps] using h₅.2)
    have top : (LargeTop.top : ℝ) ≤ ‖q.coeff 5‖ := by
      simpa [LargeTop.top] using (lt_of_not_ge small).le
    have area := affine_deficit_of_fine_strip_cover LargeTop.grid (by decide) (by decide)
      (by decide) (by decide) 6 1 (by decide) (by decide) LargeTop.caps LargeTop.linear
      LargeTop.top (by norm_num [LargeTop.top]) LargeTop.table.height largeHeights
      LargeTop.units 586 (by decide) largeCover q hq dq hc cap lin top w u hu
    refine lt_of_lt_of_le ?_ area
    change 367/500 < Real.pi/2048*(489978/1024)
    linarith only [Real.pi_gt_d6]
end EHP
end
end
