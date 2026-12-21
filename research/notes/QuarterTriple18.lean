import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QuarterFifth.Triple18

theorem cover {a x y z : ℝ} (ha : 1 < 3*a) (hs : x+y+z ≤ 1) :
    1 ≤ (max (a-x) 0 + max (a-y) 0 + max (a-z) 0)/(3*a-1) := by
  apply (le_div_iff₀ (by linarith : 0 < 3*a-1)).2
  linarith [le_max_left (a-x) (0:ℝ), le_max_left (a-y) (0:ℝ),
    le_max_left (a-z) (0:ℝ)]

theorem modulus {u h : ℝ} (hu : 0.249 ≤ u)
    (hh : h < (0.5-u)/2) : 2*h+u < 0.5 ∧ h < 0.249 := by
  constructor <;> linarith

theorem upper {J : ℝ} (hj : J ≤ 0.41882446) :
    J/(3*0.405-1) < 1.94803 := by
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 3*0.405-1)).2
  linarith

theorem floorRate {a J J₀ d : ℝ} (ha : 1 < 3*a)
    (hj : 0.41882445 ≤ J₀) (hd : 5.83204 ≤ d) (he : d ≤ 5.83205)
    (ht : J₀ + d*(a-0.405) + 16*(a-0.405)^2 ≤ J) :
    1.948 < J/(3*a-1) := by
  apply (lt_div_iff₀ (by linarith : 0 < 3*a-1)).2
  have hsq := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)
  nlinarith [sq_nonneg (32*(a-0.405)+(d-5.844))]

theorem costFloor {rate : ℝ} (h : 1.948 < rate) :
    0.139478 < rate*0.07712 := by linarith

theorem signedGate {M D₂ R P B extra : ℝ}
    (hx : B = R + extra) (hb : B ≤ 1.94803*0.07712)
    (hc : M + D₂ + 0.010755 ≤ P + extra) :
    M + D₂ + (R-P) ≤ 0.139478 := by linarith

#print axioms cover
#print axioms modulus
#print axioms upper
#print axioms floorRate
#print axioms costFloor
#print axioms signedGate
end QuarterFifth.Triple18

namespace QuarterFifth.Triple18

theorem meshCost {h t : ℝ} (hu : t ≤ 0.405)
    (hh : 0.5-t-0.00000002 ≤ 2*h) :
    1 ≤ (1 + 0.000001) * (2*h) / (0.5-t) := by
  apply (le_div_iff₀ (by linarith : 0 < 0.5-t)).2
  linarith

theorem pairedCost {d rate err : ℝ} (hd : d ≤ 1.0011*0.077029430-0.9989*0.03069)
    (hr : 0 ≤ rate) (hu : rate ≤ 1.94803) (he : err ≤ 0.0000005) :
    rate*d+err ≤ 0.090502 := by
  linarith [mul_le_mul_of_nonneg_left hd hr]

theorem pairedGate {M D₂ R P BR BP ER EP : ℝ}
    (hr : BR = R + ER) (hp : BP = P + EP)
    (hb : BR-BP ≤ 0.090502)
    (hc : M + D₂ + EP - ER ≤ 0.048976) :
    M + D₂ + (R-P) ≤ 0.139478 := by linarith

#print axioms meshCost
#print axioms pairedCost
#print axioms pairedGate
end QuarterFifth.Triple18

