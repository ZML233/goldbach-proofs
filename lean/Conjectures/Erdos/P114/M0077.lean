import Conjectures.Erdos.P114.M0030
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace EHP
def curvedRayStart (τ R : ℝ) : ℝ := R/Real.sqrt (1+(τ*R)^2)
theorem curvedRayStart_bounds (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R)
    (hsmall : τ*R ≤ 1/2) :
    0 < curvedRayStart τ R ∧ curvedRayStart τ R ≤ R ∧ R < 1/τ ∧
      R-curvedRayStart τ R ≤ τ*(curvedRayStart τ R)^2 := by
  let g : ℝ := Real.sqrt (1+(τ*R)^2)
  have hg : 0 < g := Real.sqrt_pos.mpr (by positivity)
  have hg2 : g^2 = 1+(τ*R)^2 := Real.sq_sqrt (by positivity)
  have hg1 : 1 ≤ g := by nlinarith
  have hs : 0 < curvedRayStart τ R := div_pos hR hg
  have hsR : curvedRayStart τ R ≤ R := by
    exact div_le_self hR.le hg1
  have hRT : R < 1/τ := (lt_div_iff₀ hτ).mpr (by nlinarith)
  refine ⟨hs, hsR, hRT, ?_⟩
  have hy : 0 ≤ τ*R := by positivity
  have hgg : g^2-g ≤ τ*R := by nlinarith [sq_nonneg (τ*R)]
  change R-R/g ≤ τ*(R/g)^2
  calc
    R-R/g = R*(g^2-g)/g^2 := by field_simp
    _ ≤ R*(τ*R)/g^2 := by gcongr
    _ = _ := by ring
theorem curvedRay_endpoint_integral_bound (τ R v : ℝ)
    (hτ : 0 < τ) (hR : 0 < R) (hv : 1 < v) (hsmall : τ*R ≤ 1/2) :
    let s := curvedRayStart τ R
    IntervalIntegrable (fun r : ℝ => r^(-1-v)) volume s R ∧
      (∫ r in s..R, r^(-1-v)) ≤ τ*s^(1-v) := by
  dsimp only
  let s := curvedRayStart τ R
  obtain ⟨hs, hsR, _, hgap⟩ := curvedRayStart_bounds τ R hτ hR hsmall
  have hcont : ContinuousOn (fun r : ℝ => r^(-1-v)) (uIcc s R) := by
    rw [uIcc_of_le hsR]
    intro r hr
    exact (Real.continuousAt_rpow_const r (-1-v) (Or.inl (hs.trans_le hr.1).ne')).continuousWithinAt
  have hi := hcont.intervalIntegrable (μ := volume)
  refine ⟨hi, ?_⟩
  have hh := intervalIntegral.integral_mono_on hsR hi intervalIntegrable_const
    (fun r hr => Real.rpow_le_rpow_of_nonpos hs hr.1 (by linarith : -1-v ≤ 0))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  have hp : s^2*s^(-1-v) = s^(1-v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    congr 1
    norm_num
    ring
  calc
    _ ≤ (R-s)*s^(-1-v) := hh
    _ ≤ (τ*s^2)*s^(-1-v) := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hs.le _)
    _ = _ := by rw [mul_assoc, hp]
theorem curvedRay_infinite_tail_bound (τ s v : ℝ)
    (hτ : 0 < τ) (hs : 0 < s) (hv : 1 < v) (hst : s ≤ 1/τ) :
    IntegrableOn (fun r : ℝ => r^(-1-v)) (Ioi (1/τ)) ∧
      (∫ r in Ioi (1/τ), r^(-1-v)) ≤ τ*s^(1-v)/v := by
  have hT : 0 < 1/τ := one_div_pos.mpr hτ
  have he : -1-v < -1 := by linarith
  refine ⟨integrableOn_Ioi_rpow_of_lt he hT, ?_⟩
  rw [integral_Ioi_rpow_of_lt he hT, show -1-v+1 = -v by ring]
  have hp : (1/τ)^(-v) = τ*(1/τ)^(1-v) := by
    rw [show 1-v = 1+(-v) by ring, Real.rpow_add hT, Real.rpow_one]
    field_simp
  rw [hp]
  have hh := Real.rpow_le_rpow_of_nonpos hs hst (by linarith : 1-v ≤ 0)
  have hpos : 0 < v := by linarith
  calc
    -(τ*(1/τ)^(1-v))/(-v) = τ*(1/τ)^(1-v)/v := by ring
    _ ≤ _ := by gcongr
end EHP
