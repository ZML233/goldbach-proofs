import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace EHP
def curvedRayWeight (τ v r : ℝ) : ℝ :=
  r^(-v) / Real.sqrt (1-(τ*r)^2)
def curvedRayPrimitive (τ v r : ℝ) : ℝ :=
  -r^(1-v)*Real.sqrt (1-(τ*r)^2)
def curvedRayPrimitiveDerivative (τ v r : ℝ) : ℝ :=
  curvedRayWeight τ v r * ((v-1)*(1-(τ*r)^2)+(τ*r)^2)
theorem curvedRayPrimitive_hasDerivAt (τ v r : ℝ)
    (hτ : 0 < τ) (hr : 0 < r) (hrt : r < 1/τ) :
    HasDerivAt (curvedRayPrimitive τ v) (curvedRayPrimitiveDerivative τ v r) r := by
  have htr : 0 ≤ τ*r := by positivity
  have htr1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hrt]
  have hd : 0 < 1-(τ*r)^2 := by nlinarith
  have hs : Real.sqrt (1-(τ*r)^2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hs2 := Real.sq_sqrt hd.le
  have hp : r^(1-v) = r*r^(-v) := by
    rw [show 1-v = 1+(-v) by ring, Real.rpow_add hr, Real.rpow_one]
  have hpower := Real.hasDerivAt_rpow_const (p := 1-v) (Or.inl hr.ne')
  have hroot := ((hasDerivAt_const r (1 : ℝ)).sub
    (((hasDerivAt_id r).const_mul τ).pow 2)).sqrt hd.ne'
  have hh := (hpower.neg).mul hroot
  dsimp only [Pi.sub_apply, Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, id_eq] at hh
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, zero_sub, mul_one] at hh
  convert! hh using 1
  dsimp only [curvedRayPrimitiveDerivative, curvedRayWeight]
  rw [show 1-v-1 = -v by ring, hp]
  simp only [mul_pow] at hs hs2 ⊢
  field_simp [hs]
  rw [hs2]
  ring
theorem curvedRayPrimitive_continuousOn (τ v s : ℝ) (hs : 0 < s) :
    ContinuousOn (curvedRayPrimitive τ v) (Icc s (1/τ)) := by
  intro r hr
  have hp := Real.continuousAt_rpow_const r (1-v) (Or.inl (hs.trans_le hr.1).ne')
  exact (hp.neg.mul (by fun_prop)).continuousWithinAt
theorem curvedRayWeight_nonneg (τ v r : ℝ) (hr : 0 ≤ r) :
    0 ≤ curvedRayWeight τ v r := by
  exact div_nonneg (Real.rpow_nonneg hr _) (Real.sqrt_nonneg _)
theorem curvedRayWeight_derivative_bound (τ v r : ℝ)
    (hτ : 0 < τ) (_hv : 1 < v) (hr : 0 ≤ r) (hrt : r ≤ 1/τ) :
    min (v-1) 1 * curvedRayWeight τ v r ≤ curvedRayPrimitiveDerivative τ v r := by
  have htr : 0 ≤ τ*r := by positivity
  have htr1 : τ*r ≤ 1 := by nlinarith [(le_div_iff₀ hτ).mp hrt]
  have hd : 0 ≤ 1-(τ*r)^2 := by nlinarith
  have hw := curvedRayWeight_nonneg τ v r hr
  unfold curvedRayPrimitiveDerivative
  have hcoeff : min (v-1) 1 ≤ (v-1)*(1-(τ*r)^2)+(τ*r)^2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (v-1) 1) hd
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (v-1) 1) (sq_nonneg (τ*r))
    nlinarith
  nlinarith
theorem curvedRayWeight_integral_bound (τ v s : ℝ)
    (hτ : 0 < τ) (hv : 1 < v) (hs : 0 < s) (hst : s < 1/τ) :
    IntervalIntegrable (curvedRayWeight τ v) volume s (1/τ) ∧
      (∫ r in s..(1/τ), curvedRayWeight τ v r) ≤ s^(1-v)/min (v-1) 1 := by
  let κ : ℝ := min (v-1) 1
  have hκ : 0 < κ := lt_min (sub_pos.mpr hv) zero_lt_one
  have hcont := curvedRayPrimitive_continuousOn τ v s hs
  have hder (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :=
    curvedRayPrimitive_hasDerivAt τ v r hτ (hs.trans hr.1) hr.2
  have hnonneg (r : ℝ) (hr : r ∈ Icc s (1/τ)) :
      0 ≤ curvedRayPrimitiveDerivative τ v r :=
    (mul_nonneg hκ.le (curvedRayWeight_nonneg τ v r (hs.trans_le hr.1).le)).trans
      (curvedRayWeight_derivative_bound τ v r hτ hv (hs.trans_le hr.1).le hr.2)
  have hiD : IntervalIntegrable (curvedRayPrimitiveDerivative τ v) volume s (1/τ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hder
        (fun r hr => hnonneg r ⟨hr.1.le, hr.2.le⟩))
  have hm : Measurable (curvedRayWeight τ v) := by unfold curvedRayWeight; fun_prop
  have hiW : IntervalIntegrable (curvedRayWeight τ v) volume s (1/τ) := by
    apply (hiD.div_const κ).mono_fun' hm.aestronglyMeasurable
    rw [uIoc_of_le hst.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (curvedRayWeight_nonneg τ v r (hs.trans hr.1).le)]
    exact (le_div_iff₀ hκ).mpr (by
      simpa only [mul_comm] using
        curvedRayWeight_derivative_bound τ v r hτ hv (hs.trans hr.1).le hr.2)
  refine ⟨hiW, ?_⟩
  have hineq := intervalIntegral.integral_mono_on hst.le (hiW.const_mul κ) hiD
    (fun r hr => curvedRayWeight_derivative_bound τ v r hτ hv (hs.trans_le hr.1).le hr.2)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hcont hder hiD] at hineq
  have hend : curvedRayPrimitive τ v (1/τ) = 0 := by
    simp [curvedRayPrimitive, hτ.ne']
  rw [hend, zero_sub] at hineq
  have hroot : Real.sqrt (1-(τ*s)^2) ≤ 1 := by
    exact (Real.sqrt_le_one).mpr (by nlinarith [sq_nonneg (τ*s)])
  have hp : 0 ≤ s^(1-v) := Real.rpow_nonneg hs.le _
  have hlast : -curvedRayPrimitive τ v s ≤ s^(1-v) := by
    unfold curvedRayPrimitive
    nlinarith
  exact (le_div_iff₀ hκ).mpr (by nlinarith)
end EHP
