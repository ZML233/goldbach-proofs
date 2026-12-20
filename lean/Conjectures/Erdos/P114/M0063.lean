import Conjectures.Erdos.P114.M0010
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def pochhammerCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)
theorem pochhammerCoefficient_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    0 < pochhammerCoefficient a k :=
  div_pos (ascPochhammer_pos k a ha) (by positivity)
def hypergeometricSquareSeries (a u : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient a k ^ 2 * u ^ k)
theorem lintegral_beta_kernel (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (s - 1) * (1 - x) ^ (t - 1))) =
      ENNReal.ofReal (realBetaIntegral s t) := by
  rw [realBetaIntegral, intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal (realBetaIntegral_convergent s t hs ht).1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
theorem euler_integrand_series (a u t : ℝ) (ha : 0 < a)
    (hu : 0 ≤ u) (hu1 : u < 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) =
      ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient a k * u ^ k *
        (t ^ (a + k - 1) * (1 - t) ^ (-a))) := by
  have hut : |u * t| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hu ht.1.le)]
    exact (mul_le_of_le_one_right hu ht.2).trans_lt hu1
  have H := (hasSum_pochhammer_rpow a (u * t) hut).mul_left
    (t ^ (a - 1) * (1 - t) ^ (-a))
  have he (k : ℕ) : t ^ (a - 1) * (1 - t) ^ (-a) *
      ((ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * (u * t) ^ k) =
      pochhammerCoefficient a k * u ^ k * (t ^ (a + k - 1) * (1 - t) ^ (-a)) := by
    rw [show a + (k : ℝ) - 1 = (a - 1) + k by ring,
      Real.rpow_add ht.1, Real.rpow_natCast, mul_pow]
    dsimp only [pochhammerCoefficient]
    ring
  have H' : HasSum (fun k : ℕ => pochhammerCoefficient a k * u ^ k *
        (t ^ (a + k - 1) * (1 - t) ^ (-a)))
      (t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) := by
    simpa only [he, mul_one_div] using H
  rw [← H'.tsum_eq]
  apply ENNReal.ofReal_tsum_of_nonneg _ H'.summable
  intro k
  exact mul_nonneg (mul_nonneg (pochhammerCoefficient_pos a ha k).le (pow_nonneg hu k))
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
theorem hypergeometricSquareSeries_euler (a u : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    (∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a)) =
      ENNReal.ofReal (realBetaIntegral a (1 - a)) * hypergeometricSquareSeries a u := by
  have hbeta : 0 < realBetaIntegral a (1 - a) := realBetaIntegral_pos a (1 - a) ha (by linarith)
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) 1,
        ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient a k * u ^ k *
          (t ^ (a + k - 1) * (1 - t) ^ (-a))) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      exact fun t ht => euler_integrand_series a u t ha hu hu1 ht
    _ = ∑' k : ℕ, ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (pochhammerCoefficient a k * u ^ k *
          (t ^ (a + k - 1) * (1 - t) ^ (-a))) := by
      apply lintegral_tsum
      intro k
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient a k * u ^ k *
          (t ^ (a + k - 1) * (1 - t) ^ (-a)))) := by fun_prop
      exact hm.aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal (realBetaIntegral a (1 - a)) *
        ENNReal.ofReal (pochhammerCoefficient a k ^ 2 * u ^ k) := by
      apply tsum_congr
      intro k
      have hc : 0 ≤ pochhammerCoefficient a k * u ^ k :=
        mul_nonneg (pochhammerCoefficient_pos a ha k).le (pow_nonneg hu k)
      simp_rw [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have Hb := lintegral_beta_kernel (a + k) (1 - a) (by positivity) (by linarith)
      rw [show 1 - a - 1 = -a by ring] at Hb
      rw [Hb, realBetaIntegral_unit_sum_moment a ha ha1 k]
      change ENNReal.ofReal (pochhammerCoefficient a k * u ^ k) *
        ENNReal.ofReal (pochhammerCoefficient a k * realBetaIntegral a (1 - a)) = _
      rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hbeta.le]
      congr 1
      ring
    _ = _ := ENNReal.tsum_mul_left
end EHP
