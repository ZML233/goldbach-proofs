import Conjectures.Erdos.P114.M0432
import Conjectures.Erdos.P114.M0449
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def straightPairTerm (n : ℕ) (a : ℕ → ℂ) (x θ : ℝ)
    (jk : ℕ × ℕ) (r : ℝ) : ℂ :=
  if jk = (0,0) then 0 else
    if (jk.1 : ZMod n) = (jk.2 : ZMod n) then inversePairTerm a x r θ jk else 0
theorem nonzero_congruent_pair_sum_ge_two (n : ℕ) (hn : 2 ≤ n) (jk : ℕ × ℕ)
    (hjk : jk ≠ (0,0)) (hc : (jk.1 : ZMod n) = (jk.2 : ZMod n)) :
    2 ≤ jk.1+jk.2 := by
  have he := (ZMod.natCast_eq_natCast_iff' jk.1 jk.2 n).mp hc
  by_contra h
  have hj : jk.1 < n := by omega
  have hk : jk.2 < n := by omega
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at he
  apply hjk
  apply Prod.ext <;> dsimp only <;> omega
theorem straightPairTerm_bound (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℂ)
    (x θ s r : ℝ) (hx : 0 < x) (hs : 0 < s) (hr : s ≤ r) (jk : ℕ × ℕ) :
    ‖straightPairTerm n a x θ jk r‖ ≤
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))*
        (s^(2*x)*r^(-1-x)) := by
  have hr0 : 0 < r := hs.trans_le hr
  unfold straightPairTerm
  split_ifs with hzero hc
  · rw [norm_zero]; positivity
  · have hsum : (2 : ℝ) ≤ (jk.1 : ℝ)+(jk.2 : ℝ) := by
      exact_mod_cast nonzero_congruent_pair_sum_ge_two n hn jk hzero hc
    have hp : r^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) ≤ s^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) :=
      Real.rpow_le_rpow_of_nonpos hs hr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)
    have he : r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x) =
        r^(-1-x)*r^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      ring
    have hf : s^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) =
        s^(2*x)*s^(-(jk.1 : ℝ)*x)*s^(-(jk.2 : ℝ)*x) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
      ring
    rw [inversePairTerm_norm a x r θ hr0 jk]
    calc
      _ = (‖a jk.1‖*‖a jk.2‖)*(r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x)) := by ring
      _ = (‖a jk.1‖*‖a jk.2‖)*r^(-1-x)*r^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) := by rw [he]; ring
      _ ≤ (‖a jk.1‖*‖a jk.2‖)*r^(-1-x)*s^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) := by gcongr
      _ = _ := by rw [hf]; ring
  · rw [norm_zero]; positivity
theorem straightPairTerm_measurable (n : ℕ) (a : ℕ → ℂ) (x θ : ℝ)
    (jk : ℕ × ℕ) : Measurable (straightPairTerm n a x θ jk) := by
  unfold straightPairTerm
  split_ifs
  · exact measurable_const
  · unfold inversePairTerm
    fun_prop
  · exact measurable_const
def straightInverseRelativeDensity (p : ℂ[X]) (θ r : ℝ) : ℝ :=
  (inverseSpeed p ((r : ℂ)*Complex.exp ((θ : ℂ)*I))).toReal -
    r^((p.natDegree : ℝ)⁻¹-1)
theorem exterior_straight_pair_integral_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (θ s : ℝ) (hs : 1 < s) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    IntegrableOn (straightInverseRelativeDensity p θ) (Ioi s) ∧
      HasSum (fun jk => ∫ r in Ioi s, straightPairTerm p.natDegree a x θ jk r)
        ((∫ r in Ioi s, straightInverseRelativeDensity p θ r : ℝ) : ℂ) := by
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have hn0 : 0 < p.natDegree := by omega
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn0)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ha := analytic_exterior_weight_summable H hHa s x hs hx
  have hprod : Summable (fun jk : ℕ × ℕ =>
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))) :=
    ha.mul_of_nonneg ha (fun j => by positivity) (fun j => by positivity)
  have hmi := ((inverseSpeed_measurable p hn0).comp
    (show Measurable (fun r : ℝ => (r : ℂ)*Complex.exp ((θ : ℂ)*I)) by fun_prop)).ennreal_toReal
  have hmf : Measurable (fun r => ((straightInverseRelativeDensity p θ r : ℝ) : ℂ)) := by
    exact Complex.continuous_ofReal.measurable.comp (hmi.sub (by fun_prop))
  have hsum (r : ℝ) (hr : r ∈ Ioi s) :
      HasSum (fun jk => straightPairTerm p.natDegree a x θ jk r)
        ((straightInverseRelativeDensity p θ r : ℝ) : ℂ) := by
    have hh := hasSum_ite_sub_hasSum
      (exterior_inverse_speed_pair_hasSum p hp hn0 hcv g H hg0 hga hg hHa hH r θ (hs.trans hr)) (0,0)
    have hpow : -1-((0 : ℝ)-1)*(p.natDegree : ℝ)⁻¹ = (p.natDegree : ℝ)⁻¹-1 := by ring
    simpa only [straightPairTerm, inversePairTerm, straightInverseRelativeDensity,
      iteratedDeriv_zero, hH0, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
      div_one, map_one, mul_one, one_mul, zero_add, sub_self, neg_zero, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, ite_true, hpow, Complex.ofReal_sub, a, x] using hh
  have hiB : IntegrableOn (fun r : ℝ => s^(2*x)*r^(-1-x)) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1-x < -1) hs0).const_mul _
  obtain ⟨hi, hiS⟩ := separated_series_integral (volume.restrict (Ioi s))
    (fun jk r => straightPairTerm p.natDegree a x θ jk r)
    (fun r => ((straightInverseRelativeDensity p θ r : ℝ) : ℂ))
    (fun jk : ℕ × ℕ => (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x)))
    (fun r => s^(2*x)*r^(-1-x)) hprod hiB
    (fun jk => (straightPairTerm_measurable p.natDegree a x θ jk).aestronglyMeasurable)
    hmf.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact fun jk => straightPairTerm_bound p.natDegree hn a x θ s r hx hs0 hr.le jk)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hsum r hr)
  refine ⟨?_, ?_⟩
  · change Integrable (straightInverseRelativeDensity p θ) (volume.restrict (Ioi s))
    simpa using hi.re
  · simpa only [integral_complex_ofReal, a, x] using hiS
end EHP
