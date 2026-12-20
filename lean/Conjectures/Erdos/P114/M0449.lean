import Conjectures.Erdos.P114.M0432
import Conjectures.Erdos.P114.M0270
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def curvedInverseDensity (p : ℂ[X]) (τ θ ε r : ℝ) : ℝ :=
  (inverseSpeed p ((r : ℂ)*Complex.exp
    (((θ+ε*Real.arcsin (τ*r) : ℝ) : ℂ)*I))).toReal /
      Real.sqrt (1-(τ*r)^2)
theorem analytic_exterior_weight_summable (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (s x : ℝ) (hs : 1 < s) (hx : 0 < x) :
    Summable (fun j : ℕ => ‖iteratedDeriv j H 0/(j.factorial : ℂ)‖*s^(-(j : ℝ)*x)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hq0 : 0 < s^(-x) := Real.rpow_pos_of_pos hs0 _
  have hq : s^(-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hs (neg_neg_of_pos hx)
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have hh := (analytic_taylor_hasSum_on_disk H r (hq0.trans hqr)
    (hH.mono (closedBall_subset_ball hr)) ((s^(-x) : ℝ) : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hqr)).summable.norm
  have he (j : ℕ) : (s^(-x))^j = s^(-(j : ℝ)*x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    congr 1
    ring
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hq0, he, mul_comm] using hh
theorem exterior_curved_integral_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ θ ε s : ℝ) (hτ : 0 < τ) (hs : 1 < s) (hst : s < 1/τ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    IntegrableOn (curvedInverseDensity p τ θ ε) (Ioo s (1/τ)) ∧
      HasSum (fun jk => ∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε jk r)
        ((∫ r in Ioo s (1/τ), curvedInverseDensity p τ θ ε r : ℝ) : ℂ) := by
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn)
  have hmf : Measurable (fun r => ((curvedInverseDensity p τ θ ε r : ℝ) : ℂ)) := by
    have hmi : Measurable (fun r : ℝ => inverseSpeed p ((r : ℂ)*Complex.exp
        (((θ+ε*Real.arcsin (τ*r) : ℝ) : ℂ)*I))) :=
      (inverseSpeed_measurable p hn).comp (by fun_prop)
    unfold curvedInverseDensity
    exact Complex.continuous_ofReal.measurable.comp (hmi.ennreal_toReal.div (by fun_prop))
  have hseries (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :
      HasSum (fun jk => curvedPairTerm p.natDegree a x τ θ ε jk r)
        ((curvedInverseDensity p τ θ ε r : ℝ) : ℂ) := by
    have hh := (exterior_inverse_speed_pair_hasSum p hp hn hcv g H hg0 hga hg hHa hH
      r (θ+ε*Real.arcsin (τ*r)) (hs.trans hr.1)).div_const
      (Real.sqrt (1-(τ*r)^2) : ℂ)
    simpa only [curvedPairTerm, inversePairTerm, ite_div, zero_div,
      curvedInverseDensity, Complex.ofReal_div, a, x] using hh
  obtain ⟨hi, hh⟩ := curved_pair_series_integral p.natDegree a x τ θ ε s hx hτ
    (zero_lt_one.trans hs) hst (analytic_exterior_weight_summable H hHa s x hs hx)
    (fun r => ((curvedInverseDensity p τ θ ε r : ℝ) : ℂ))
    hmf.aestronglyMeasurable hseries
  refine ⟨?_, ?_⟩
  · simpa using hi.re
  · simpa only [integral_complex_ofReal, a, x] using hh
theorem curvedInverseDensity_nonneg (p : ℂ[X]) (τ θ ε r : ℝ) :
    0 ≤ curvedInverseDensity p τ θ ε r := by unfold curvedInverseDensity; positivity
theorem exterior_curved_ray_length_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk => ∫ r in Ioo (curvedRayStart τ R) (1/τ),
        curvedPairTerm p.natDegree a x τ 0 1 jk r)
      (((μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) ''
        (Complex.ofReal '' Ioi R)))).toReal : ℝ) : ℂ) := by
  dsimp only
  let s := curvedRayStart τ R
  have hst := (curvedRayStart_mem τ R hτ hR).2
  obtain ⟨hi, hsum⟩ := exterior_curved_integral_hasSum p hp hn hcv g H hg0 hga hg hHa hH
    τ 0 1 s hτ hs hst
  have hpoint (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :
      ENNReal.ofReal (curvedInverseDensity p τ 0 1 r) =
        ENNReal.ofReal (1/Real.sqrt (1-(τ*r)^2))*inverseSpeed p (curvedTargetArm τ r) := by
    have hr0 : 0 < r := zero_lt_one.trans (hs.trans hr.1)
    have htr : |τ*r| ≤ 1 := by
      rw [abs_of_pos (mul_pos hτ hr0)]
      nlinarith [(lt_div_iff₀ hτ).mp hr.2]
    have hfinite : inverseSpeed p (curvedTargetArm τ r) ≠ ⊤ := by
      rw [curvedTargetArm_eq_polar τ r htr,
        exterior_inverse_speed_polar p hp hn hcv g H hg0 hga hg hH r _ (hs.trans hr.1)]
      exact ENNReal.ofReal_ne_top
    unfold curvedInverseDensity
    rw [one_mul, zero_add, ← curvedTargetArm_eq_polar τ r htr]
    rw [div_eq_mul_inv, mul_comm, ← one_div, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hfinite]
  have he : μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R))) =
      ENNReal.ofReal (∫ r in Ioo s (1/τ), curvedInverseDensity p τ 0 1 r) := by
    rw [inverse_mobius_ray_radial_length p hn τ R hτ hR,
      ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (curvedInverseDensity_nonneg p τ 0 1))]
    exact setLIntegral_congr_fun measurableSet_Ioo (fun r hr => (hpoint r hr).symm)
  rw [he, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
    (fun r _ => curvedInverseDensity_nonneg p τ 0 1 r))]
  exact hsum
end EHP
