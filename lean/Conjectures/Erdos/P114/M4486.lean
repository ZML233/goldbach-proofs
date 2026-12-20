import Conjectures.Erdos.P114.M0537
import Conjectures.Erdos.P114.M0392
noncomputable section
open Complex Polynomial Metric Set Finset
open scoped Topology InnerProductSpace BigOperators
namespace EHP
open Certificates.ExteriorTrace
private theorem octic_remainder_majorant (t y z u v : ℝ) (ht : 0≤t)
    (he : t^2+2*y^2+3*z^2+4*u^2+5*v^2 ≤ 1) :
    5*t*v/4+2*y*u+9*z^2/8+15*t^2*z/16+5*t*y^2/4+11*t^4/128 ≤ 53/100 := by
  have ht1 : t≤1 := by
    nlinarith only [he,sq_nonneg y,sq_nonneg z,sq_nonneg u,sq_nonneg v,sq_nonneg (t-1)]
  let m : ℝ := 3/8+5*t/12
  let k : ℝ := 8/3-80*t/57
  have hm : 0<m := by dsimp [m]; linarith only [ht]
  have hp := mul_nonneg ht (sub_nonneg.mpr ht1)
  have hd : 0≤8*m^2-5*m*t-1 := by dsimp [m]; nlinarith only [hp,ht1]
  have hk : 0≤m*k-1 := by dsimp [m,k]; nlinarith only [hp]
  have hyu : 2*y*u+5*t*y^2/4 ≤ 2*m*y^2+4*m*u^2 := by
    apply (mul_le_mul_iff_right₀ (show 0<4*m by positivity)).mp
    nlinarith only [sq_nonneg (4*m*u-y),mul_nonneg hd (sq_nonneg y)]
  have htv : 5*t*v/4 ≤ 5*m*v^2+5*t^2*k/64 := by
    apply (mul_le_mul_iff_right₀ (show 0<64*m by positivity)).mp
    nlinarith only [sq_nonneg (8*m*v-t),mul_nonneg (sq_nonneg t) hk]
  have hz : 9*z^2/8+15*t^2*z/16 ≤ 3*m*z^2+45*t^3/256 := by
    dsimp only [m]
    nlinarith only [mul_nonneg ht (sq_nonneg (z-3*t/8))]
  have hsum := mul_le_mul_of_nonneg_left he hm.le
  have hmajor : 5*t*v/4+2*y*u+9*z^2/8+15*t^2*z/16+5*t*y^2/4+11*t^4/128 ≤
      m*(1-t^2)+5*t^2*k/64+45*t^3/256+11*t^4/128 := by
    linarith only [hyu,htv,hz,hsum]
  have hquart := mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)
  have hpoly : m*(1-t^2)+5*t^2*k/64+45*t^3/256+11*t^4/128 ≤
      3/8+5*t/12-t^2/6-t^3/4 := by
    dsimp only [m,k]
    nlinarith only [hquart,pow_nonneg ht 3]
  have hmax := mul_nonneg (sq_nonneg (t-5/9)) (show 0≤t/4+4/9 by positivity)
  exact hmajor.trans (hpoly.trans (by nlinarith only [hmax]))
theorem octic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 5, (j+1:ℝ)*‖g (j+2)‖^2 ≤ 1) :
    ‖laurentRemainder8 g‖ ≤ 53/100 := by
  have hadd {a b : ℂ} {A : ℝ} (ha : ‖a‖≤A) : ‖a+b‖≤A+‖b‖ :=
    (norm_add_le _ _).trans (add_le_add ha le_rfl)
  have h : ‖laurentRemainder8 g‖ ≤ ‖5*g 2*g 6/4‖+‖2*g 3*g 5‖+‖9*(g 4)^2/8‖+
      ‖15*(g 2)^2*g 4/16‖+‖5*g 2*(g 3)^2/4‖+‖11*(g 2)^4/128‖ :=
    hadd (hadd (hadd (hadd (norm_add_le _ _))))
  have e : ‖g 2‖^2+2*‖g 3‖^2+3*‖g 4‖^2+4*‖g 5‖^2+5*‖g 6‖^2 ≤ 1 := by
    norm_num [sum_range_succ] at he
    linarith only [he]
  apply h.trans
  simpa [norm_mul,norm_div,norm_pow] using
    octic_remainder_majorant ‖g 2‖ ‖g 3‖ ‖g 4‖ ‖g 5‖ ‖g 6‖ (norm_nonneg _) e
theorem octic_normalized_exterior_projection (q : ℂ[X]) (hq : q.Monic)
    (hd : q.natDegree=8) (hc : IsCentered q) (u : ℂ) (hu : ‖u‖=1)
    (hcv : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖≤1)
    (hproj : ∀ ζ, IsCriticalPoint q ζ → 0≤⟪q.eval ζ,u⟫_ℝ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    -(53/100) ≤ ⟪iteratedDeriv 8 H 0/((8:ℕ).factorial:ℂ),u⟫_ℝ := by
  obtain ⟨g0,g1,u0,hsqrt,he⟩ := exterior_inverse_jet_equations q 8 hq hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ,S,hζ,hs,hmean⟩ := exists_critical_value_first_moment q 8 (by decide) hq hd
  have hc7 : q.coeff 7=0 := by simpa [IsCentered,hd] using hc
  have hh := identity8 q hq hd hc7 _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub,Nat.cast_ofNat] at hmean
  rw [←hmean,laurent_remainder8_of_sqrt _ _ u0 hsqrt] at hh
  let r := laurentRemainder8 (fun j => PowerSeries.coeff j (analyticTaylorSeries g))
  have hr : ‖r‖ ≤ 53/100 := octic_laurent_remainder_bound _
    (polynomial_exterior_area_bound q hq (by omega) hc hcv g hg0 hga hg 5)
  have hcoef : iteratedDeriv 8 H 0/((8:ℕ).factorial:ℂ) =
       (1/16:ℝ) • (∑ i, q.eval (ζ i)) + r := by
    rw [←analyticTaylorSeries_coeff,hh,Complex.real_smul]
    dsimp only [r]; push_cast; ring
  have hm : 0 ≤ ∑ i, ⟪q.eval (ζ i),u⟫_ℝ := sum_nonneg (fun i _ => hproj (ζ i) (hζ i))
  have hn := abs_real_inner_le_norm r u
  rw [hu,mul_one] at hn
  rw [hcoef,inner_add_left,real_inner_smul_left,sum_inner]
  linarith only [hr,(abs_le.mp hn).1,hm]
end EHP
