import Conjectures.Erdos.P114.M0406
import Conjectures.Erdos.P114.M0630
noncomputable section
open Polynomial Complex Set Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
def twoRayRelativeDensity (p : ℂ[X]) (r : ℝ) : ℝ :=
  (inverseSpeed p (r : ℂ) + inverseSpeed p (-(r : ℂ))).toReal -
    2*r^((p.natDegree : ℝ)⁻¹-1)
theorem twoRayRelativeDensity_eq (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero (2*p.natDegree)]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (hp : p.Monic) (r : ℝ) (hr : 1 < r) :
    twoRayRelativeDensity p r =
      radialRootExcess (2*p.natDegree) H 1 (p.natDegree : ℝ)⁻¹ r := by
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  have hnR : 0 < (p.natDegree : ℝ) := by exact_mod_cast hn
  have hx : 0 < x := inv_pos.mpr hnR
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs : 1 < r^x := Real.one_lt_rpow hr hx
  have hxn : x*(p.natDegree : ℝ) = 1 := inv_mul_cancel₀ hnR.ne'
  have hsn : (r^x)^p.natDegree = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, hxn, Real.rpow_one]
  have hsm : (r^x)^(p.natDegree-1) = r^(1-x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
      Nat.cast_sub (by omega : 1 ≤ p.natDegree), Nat.cast_one]
    congr 1
    nlinarith [hxn]
  have hsi : (((r^x : ℝ) : ℂ))⁻¹ = (((1/r)^x : ℝ) : ℂ) := by
    rw [Real.div_rpow zero_le_one hr0.le, Real.one_rpow]
    simp only [one_div, Complex.ofReal_inv]
  have Hspeed := exterior_two_ray_speed p hn hcv g H hg0 hga hg hH hp (r^x) hs
  rw [← Complex.ofReal_pow, hsn, hsi, hsm] at Hspeed
  let S : ℝ := ∑ ν : ZMod (2*p.natDegree),
    ‖H ((((1/r)^x : ℝ) : ℂ)*ZMod.stdAddChar ν)‖^2
  have hSn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hfrac : S/((p.natDegree : ℝ)*r^(1-x)) =
      2*r^(x-1)*(S/(2*(p.natDegree : ℝ))) := by
    rw [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg hr0.le, neg_sub]
    field_simp
  change inverseSpeed p (r : ℂ) + inverseSpeed p (-(r : ℂ)) =
    ENNReal.ofReal (S/((p.natDegree : ℝ)*r^(1-x))) at Hspeed
  unfold twoRayRelativeDensity
  rw [Hspeed, ENNReal.toReal_ofReal (div_nonneg hSn (by positivity)), hfrac]
  unfold radialRootExcess
  change 2*r^(x-1)*(S/(2*(p.natDegree : ℝ)))-2*r^(x-1) = _
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  change _ = 2*r^(x-1)*(S/(2*(p.natDegree : ℝ))-1)
  ring
theorem exterior_straight_tail_integral (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero (2*p.natDegree)]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (R : ℝ) (hR : 1 < R) :
    IntegrableOn (twoRayRelativeDensity p) (Ioi R) ∧
      (∫ r in Ioi R, twoRayRelativeDensity p r) =
        4*(exteriorLinearTail (2*p.natDegree) H 1 (p.natDegree : ℝ)⁻¹ R).re +
          ∫ r in Ioi R, radialRootEnergy (2*p.natDegree) H 1 (p.natDegree : ℝ)⁻¹ r := by
  obtain ⟨hs, henergy⟩ := exterior_coefficient_square_sum_bound p hp hn hcv g H
    hg0 hga hg hH0 hH1 hHa hH
  have ht : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖^2) :=
    (summable_nat_add_iff 2).mpr hs
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  have hn0 : 0 < (p.natDegree : ℝ) := by linarith
  have hx2 : (p.natDegree : ℝ)⁻¹ < 2 := by
    have hh : (p.natDegree : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hn0).mpr (by linarith)
    linarith
  have hmx : (2*p.natDegree : ℕ)*(p.natDegree : ℝ)⁻¹ = 2 := by push_cast; field_simp
  obtain ⟨hi, he⟩ := radialRootExcess_integral (2*p.natDegree) (by omega) H hHa hH0 hH1
    1 (p.natDegree : ℝ)⁻¹ R (mobiusUniversalBound p.natDegree/(2*Real.pi)-1)
    zero_lt_one (inv_pos.mpr hn0) hx2 hmx hR ht henergy
  have heq : twoRayRelativeDensity p =ᵐ[volume.restrict (Ioi R)]
      radialRootExcess (2*p.natDegree) H 1 (p.natDegree : ℝ)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact twoRayRelativeDensity_eq p (by omega) hcv g H hg0 hga hg hH hp r (hR.trans hr)
  exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans he⟩
end EHP
