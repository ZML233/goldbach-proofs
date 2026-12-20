import Conjectures.Erdos.P114.M0380
import Conjectures.Erdos.P114.M0658
import Conjectures.Erdos.P114.M0147
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Erdos.P114.M0182
section
noncomputable section
open Complex Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
theorem integrated_analytic_energy_growth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (β : ℂ) (hβ : ‖β‖ < r) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖ ^ 2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖ ^ 2) ∂μ) +
      ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r)) *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x,
            ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2) ∂μ) := by
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => H x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (Function.uncurry (fun θ x => H x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  let e := seriesPerturbationFactor (‖β‖ / r)
  have he : 0 ≤ e := seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self (hr.trans hrR)
  have hpoint (x : X) : ENNReal.ofReal (‖H x β‖ ^ 2) ≤
      ENNReal.ofReal (‖H x 0‖ ^ 2) + ENNReal.ofReal e *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2)) := by
    have hb := analytic_square_norm_change_le_mean (H x) r hr
      ((ha x).mono (closedBall_subset_ball hrR)) β hβ
    have hmean := ofReal_circleAverage_norm (fun w => H x w ^ 2) r ((hcont x).pow 2)
    simp only [norm_pow] at hmean
    have hnon : 0 ≤ Real.circleAverage (fun w => ‖H x w‖ ^ 2) 0 r :=
      Real.circleAverage_nonneg_of_nonneg fun w _ => sq_nonneg _
    rw [← hmean, ← ENNReal.ofReal_mul he,
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg he hnon)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [e]
    linarith
  calc
    (∫⁻ x, ENNReal.ofReal (‖H x β‖ ^ 2) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (‖H x 0‖ ^ 2) + ENNReal.ofReal e *
          ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2)) ∂μ :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_add_left (((hm 0 h0).norm.pow_const 2).ennreal_ofReal),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ (by
          exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos))),
        lintegral_lintegral_swap
          ((hjoint.comp measurable_swap).norm.pow_const 2).ennreal_ofReal.aemeasurable]
end EHP
end
end
section
noncomputable section
open Complex Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
theorem integrated_energy_growth_of_uniform_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R r B : ℝ)
    (hr : 0 < r) (hrR : r < R) (_hB : 0 ≤ B)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (hbound : ∀ β ∈ ball (0 : ℂ) R,
      (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤ ENNReal.ofReal B)
    (β : ℂ) (hβ : ‖β‖ < r) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖^2) ∂μ) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖/r)*B) := by
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hmean : (ENNReal.ofReal (2*Real.pi))⁻¹ *
      (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ x, ENNReal.ofReal (‖H x (circleMap 0 r θ)‖^2) ∂μ) ≤
        ENNReal.ofReal B := by
    calc
      _ ≤ (ENNReal.ofReal (2*Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2*Real.pi), ENNReal.ofReal B := by
        gcongr
        exact hbound _ (hcircle _)
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
        rw [mul_left_comm, ENNReal.inv_mul_cancel
          (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top, mul_one]
  have hg := integrated_analytic_energy_growth μ H R r hr hrR ha hm β hβ
  have he : 0 ≤ seriesPerturbationFactor (‖β‖/r) :=
    seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  exact hg.trans (by
    rw [ENNReal.ofReal_mul he]
    gcongr)
theorem integrated_energy_growth_open_disk {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R B : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (hbound : ∀ β ∈ ball (0 : ℂ) R,
      (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤ ENNReal.ofReal B)
    (β : ℂ) (hβ : ‖β‖ < R) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖^2) ∂μ) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖/R)*B) := by
  have hq0 : 0 ≤ ‖β‖/R := div_nonneg (norm_nonneg _) hR.le
  have hq1 : ‖β‖/R < 1 := (div_lt_one hR).mpr hβ
  have hc : ContinuousAt (fun r : ℝ => seriesPerturbationFactor (‖β‖/r)*B) R :=
    ((continuousAt_seriesPerturbationFactor _ hq0 hq1).comp
      (continuousAt_const.div continuousAt_id hR.ne')).mul continuousAt_const
  apply ge_of_tendsto ((tendsto_const_nhds.add (ENNReal.tendsto_ofReal hc.tendsto)).mono_left
    (nhdsWithin_le_nhds : 𝓝[<] R ≤ 𝓝 R))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hR).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hβ).filter_mono nhdsWithin_le_nhds] with r hr hr0 hβr
  exact integrated_energy_growth_of_uniform_bound μ H R r B hr0 hr hB ha hm hbound β hβr
end EHP
end
end
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal
namespace EHP
def radialRootVector (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x R : ℝ)
    (z : ℝ × ZMod m) : ℂ :=
  (Real.sqrt (2*(max z.1 R)^(x-1)/(m : ℝ)) : ℝ) *
    (H ((((c/max z.1 R)^x : ℝ) : ℂ)*ZMod.stdAddChar z.2)-1)
theorem radialRootVector_continuous (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) (ν : ZMod m) :
    Continuous (fun r : ℝ => radialRootVector m H c x R (r,ν)) := by
  have hR : 0 < R := hc.trans hRc
  have hmax (r : ℝ) : 0 < max r R := hR.trans_le (le_max_right r R)
  have hcm : Continuous (fun r : ℝ => max r R) := continuous_id.max continuous_const
  have hdiv : Continuous (fun r : ℝ => c/max r R) :=
    continuous_const.div hcm (fun r => (hmax r).ne')
  have hq : Continuous (fun r : ℝ => (c/max r R)^x) :=
    hdiv.rpow_const (fun r => Or.inl (div_pos hc (hmax r)).ne')
  have hpoint : ∀ r : ℝ, ((((c/max r R)^x : ℝ) : ℂ)*ZMod.stdAddChar ν) ∈ ball (0 : ℂ) 1 := by
    intro r
    have hpos : 0 < c/max r R := div_pos hc (hmax r)
    have hlt : c/max r R < 1 := (div_lt_one (hmax r)).mpr (hRc.trans_le (le_max_right r R))
    simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos x), AddChar.norm_apply, mul_one]
      using Real.rpow_lt_one hpos.le hlt hx
  have hval : Continuous (fun r : ℝ => H ((((c/max r R)^x : ℝ) : ℂ)*ZMod.stdAddChar ν)) :=
    hHa.continuousOn.comp_continuous ((Complex.continuous_ofReal.comp hq).mul continuous_const) hpoint
  have hweight : Continuous (fun r : ℝ => Real.sqrt (2*(max r R)^(x-1)/(m : ℝ))) :=
    ((continuous_const.mul (hcm.rpow_const (fun r => Or.inl (hmax r).ne'))).div_const _).sqrt
  exact (Complex.continuous_ofReal.comp hweight).mul (hval.sub continuous_const)
theorem measurable_finite_second_variable {X ι Y : Type*}
    [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [AddCommMonoid Y] [MeasurableSpace Y] [MeasurableAdd₂ Y]
    (f : X × ι → Y) (hf : ∀ i, Measurable (fun x => f (x,i))) : Measurable f := by
  classical
  have he : f = fun z => ∑ i : ι, if z.2 = i then f (z.1,i) else 0 := by
    funext z
    simp
  rw [he]
  exact Finset.measurable_sum _ (fun i _ =>
    ((hf i).comp measurable_fst).piecewise
      (measurable_snd (measurableSet_singleton i)) measurable_const)
theorem radialRootVector_measurable (m : ℕ) [NeZero m]
    [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)]
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) :
    Measurable (radialRootVector m H c x R) := by
  apply measurable_finite_second_variable
  intro ν
  exact (radialRootVector_continuous m H hHa c x R hc hx hRc ν).measurable
theorem radialRootVector_norm_sq (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (c x R r : ℝ) (hR : 0 < R) (hr : R ≤ r) (ν : ZMod m) :
    ‖radialRootVector m H c x R (r,ν)‖^2 =
      (2*r^(x-1)/(m : ℝ)) * ‖H ((((c/r)^x : ℝ) : ℂ)*ZMod.stdAddChar ν)-1‖^2 := by
  have hr0 : 0 < r := hR.trans_le hr
  unfold radialRootVector
  rw [max_eq_left hr, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
theorem radialRootVector_integral (m : ℕ) [NeZero m]
    [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)]
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R)
    (hi : IntegrableOn (radialRootEnergy m H c x) (Ioi R)) :
    (∫⁻ z, ENNReal.ofReal (‖radialRootVector m H c x R z‖^2)
      ∂((volume.restrict (Ioi R)).prod Measure.count)) =
        ENNReal.ofReal (∫ r in Ioi R, radialRootEnergy m H c x r) := by
  have hm := radialRootVector_measurable m H hHa c x R hc hx hRc
  have hR : 0 < R := hc.trans hRc
  rw [lintegral_prod _ ((hm.norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  simp only [lintegral_count, tsum_fintype]
  rw [ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialRootEnergy_nonneg m H c x r (hR.trans hr).le)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  congr 1
  simp only [radialRootVector_norm_sq m H c x R r hR hr.le]
  unfold radialRootEnergy
  rw [← Finset.mul_sum]
  ring
end EHP
end
end
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal
namespace EHP
theorem seriesPerturbationFactor_le_two_div (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    seriesPerturbationFactor q ≤ 2*q/(1-q) := by
  have hden : 0 < 1-q := sub_pos.mpr hq1
  have hden2 : 0 < 1-q^2 := by nlinarith
  have hs : 1-q ≤ Real.sqrt (1-q^2) := (Real.le_sqrt hden.le hden2.le).mpr (by nlinarith)
  have hfirst : q/Real.sqrt (1-q^2) ≤ q/(1-q) :=
    div_le_div_of_nonneg_left hq0 hden hs
  have hsecond : (q/Real.sqrt (1-q^2))^2 ≤ q/(1-q) := by
    rw [div_pow, Real.sq_sqrt hden2.le, div_le_div_iff₀ hden2 hden]
    nlinarith
  unfold seriesPerturbationFactor
  calc
    _ ≤ q/(1-q)+q/(1-q) := add_le_add hfirst hsecond
    _ = _ := by ring
theorem radialRootVector_analytic_in_parameter (m : ℕ) [NeZero m]
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (c x R : ℝ)
    (hc : 0 < c) (hx : 0 < x) (hRc : c < R)
    (ha : ∀ t ∈ ball (0 : ℂ) 1, AnalyticOnNhd ℂ (fun β => H β t) U)
    (z : ℝ × ZMod m) :
    AnalyticOnNhd ℂ (fun β => radialRootVector m (H β) c x R z) U := by
  have hR : 0 < R := hc.trans hRc
  have hm : 0 < max z.1 R := hR.trans_le (le_max_right _ _)
  have hq : 0 < c/max z.1 R := div_pos hc hm
  have hqt : c/max z.1 R < 1 := (div_lt_one hm).mpr (hRc.trans_le (le_max_right _ _))
  have ht : ((((c/max z.1 R)^x : ℝ) : ℂ)*ZMod.stdAddChar z.2) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hq x), AddChar.norm_apply, mul_one] using
      Real.rpow_lt_one hq.le hqt hx
  exact analyticOnNhd_const.mul ((ha _ ht).sub analyticOnNhd_const)
theorem radialRootEnergy_variation (m : ℕ) [NeZero m]
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hx : 0 < x) (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (ha : ∀ β ∈ ball (0 : ℂ) b, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hparam : ∀ t ∈ ball (0 : ℂ) 1,
      AnalyticOnNhd ℂ (fun β => H β t) (ball (0 : ℂ) b))
    (h0 : ∀ β ∈ ball (0 : ℂ) b, H β 0 = 1)
    (h1 : ∀ β ∈ ball (0 : ℂ) b, deriv (H β) 0 = 0)
    (hu : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ,
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2) ≤ E)
    (β : ℂ) (hβ : ‖β‖ < b) :
    (∫ r in Ioi R, radialRootEnergy m (H β) c x r) -
      (∫ r in Ioi R, radialRootEnergy m (H 0) c x r) ≤
        2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4)))*‖β‖/(b-‖β‖) := by
  let : MeasurableSpace (ZMod m) := ⊤
  let : MeasurableSingletonClass (ZMod m) := ⟨fun _ => trivial⟩
  let μ : Measure (ℝ × ZMod m) := (volume.restrict (Ioi R)).prod Measure.count
  let V : (ℝ × ZMod m) → ℂ → ℂ := fun z t => radialRootVector m (H t) c x R z
  let B : ℝ := 2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))
  have hb0 : (0 : ℂ) ∈ ball 0 b := mem_ball_self hb
  have hβb : β ∈ ball (0 : ℂ) b := by simpa only [mem_ball, dist_zero_right] using hβ
  have hR : 0 < R := hc.trans hRc
  have hE0 : 0 ≤ E := (tsum_nonneg (fun _ => sq_nonneg _)).trans (hE 0 hb0)
  have hden : 0 < 1-(c/R)^4 := sub_pos.mpr
    (pow_lt_one₀ (div_pos hc hR).le ((div_lt_one hR).mpr hRc) (by norm_num))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    radialRootEnergy_integral_bound m (H t) (ha t ht) (h0 t ht) (h1 t ht)
      c x R E hc hx hmx hRc (hu t ht) (hE t ht)
  have hvec (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫⁻ z, ENNReal.ofReal (‖V z t‖^2) ∂μ) =
        ENNReal.ofReal (∫ r in Ioi R, radialRootEnergy m (H t) c x r) :=
    radialRootVector_integral m (H t) (ha t ht) c x R hc hx hRc (he t ht).1
  have hbound (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫⁻ z, ENNReal.ofReal (‖V z t‖^2) ∂μ) ≤ ENNReal.ofReal B := by
    rw [hvec t ht]
    exact ENNReal.ofReal_le_ofReal (he t ht).2
  have hg := integrated_energy_growth_open_disk μ V b B hb hB
    (fun z => radialRootVector_analytic_in_parameter m H _ c x R hc hx hRc hparam z)
    (fun t ht => radialRootVector_measurable m (H t) (ha t ht) c x R hc hx hRc)
    hbound β hβ
  rw [hvec β hβb, hvec 0 hb0] at hg
  have hnon (t : ℂ) : 0 ≤ ∫ r in Ioi R, radialRootEnergy m (H t) c x r := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialRootEnergy_nonneg m (H t) c x r (hR.trans hr).le
  have heps : 0 ≤ seriesPerturbationFactor (‖β‖/b)*B :=
    mul_nonneg (seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hb.le)) hB
  have hgR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hg
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hnon β), ENNReal.toReal_ofReal (hnon 0),
    ENNReal.toReal_ofReal heps] at hgR
  have hfac := seriesPerturbationFactor_le_two_div (‖β‖/b)
    (div_nonneg (norm_nonneg _) hb.le) ((div_lt_one hb).mpr hβ)
  calc
    _ ≤ seriesPerturbationFactor (‖β‖/b)*B := by linarith
    _ ≤ (2*(‖β‖/b)/(1-‖β‖/b))*B := mul_le_mul_of_nonneg_right hfac hB
    _ = _ := by change _ = 2*B*‖β‖/(b-‖β‖); field_simp
end EHP
end
end
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
theorem radialRootExcess_variation (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2) (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (ha : ∀ β ∈ ball (0 : ℂ) b, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hparam : ∀ t ∈ ball (0 : ℂ) 1,
      AnalyticOnNhd ℂ (fun β => H β t) (ball (0 : ℂ) b))
    (hcoef : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (ball (0 : ℂ) b))
    (h0 : ∀ β ∈ ball (0 : ℂ) b, H β 0 = 1)
    (h1 : ∀ β ∈ ball (0 : ℂ) b, deriv (H β) 0 = 0)
    (hu : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ,
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2) ≤ E)
    (β : ℂ) (hβ : ‖β‖ < b) :
    (∫ r in Ioi R, radialRootExcess m (H β) c x r) -
      (∫ r in Ioi R, radialRootExcess m (H 0) c x r) ≤
        (4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
          2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))))*‖β‖/(b-‖β‖) := by
  have hβb : β ∈ ball (0 : ℂ) b := by simpa only [mem_ball, dist_zero_right] using hβ
  have hb0 : (0 : ℂ) ∈ ball 0 b := mem_ball_self hb
  have hlin := exteriorLinearTail_variation m hm H b c x R E hb hc hRc hx2 hcoef hu hE β hβ
  have hquad := radialRootEnergy_variation m H b c x R E hb hc hx hmx hRc
    ha hparam h0 h1 hu hE β hβ
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    (radialRootExcess_integral m hm (H t) (ha t ht) (h0 t ht) (h1 t ht)
      c x R E hc hx hx2 hmx hRc (hu t ht) (hE t ht)).2
  rw [he β hβb, he 0 hb0]
  have hre : (exteriorLinearTail m (H β) c x R).re -
      (exteriorLinearTail m (H 0) c x R).re ≤
        ‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ := by
    simpa only [sub_re] using Complex.re_le_norm
      (exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R)
  calc
    _ ≤ 4*‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ +
        ((∫ r in Ioi R, radialRootEnergy m (H β) c x r) -
          ∫ r in Ioi R, radialRootEnergy m (H 0) c x r) := by linarith
    _ ≤ 4*((Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4)))*‖β‖/(b-‖β‖)) +
        2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4)))*‖β‖/(b-‖β‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num)) hquad
    _ = _ := by ring
end EHP
end
end
