import Conjectures.Erdos.P114.M0058
import Conjectures.Erdos.P114.M0004
import Conjectures.Erdos.P114.M0351
import Conjectures.Erdos.P114.M0053
import Conjectures.Erdos.P114.M0006
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Erdos.P114.M0241
import Conjectures.Erdos.P114.M0217
import Conjectures.Erdos.P114.M0012
import Mathlib.Analysis.Complex.OperatorNorm
section
noncomputable section
open Complex Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators
namespace EHP
theorem circleAverage_reciprocal (f : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun z : ℂ => f z⁻¹) 0 r = circleAverage f 0 r⁻¹ := by
  conv_lhs => rw [circleAverage_eq_circleAverage_zero_one]
  conv_rhs => rw [circleAverage_eq_circleAverage_zero_one]
  simp only [add_zero,mul_inv_rev,Complex.ofReal_inv]
  simpa only [mul_comm] using
    (circleAverage_zero_one_congr_inv (f:=fun z : ℂ => f ((r:ℂ)⁻¹*z)))
theorem exteriorJacobian_taylor_coeff (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    PowerSeries.coeff k (analyticTaylorSeries (exteriorJacobian g)) =
      (1-(k:ℂ))*PowerSeries.coeff k (analyticTaylorSeries g) := by
  change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t-t*deriv g t))=_
  rw [analyticTaylorSeries_sub g (fun t => t*deriv g t) hg (analyticAt_id.mul hg.deriv),
    map_sub,analyticTaylorSeries_id_mul_deriv g hg]
  ring
theorem exterior_area_circle_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1)) (r : ℝ) (hr : 1<r) (N : ℕ) :
    1+∑ j∈range N, (j+1:ℝ)^2 * ‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2 *
      r⁻¹^(2*(j+2)) ≤ circleAverage (fun z : ℂ => ‖exteriorJacobian g z⁻¹‖^2) 0 r := by
  rw [circleAverage_reciprocal (fun z => ‖exteriorJacobian g z‖^2) r]
  have hr0 := zero_lt_one.trans hr
  have hf := (exteriorJacobian_analytic g hg).mono
    (closedBall_subset_ball ((inv_lt_one₀ hr0).mpr hr))
  have H := analytic_circle_parseval (exteriorJacobian g) _ (inv_pos.mpr hr0) hf
  have h := H.summable.sum_le_tsum (range (2+N)) (fun j _ => by positivity)
  rw [H.tsum_eq,Finset.sum_range_add] at h
  have hag := hg _ (mem_ball_self zero_lt_one)
  have he (j : ℕ) : iteratedDeriv (2+j) (exteriorJacobian g) 0 / ((2+j).factorial:ℂ) =
      -(j+1:ℂ)*PowerSeries.coeff (j+2) (analyticTaylorSeries g) := by
    rw [← analyticTaylorSeries_coeff,exteriorJacobian_taylor_coeff g hag,
      show 2+j=j+2 by omega]
    push_cast; ring
  have hz := (exteriorJacobian_hasDerivAt_zero g hag).deriv
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,iteratedDeriv_zero,
    iteratedDeriv_one,zero_add,add_zero,mul_zero,pow_zero,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,hz,norm_zero,zero_pow (by decide : 2≠0),zero_mul,mul_one] at h
  have e0 : exteriorJacobian g 0=1 := by simp [exteriorJacobian,hg0]
  simp only [e0,norm_one,one_pow] at h
  apply le_of_eq_of_le _ h
  congr 1
  apply sum_congr rfl
  intro j _
  rw [he,norm_mul,norm_neg,mul_pow,show 2+j=j+2 by omega]
  have hj : ‖(j:ℂ)+1‖=(j:ℝ)+1 := by
    have hreal : (j:ℂ)+1=(((j:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [hreal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hj]
theorem integral_exterior_area_mode (j : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, 2*x*(j+1:ℝ)^2 * x⁻¹^(2*(j+2))) =
      (j+1:ℝ)*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1))) := by
  let m : ℤ := -(2*((j:ℤ)+1))-1
  have hm : m≠-1 := by dsimp [m]; omega
  have hzero : (0:ℝ)∉uIcc a b := by rw [uIcc_of_le hab]; exact fun h => (ha.not_ge h.1)
  have he : (∫ x in a..b, 2*x*(j+1:ℝ)^2*x⁻¹^(2*(j+2))) =
      2*(j+1:ℝ)^2*(∫ x in a..b, x^m) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x≠0 := (ha.trans_le hx.1).ne'
    have hz : x*x⁻¹^(2*(j+2))=x^m := by
      calc
        _ = x^(1:ℤ) * x^(-((2*(j+2):ℕ):ℤ)) := by
          rw [zpow_one,zpow_neg,zpow_natCast,inv_pow]
        _ = _ := by rw [←zpow_add₀ hx0]; congr 1
    linear_combination 2*((j:ℝ)+1)^2*hz
  rw [he,integral_zpow (.inr ⟨hm,hzero⟩)]
  have hme : m+1=-((2*(j+1):ℕ):ℤ) := by dsimp [m]; omega
  rw [hme,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,inv_pow,inv_pow]
  dsimp only [m]; push_cast
  field_simp; ring
end EHP
end
end
section
noncomputable section
open Complex Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators
namespace EHP
private theorem integral_exterior_modes_sum (c : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, 2*x*(1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)))) =
      b^2-a^2+∑ j∈range N, (j+1:ℝ)*c j*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1))) := by
  let f (j : ℕ) (x : ℝ) := (2*x*(j+1:ℝ)^2*x⁻¹^(2*(j+2)))*c j
  have hcont (j : ℕ) : ContinuousOn (f j) (Icc a b) := by
    intro x hx
    have hx0 : x≠0 := (ha.trans_le hx.1).ne'
    dsimp only [f]
    fun_prop
  have he : (fun x : ℝ => 2*x*(1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)))) =
      fun x => 2*x+∑ j∈range N, f j x := by
    funext x
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]; ring
  rw [he,intervalIntegral.integral_add
    (f:=(fun x : ℝ => 2*x)) (g:=(fun x : ℝ => ∑ j∈range N, f j x))
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((continuousOn_finsetSum _ (fun j _ => hcont j)).intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable_of_Icc hab)]
  congr 1
  · rw [intervalIntegral.integral_const_mul,integral_id]; ring
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [intervalIntegral.integral_mul_const,integral_exterior_area_mode j a b ha hab]; ring
theorem exterior_annular_area_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hinj : InjOn (inverseFromMultiplier g) {w : ℂ | 1<‖w‖})
    (N : ℕ) (a b : ℝ) (ha : 1<a) (hab : a≤b) :
    Real.pi*(b^2-a^2+∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2*
      (a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1)))) ≤
      (volume (inverseFromMultiplier g '' ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b))).toReal := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  let V := (fun z : ℂ => ‖z‖) ⁻¹' Icc a b
  let d := fun z : ℂ => exteriorJacobian g z⁻¹
  let f := fun z : ℂ => ‖d z‖^2
  let c := fun j : ℕ => ‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2
  let F := V.piecewise f (fun _ => 0)
  have ha0 := zero_lt_one.trans ha
  have hclosed : IsClosed V := isClosed_Icc.preimage continuous_norm
  have hcomp := (isCompact_closedBall (0:ℂ) b).of_isClosed_subset hclosed
    (show V⊆closedBall 0 b from fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hSm : MeasurableSet S := measurableSet_Ioo.preimage continuous_norm.measurable
  have hSV : S ⊆ V := fun _ h => ⟨h.1.le,h.2.le⟩
  have hfc : ContinuousOn f V := by
    intro z hz
    have hzn : 1<‖z‖ := ha.trans_le hz.1
    have hz0 := norm_pos_iff.mp (zero_lt_one.trans hzn)
    have him : z⁻¹∈ball (0:ℂ) 1 := by
      rw [mem_ball,dist_zero_right,norm_inv]; exact (inv_lt_one₀ (zero_lt_one.trans hzn)).mpr hzn
    exact (((exteriorJacobian_analytic g hg _ him).continuousAt.comp
      (continuousAt_inv₀ hz0)).norm.pow 2).continuousWithinAt
  have hFeq : EqOn F f V := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hFc : ContinuousOn F V := hfc.congr hFeq
  have hFm : Measurable F := hfc.measurable_piecewise continuous_const.continuousOn hclosed.measurableSet
  have hFi := hFc.integrableOn_of_subset_isCompact (μ:=volume) hcomp hSm hSV
    ((measure_mono hSV).trans_lt hcomp.measure_lt_top).ne
  have hrad := integral_annulus_circleAverage F hFm a b ha0.le hFi
  have harea : (volume (inverseFromMultiplier g '' S)).toReal=∫ z in S, F z := by
    let D (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (d z)).restrictScalars ℝ
    have hd (z : ℂ) (hz : z∈S) : HasFDerivWithinAt (inverseFromMultiplier g) (D z) S z :=
      ((inverseFromMultiplier_hasDerivAt g hg z (ha.trans hz.1)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hD := integral_image_eq_integral_abs_det_fderiv_smul volume hSm hd
      (hinj.mono (fun z hz => ha.trans hz.1)) (fun _ : ℂ => (1:ℝ))
    simp only [D,complex_real_derivative_det,abs_sq,smul_eq_mul,mul_one,setIntegral_const,Measure.real] at hD
    rw [hD]
    exact setIntegral_congr_fun hSm (fun z hz => (hFeq (hSV hz)).symm)
  have hs : {z : ℂ | ‖z - 0‖ ∈ Icc a b} = V := by
    ext z
    simp [V]
  have hav : ContinuousOn (circleAverage F 0) (Icc a b) :=
    ContinuousOn.circleAverage (hs.symm ▸ hFc) (fun t ht => ha0.le.trans ht.1)
  have hmajor : ContinuousOn (fun x : ℝ => 2*Real.pi*x*circleAverage F 0 x) (Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.mul hav
  have hlower : ContinuousOn (fun x : ℝ => Real.pi*(2*x*(1+
      ∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2))))) (Icc a b) := by
    intro x hx
    have hx0 : x≠0 := (ha0.trans_le hx.1).ne'
    fun_prop
  rw [harea,hrad,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  change Real.pi*(b^2-a^2+∑ j∈range N, (j+1:ℝ)*c j*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1)))) ≤ _
  rw [←integral_exterior_modes_sum c N a b ha0 hab,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hlower.intervalIntegrable_of_Icc hab)
    (hmajor.intervalIntegrable_of_Icc hab)
  intro x hx
  have hx' : 1<x := ha.trans_le hx.1
  have hav' : circleAverage F 0 x=circleAverage f 0 x := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖=x := by simpa only [mem_sphere,dist_zero_right,abs_of_pos (zero_lt_one.trans hx')] using hz
    exact hFeq (by change ‖z‖∈Icc a b; rwa [hz'])
  rw [hav']
  have hmode := exterior_area_circle_lower g hg0 hg x hx' N
  change 1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)) ≤ circleAverage f 0 x at hmode
  have hmul := mul_le_mul_of_nonneg_left hmode
    (show 0≤2*Real.pi*x by positivity)
  linarith only [hmul]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate ENNReal
namespace EHP
def exteriorAreaCorrection (k : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.id - k • Complex.conjLIE.toLinearEquiv.toLinearMap
theorem exteriorAreaCorrection_apply (k z : ℂ) :
    exteriorAreaCorrection k z = z - k * conj z := rfl
theorem exteriorAreaCorrection_det (k : ℂ) :
    LinearMap.det (exteriorAreaCorrection k) = 1 - ‖k‖^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    exteriorAreaCorrection_apply, Complex.normSq_apply]
  ring
theorem sublevel_linear_norm_le (p : ℂ[X]) (hn : 0<p.natDegree) (T B : ℝ) (hB : 0≤B)
    (G : ℂ →ₗ[ℝ] ℂ) (hboundary : ∀ z, ‖p.eval z‖=T → ‖G z‖≤B)
    (z : ℂ) (hz : ‖p.eval z‖≤T) : ‖G z‖≤B := by
  by_cases h : z=0
  · simpa [h] using hB
  have hnorm : Tendsto (fun t : ℝ => ‖t • z‖) atTop atTop := by
    apply Tendsto.congr' _ (tendsto_id.atTop_mul_const (norm_pos_iff.mpr h))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [Real.norm_eq_abs,abs_of_nonneg ht]
  have ht := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp hn) hnorm
  obtain ⟨t,ht1,ht2⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually_ge_atTop T)).exists
  have hcont : Continuous (fun r : ℝ => ‖p.eval (r • z)‖) := by fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht1 hcont.continuousOn
    (show T∈Icc _ _ from ⟨by simpa using hz,ht2⟩)
  have hb := hboundary _ he
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])] at hb
  exact (le_mul_of_one_le_left (norm_nonneg _) hs.1).trans hb
theorem centered_exterior_boundary_remainder (g : ℂ → ℂ) (hga : AnalyticAt ℂ g 0)
    (hg0 : g 0=1) (hg1 : deriv g 0=0) :
    ∃ (a : ℂ) (B : ℝ), 0≤B ∧ ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, ‖w‖=R →
      ‖inverseFromMultiplier g w-w-a/w‖≤B/R^2 := by
  obtain ⟨A,hA,hTaylor⟩ := hga.exists_eventuallyEq_sum_add_pow_mul 3
  let a := iteratedDeriv 2 g 0/2
  let B := ‖A 0‖+1
  have hrep : ∀ᶠ t in 𝓝 (0:ℂ), g t=1+a*t^2+t^3*A t ∧ ‖A t‖≤B := by
    filter_upwards [hTaylor,hA.continuousAt.norm.eventually_le_const
      (show ‖A 0‖<B by dsimp [B]; linarith)] with t ht hb
    refine ⟨?_,hb⟩
    simpa [Finset.sum_range_succ,iteratedDeriv_one,hg0,hg1,a,Nat.factorial_succ,
      mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using ht
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hrep
  refine ⟨a,B,by dsimp [B]; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (ε⁻¹),eventually_gt_atTop (0:ℝ)] with R hR hR0
  intro w hw
  have hw0 : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne hR0.ne')
  have hi : w⁻¹∈ball (0:ℂ) ε := by
    rw [mem_ball,dist_zero_right,norm_inv,hw]
    exact (inv_lt_comm₀ hR0 hε).mpr hR
  obtain ⟨eq,hb⟩ := he hi
  have heq : inverseFromMultiplier g w-w-a/w=A w⁻¹/w^2 := by
    rw [inverseFromMultiplier,eq]
    field_simp [hw0]; ring
  rw [heq,norm_div,norm_pow,hw]
  exact div_le_div_of_nonneg_right hb (sq_nonneg R)
theorem corrected_exterior_boundary_norm (a v w : ℂ) (R B : ℝ) (hR : 1≤R)
    (hB : 0≤B) (hw : ‖w‖=R) (he : ‖v-w-a/w‖≤B/R^2) :
    ‖exteriorAreaCorrection (a/(R:ℂ)^2) v‖ ≤ R+(B+‖a‖*(‖a‖+B))/R^2 := by
  have hpos : 0<R := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne hpos.ne')
  have hr0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hk : (a/(R:ℂ)^2)*conj w=a/w := by
    have hp : w*conj w=(R:ℂ)^2 := by simpa [hw] using Complex.mul_conj' w
    field_simp [hr0,hw0]
    linear_combination a*hp
  have hv : ‖v-w‖≤‖a‖+B := by
    have hi := norm_add_le (a/w) (v-w-a/w)
    rw [show a/w+(v-w-a/w)=v-w by ring,norm_div,hw] at hi
    exact hi.trans (add_le_add (div_le_self (norm_nonneg a) hR)
      (he.trans (div_le_self hB (one_le_pow₀ hR))))
  have hdiff : exteriorAreaCorrection (a/(R:ℂ)^2) v-w=
      (v-w-a/w)-(a/(R:ℂ)^2)*conj (v-w) := by
    rw [exteriorAreaCorrection_apply,map_sub,←hk]; ring
  have hi := norm_sub_le (v-w-a/w) ((a/(R:ℂ)^2)*conj (v-w))
  rw [←hdiff,norm_mul,norm_conj,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos] at hi
  have hi' := hi.trans (add_le_add he (mul_le_mul_of_nonneg_left hv (by positivity)))
  have htri := norm_add_le w (exteriorAreaCorrection (a/(R:ℂ)^2) v-w)
  rw [add_sub_cancel,hw] at htri
  calc
    _ ≤ R+(B/R^2+‖a‖/R^2*(‖a‖+B)) := htri.trans (add_le_add le_rfl hi')
    _ = _ := by ring
theorem polynomial_sublevel_outer_area (p : ℂ[X]) (hp : p.Monic) (hn : 0<p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop, (volume {z : ℂ | ‖p.eval z‖≤R^p.natDegree}).toReal ≤
      Real.pi*(R^2+ε) := by
  have hnext : p.nextCoeff=0 := by rw [nextCoeff_of_natDegree_pos hn]; exact hc
  have hg1 : deriv g 0=0 := by
    rw [(exterior_multiplier_derivative_zero p hp hn g hg0 hga hg).deriv,hnext]; simp
  obtain ⟨a,B,hB,hrest⟩ := centered_exterior_boundary_remainder g
    (hga _ (mem_ball_self zero_lt_one)) hg0 hg1
  let K := B+‖a‖*(‖a‖+B)
  have hK : 0≤K := by dsimp [K]; positivity
  let U := ‖a‖^2
  let G (t : ℝ) := 2*K*t+K^2*t^4+U*t^2+ε*U*t^4
  have ht : Tendsto (fun R : ℝ => G R⁻¹) atTop (𝓝 0) := by
    have hgc : Continuous G := by dsimp [G]; fun_prop
    simpa [G,Function.comp_def] using hgc.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have hu : Tendsto (fun R : ℝ => U*(R⁻¹)^4) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4).const_mul U
  filter_upwards [hrest,eventually_gt_atTop (1:ℝ),ht.eventually_lt_const hε,
    hu.eventually_lt_const zero_lt_one] with R hre hR herr hU
  let k := a/(R:ℂ)^2
  let C := R+K/R^2
  have hR0 : 0<R := zero_lt_one.trans hR
  have hC : 0≤C := by dsimp [C]; positivity
  have hdet : LinearMap.det (exteriorAreaCorrection k)=1-U*(R⁻¹)^4 := by
    rw [exteriorAreaCorrection_det]
    simp only [k,U,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    ring
  have hdetpos : 0<1-U*(R⁻¹)^4 := by linarith
  have hbd (z : ℂ) (hz : ‖p.eval z‖=R^p.natDegree) : ‖exteriorAreaCorrection k z‖≤C := by
    have hz' : z∈{z : ℂ | ‖p.eval z‖=R^p.natDegree} := hz
    rw [exterior_inverse_level_image p hn _ (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg)
      (inverseFromMultiplier_power p g hg) R hR] at hz'
    obtain ⟨w,hw,rfl⟩ := hz'
    have hw' : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
    exact corrected_exterior_boundary_norm a _ w R B hR.le hB hw' (hre w hw')
  have hsub : {z : ℂ | ‖p.eval z‖≤R^p.natDegree} ⊆ exteriorAreaCorrection k ⁻¹' closedBall 0 C := by
    intro z hz
    change exteriorAreaCorrection k z ∈ closedBall (0 : ℂ) C
    rw [mem_closedBall_zero_iff]
    exact sublevel_linear_norm_le p hn (R^p.natDegree) C hC (exteriorAreaCorrection k) hbd z hz
  have hb := measure_mono (μ:=volume) hsub
  rw [volume.addHaar_preimage_linearMap (hdet ▸ hdetpos.ne') _, hdet,
    abs_of_pos (inv_pos.mpr hdetpos),Complex.volume_closedBall] at hb
  have hreal := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hdetpos.le),ENNReal.toReal_ofReal hC] at hreal
  have hnum : C^2 ≤ (R^2+ε)*(1-U*(R⁻¹)^4) := by
    have heq : C^2-(R^2+ε)*(1-U*(R⁻¹)^4)=G R⁻¹-ε := by
      dsimp only [C,G]; field_simp [hR0.ne']; ring
    linarith only [heq,herr]
  apply hreal.trans
  have hfrac := (div_le_iff₀ hdetpos).mpr hnum
  calc
    _ = Real.pi*(C^2/(1-U*(R⁻¹)^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrac Real.pi_pos.le
end EHP
end
end
section
noncomputable section
open Complex Polynomial Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace EHP
theorem polynomial_exterior_area_bound (p : ℂ[X]) (hp : p.Monic) (hn : 0<p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hgp : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) :
    ∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2 ≤ 1 := by
  let c := fun j : ℕ => (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2
  let T := fun t : ℝ => ∑ j∈range N, c j * t^(2*(j+1))
  have hTc : Continuous T := continuous_finsetSum _ (fun j _ => (continuous_const (y := c j)).mul (continuous_id.pow (2*(j+1))))
  have hT0 : T 0=0 := by simp [T]
  have hT1 : T 1=∑ j∈range N, c j := by simp [T]
  have hinj := inverseFromMultiplier_injOn p hp hn hcv g hg0 hg hgp
  have hpos (a : ℝ) (ha : 1<a) : T a⁻¹≤a^2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlim := ((hTc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_add (a^2+ε)
    rw [hT0,add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [polynomial_sublevel_outer_area p hp hn hc hcv g hg0 hg hgp ε hε,
      eventually_ge_atTop a] with R hvol haR
    let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a R
    let V := {z : ℂ | ‖p.eval z‖≤R^p.natDegree}
    have hcompact : IsCompact V := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
      (isCompact_closedBall (0:ℂ) (R^p.natDegree)) |>.of_isClosed_subset
      (isClosed_le p.continuous.norm continuous_const)
      (fun z hz => mem_closedBall_zero_iff.mpr hz)
    have hsub : inverseFromMultiplier g '' S ⊆ V := by
      rintro _ ⟨z,hz,rfl⟩
      change ‖p.eval (inverseFromMultiplier g z)‖≤R^p.natDegree
      rw [inverseFromMultiplier_power p g hgp z (ha.trans hz.1),norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz.2.le _
    have h := (exterior_annular_area_lower g hg0 hg hinj N a R ha haR).trans
      ((ENNReal.toReal_mono hcompact.measure_lt_top.ne (measure_mono (μ:=volume) hsub)).trans hvol)
    have hsum : (∑ j∈range N, c j*(a⁻¹^(2*(j+1))-R⁻¹^(2*(j+1)))) = T a⁻¹-T R⁻¹ := by
      simp only [T,mul_sub,Finset.sum_sub_distrib]
    change Real.pi*(R^2-a^2+∑ j∈range N, c j*(a⁻¹^(2*(j+1))-R⁻¹^(2*(j+1)))) ≤ _ at h
    rw [hsum] at h
    have h' := (mul_le_mul_iff_right₀ Real.pi_pos).mp h
    change T a⁻¹≤a^2+ε+T R⁻¹
    linarith only [h']
  have hlimleft : Tendsto (fun a : ℝ => T a⁻¹) (𝓝[>] (1:ℝ)) (𝓝 (T 1)) := by
    have hi : ContinuousAt (fun a : ℝ => T a⁻¹) 1 := hTc.continuousAt.comp (continuousAt_inv₀ one_ne_zero)
    simpa using hi.tendsto.mono_left nhdsWithin_le_nhds
  have hlimright : Tendsto (fun a : ℝ => a^2) (𝓝[>] (1:ℝ)) (𝓝 1) := by
    have hs : Continuous (fun a : ℝ => a^2) := by fun_prop
    simpa only [one_pow] using (hs.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  change (∑ j∈range N, c j) ≤ 1
  rw [←hT1]
  exact le_of_tendsto_of_tendsto hlimleft hlimright
    (Filter.mem_of_superset self_mem_nhdsWithin (fun a ha => hpos a ha))
end EHP
end
end
