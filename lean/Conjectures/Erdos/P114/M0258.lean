import Conjectures.Erdos.P114.M0247
import Conjectures.Erdos.P114.M0004
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
noncomputable section
open Complex Metric Set Filter MeasureTheory
open scoped ENNReal Topology
namespace EHP
theorem first_two_taylor_coefficients_le_circle_mean (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) 1)) :
    ‖f 0‖^2 + ‖deriv f 0‖^2 ≤ Real.circleAverage (fun z => ‖f z‖^2) 0 1 := by
  have h := analytic_circle_parseval f 1 zero_lt_one hf
  have hl := h.summable.sum_le_tsum (Finset.range 2) (fun i _ => by positivity)
  rw [h.tsum_eq] at hl
  simpa [Finset.sum_range_succ,iteratedDeriv_one] using hl
def mobiusPairKernel (v₁ v₂ : ℂ) (x : ℝ) (z : ℂ) : ℝ :=
  (‖1-z*v₁‖ * ‖1-z*v₂‖)^(-x)
private theorem radial_pair_first_coefficient (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x r : ℝ) (hr : 0<r) (hr1 : r<1) :
    ENNReal.ofReal (1+r^2*x^2*(1-(‖v₁-v₂‖/2)^2)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)) ∂unitCircleProbability := by
  let g (v z : ℂ) := (1-z*((r:ℂ)*v))^((-x/2:ℝ):ℂ)
  let f : ℂ → ℂ := fun z => g v₁ z * g v₂ z
  have hg (v : ℂ) (hv : ‖v‖=1) : AnalyticOnNhd ℂ (g v) (closedBall 0 1) := by
    apply AnalyticOnNhd.cpow (analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const))
      analyticOnNhd_const
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    apply Complex.mem_slitPlane_iff.mpr
    left
    have h := Complex.re_le_norm (z*((r:ℂ)*v))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one] at h
    change 0 < (1-z*((r:ℂ)*v)).re
    simp only [sub_re, one_re]
    linarith only [h,mul_le_mul_of_nonneg_right hz' hr.le,hr1]
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 1) := (hg v₁ hu₁).mul (hg v₂ hu₂)
  have hg0 (v : ℂ) : g v 0 = 1 := by simp [g]
  have hgd (v : ℂ) : HasDerivAt (g v) (((x/2:ℝ):ℂ)*((r:ℂ)*v)) 0 := by
    have hbase := (hasDerivAt_const (0:ℂ) (1:ℂ)).sub ((hasDerivAt_id (0:ℂ)).mul_const ((r:ℂ)*v))
    have h := hbase.cpow_const (c:=((-x/2:ℝ):ℂ)) (by simp)
    convert h using 1 <;> simp [g]; ring
  have hd : deriv f 0=((r*x/2:ℝ):ℂ)*(v₁+v₂) := by
    have h := ((hgd v₁).mul (hgd v₂)).deriv
    change deriv (g v₁ * g v₂) 0 = _
    rw [h,hg0,hg0]; push_cast; ring
  have hp := parallelogram_law_with_norm ℝ v₁ v₂
  rw [hu₁,hu₂] at hp
  have hnorm : ‖deriv f 0‖^2 = r^2*x^2*(1-(‖v₁-v₂‖/2)^2) := by
    rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    linear_combination (r*x/2)^2 * hp
  have hf0 : f 0=1 := by simp [f,hg0]
  have hlow := first_two_taylor_coefficients_le_circle_mean f hfa
  rw [hf0,norm_one,one_pow,hnorm] at hlow
  let K := fun z : ℂ => mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)
  have hid (z : ℂ) : ‖f z‖^2 = K z := by
    simp only [f,g,K,mobiusPairKernel,norm_mul,Complex.norm_cpow_real,
      show ∀ v : ℂ, z*((r:ℂ)*v)=(r:ℂ)*z*v from fun v => by ring]
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ←Real.rpow_natCast _ 2,
      ←Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    congr 1; ring
  have hm : Measurable K := by dsimp [K,mobiusPairKernel]; fun_prop
  have hi : Integrable K unitCircleProbability := by
    apply integrable_unitCircleProbability_of_circleIntegrable K hm
    apply ContinuousOn.circleIntegrable zero_le_one
    have hcont := (hfa.continuousOn.mono sphere_subset_closedBall).norm.pow 2
    exact hcont.congr (fun z _ => (hid z).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun z =>
    Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)),
    integral_unitCircleProbability_eq_circleAverage K hm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hid] using hlow
private theorem radial_unit_chord_lower (u : ℂ) (hu : ‖u‖=1) (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt r * ‖1-u‖ ≤ ‖1-(r:ℂ)*u‖ := by
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hr,← Complex.real_smul,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu,norm_one]
  nlinarith only [sq_nonneg (1-r)]
theorem mobius_pair_radial_lintegral_le (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x : ℝ) (hx : 0≤x) (r : ℝ) (hr : 0<r) :
    ENNReal.ofReal (r^x) *
        (∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)) ∂unitCircleProbability) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability := by
  have hunit : ∀ᵐ z ∂unitCircleProbability, ‖z‖=1 := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (isClosed_sphere (x:=(0:ℂ)) (ε:=1)).measurableSet] with z hz
    simpa only [mem_sphere,dist_zero_right] using hz
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z))) := by
    dsimp [mobiusPairKernel]; fun_prop
  rw [←lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [hunit,unitCircleProbability.ae_ne v₁⁻¹,unitCircleProbability.ae_ne v₂⁻¹]
    with z hz hp₁ hp₂
  have hpos (v : ℂ) (hv : ‖v‖=1) (hne : z≠v⁻¹) : 0<‖1-z*v‖ := by
    rw [unit_mobius_denominator_norm v z hv]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden := mul_pos (hpos v₁ hu₁ hp₁) (hpos v₂ hu₂ hp₂)
  have hfact (v : ℂ) (h : ‖v‖=1) := radial_unit_chord_lower (z*v) (by rw [norm_mul,hz,h,one_mul]) r hr.le
  have hpair := mul_le_mul (hfact v₁ hu₁) (hfact v₂ hu₂) (by positivity) (norm_nonneg _)
  rw [show Real.sqrt r*‖1-z*v₁‖*(Real.sqrt r*‖1-z*v₂‖) =
        (Real.sqrt r)^2*(‖1-z*v₁‖*‖1-z*v₂‖) by ring, Real.sq_sqrt hr.le] at hpair
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hr hden) hpair (neg_nonpos.mpr hx)
  rw [Real.mul_rpow hr.le hden.le,Real.rpow_neg hr.le] at hpow
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  apply ENNReal.ofReal_le_ofReal
  unfold mobiusPairKernel
  simp only [mul_assoc]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos hr x).ne',one_mul]
theorem mobius_pair_mean_first_coefficient (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (1+x^2*(1-(‖v₁-v₂‖/2)^2)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability := by
  let B := ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability
  let c := x^2*(1-(‖v₁-v₂‖/2)^2)
  have hrad (r : ℝ) (hr : 0<r) (hr1 : r<1) :
      ENNReal.ofReal (r^x*(1+r^2*c)) ≤ B := by
    have hlow := radial_pair_first_coefficient v₁ v₂ hu₁ hu₂ x r hr hr1
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    have hc : 1+r^2*c=1+r^2*x^2*(1-(‖v₁-v₂‖/2)^2) := by dsimp [c]; ring
    rw [hc]
    exact (mul_le_mul' (le_refl (ENNReal.ofReal (r^x))) hlow).trans
      (mobius_pair_radial_lintegral_le v₁ v₂ hu₁ hu₂ x hx r hr)
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r^x*(1+r^2*c))) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (1+c))) := by
    have hcont : ContinuousAt (fun r : ℝ => r^x*(1+r^2*c)) 1 :=
      (Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).mul
        (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
    simpa only [Function.comp_def,Real.one_rpow,one_pow,one_mul] using
      ((ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (a:=0) (b:=1) zero_lt_one] with r hr
  exact hrad r hr.1 hr.2
end EHP
