import Conjectures.Erdos.P114.M0258
import Mathlib.Analysis.Complex.Isometry
import Conjectures.Erdos.P114.M0053
import Conjectures.Erdos.P114.M0092
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Conjectures.Erdos.P114.M0685
import Conjectures.Erdos.P114.M0563
import Conjectures.Erdos.P114.M3742
import Conjectures.Erdos.P114.M3228
import Conjectures.Erdos.P114.M3875
import Conjectures.Erdos.P114.M2586
section
noncomputable section
open Complex Metric Set MeasureTheory
open scoped ENNReal
namespace EHP
private theorem lintegral_rotate_unit_circle (u : ℂ) (hu : ‖u‖=1)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (u*z) ∂unitCircleProbability) = ∫⁻ z, f z ∂unitCircleProbability := by
  let a : Circle := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  let e := rotation a
  have hpre : e ⁻¹' sphere (0:ℂ) 1 = sphere 0 1 := by
    ext z
    simp only [mem_preimage,mem_sphere,dist_zero_right,e.norm_map]
  have hm : Measure.map e (μH[1] : Measure ℂ) = μH[1] :=
    e.toIsometryEquiv.map_hausdorffMeasure 1
  have h := Measure.restrict_map (μ:=(μH[1]:Measure ℂ)) e.continuous.measurable
    (isClosed_sphere (x:=(0:ℂ)) (ε:=1)).measurableSet
  rw [hm,hpre] at h
  have he : MeasurePreserving e unitCircleProbability unitCircleProbability :=
    ⟨e.continuous.measurable, by
      rw [unitCircleProbability,Measure.map_smul,h.symm]
      exact e.continuous.measurable.aemeasurable⟩
  exact he.lintegral_comp hf
private theorem measurable_pair_density (a b : ℂ) (x : ℝ) :
    Measurable (fun z => ENNReal.ofReal (mobiusPairKernel a b x z)) := by
  unfold mobiusPairKernel
  fun_prop
private theorem pair_kernel_four_term (a b z : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) (h₁ : 0<‖1-z*a‖) (h₂ : 0<‖1-z*b‖)
    (h₃ : 0<‖1+z*a‖) (h₄ : 0<‖1+z*b‖) :
    mobiusPairKernel a (-a) x z + mobiusPairKernel b (-b) x z ≤
      mobiusPairKernel a b x z + mobiusPairKernel (-a) (-b) x z := by
  have he : ‖1-z*a‖^2-‖1+z*b‖^2 = ‖1-z*b‖^2-‖1+z*a‖^2 := by
    simp only [norm_sub_sq_real,norm_add_sq_real,norm_mul,ha,hb]
    ring
  simp only [mobiusPairKernel,mul_neg,sub_neg_eq_add,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  by_cases hl : ‖1-z*a‖≤‖1+z*b‖
  · have hr : ‖1-z*b‖≤‖1+z*a‖ :=
      (sq_le_sq₀ h₂.le h₃.le).mp (by linarith only [he,pow_le_pow_left₀ h₁.le hl 2])
    have hA := Real.rpow_le_rpow_of_nonpos h₁ hl (neg_nonpos.mpr hx)
    have hB := Real.rpow_le_rpow_of_nonpos h₂ hr (neg_nonpos.mpr hx)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · have hl' := le_of_not_ge hl
    have hr : ‖1+z*a‖≤‖1-z*b‖ :=
      (sq_le_sq₀ h₃.le h₂.le).mp (by linarith only [he,pow_le_pow_left₀ h₄.le hl' 2])
    have hA := Real.rpow_le_rpow_of_nonpos h₄ hl' (neg_nonpos.mpr hx)
    have hB := Real.rpow_le_rpow_of_nonpos h₃ hr (neg_nonpos.mpr hx)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
theorem mobius_pair_mean_antipodal_minimum (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) :
    (∫⁻ z, ENNReal.ofReal (mobiusPairKernel 1 (-1) x z) ∂unitCircleProbability) ≤
      ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z) ∂unitCircleProbability := by
  let K (u v z : ℂ) := ENNReal.ofReal (mobiusPairKernel u v x z)
  have hmeas (u v : ℂ) : Measurable (K u v) := measurable_pair_density _ _ _
  have hpos (u : ℂ) (hu : ‖u‖=1) : ∀ᵐ z ∂unitCircleProbability, 0<‖1-z*u‖ := by
    filter_upwards [unitCircleProbability.ae_ne u⁻¹] with z hz
    rw [unit_mobius_denominator_norm u z hu]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hnon (u v z : ℂ) : 0≤mobiusPairKernel u v x z := Real.rpow_nonneg (by positivity) _
  have hineq : ∀ᵐ z ∂unitCircleProbability,
      K a (-a) z + K b (-b) z ≤ K a b z + K (-a) (-b) z := by
    filter_upwards [hpos a ha,hpos b hb,hpos (-a) (by rwa [norm_neg]),
      hpos (-b) (by rwa [norm_neg])] with z h₁ h₂ h₃ h₄
    simp only [mul_neg,sub_neg_eq_add] at h₃ h₄
    unfold K
    rw [←ENNReal.ofReal_add (hnon _ _ _) (hnon _ _ _),
      ←ENNReal.ofReal_add (hnon _ _ _) (hnon _ _ _)]
    exact ENNReal.ofReal_le_ofReal (pair_kernel_four_term a b z ha hb x hx h₁ h₂ h₃ h₄)
  have hpair := lintegral_mono_ae hineq
  rw [lintegral_add_left (hmeas a (-a)),lintegral_add_left (hmeas a b)] at hpair
  have hanti (v : ℂ) (hv : ‖v‖=1) : (∫⁻ z, K v (-v) z ∂unitCircleProbability) =
      ∫⁻ z, K 1 (-1) z ∂unitCircleProbability := by
    simpa only [K,mobiusPairKernel,mul_neg,mul_one,mul_comm v] using
      lintegral_rotate_unit_circle v hv (K 1 (-1)) (hmeas 1 (-1))
  have hneg : (∫⁻ z, K (-a) (-b) z ∂unitCircleProbability) =
      ∫⁻ z, K a b z ∂unitCircleProbability := by
    simpa only [K,mobiusPairKernel,neg_mul,mul_neg,one_mul] using
      lintegral_rotate_unit_circle (-1) (by norm_num) (K a b) (hmeas a b)
  rw [hanti a ha,hanti b hb,hneg,←two_mul,←two_mul] at hpair
  have hh := mul_le_mul_of_nonneg_left hpair (show (0:ℝ≥0∞) ≤ (2:ℝ≥0∞)⁻¹ from bot_le)
  rwa [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠⊤),one_mul,one_mul] at hh
end EHP
end
end
section
noncomputable section
open Complex Filter Metric Set
open scoped Topology
namespace EHP
def antipodalAnalytic (x : ℝ) (z : ℂ) : ℂ := (1-z^2)^((-x/2:ℝ):ℂ)
private theorem antipodal_base_mem_slit (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
    1-z^2 ∈ slitPlane := by
  have h : ‖z‖<1 := mem_ball_zero_iff.mp hz
  have hs := pow_lt_pow_left₀ h (norm_nonneg z) (by decide : (2:ℕ)≠0)
  have hr := Complex.re_le_norm (z^2)
  rw [norm_pow] at hr
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [sub_re,one_re]
  linarith only [hs,hr]
theorem antipodalAnalytic_analytic (x : ℝ) :
    AnalyticOnNhd ℂ (antipodalAnalytic x) (ball (0:ℂ) 1) := by
  exact AnalyticOnNhd.cpow (analyticOnNhd_const.sub (analyticOnNhd_id.pow 2))
    analyticOnNhd_const antipodal_base_mem_slit
theorem antipodalAnalytic_even_coefficient (x : ℝ) (j : ℕ) :
    PowerSeries.coeff (2*j) (analyticTaylorSeries (antipodalAnalytic x)) =
      (pochhammerCoefficient (x/2) j : ℂ) := by
  let f := antipodalAnalytic x
  let D : ℂ → ℂ := fun z => z*deriv f z
  have ha : AnalyticAt ℂ f 0 := antipodalAnalytic_analytic x _ (mem_ball_self zero_lt_one)
  have hD : AnalyticAt ℂ D 0 := analyticAt_id.mul ha.deriv
  have he : D =ᶠ[𝓝 (0:ℂ)] (fun z => z^2*(D z+(x:ℂ)*f z)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    have hb := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).pow 2)
    have hslit := antipodal_base_mem_slit z hz
    have h' := (hb.cpow_const (c:=((-x/2:ℝ):ℂ)) hslit).deriv
    change deriv f z = _ at h'
    have hn := Complex.slitPlane_ne_zero hslit
    simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub] at h'
    change deriv f z = ((-x/2:ℝ):ℂ)*(1-z^2)^(((-x/2:ℝ):ℂ)-1)*(-(2*z)) at h'
    rw [Complex.cpow_sub _ _ hn,Complex.cpow_one] at h'
    dsimp only [D]
    rw [h']
    change _ = _^2*(_+(x:ℂ)*(1-z^2)^((-x/2:ℝ):ℂ))
    push_cast
    field_simp [hn]
    ring
  let G := analyticTaylorSeries f
  have hrec (k : ℕ) : (k+2:ℂ)*PowerSeries.coeff (k+2) G =
      ((k:ℂ)+x)*PowerSeries.coeff k G := by
    have hser := analyticTaylorSeries_congr _ _ he
    rw [analyticTaylorSeries_mul (fun z:ℂ => z^2) (fun z => D z+(x:ℂ)*f z)
          (analyticAt_id.pow 2) (hD.add (analyticAt_const.mul ha)),
        analyticTaylorSeries_pow (fun z:ℂ => z) analyticAt_id,analyticTaylorSeries_id,
        analyticTaylorSeries_add D (fun z => (x:ℂ)*f z) hD (analyticAt_const.mul ha),
        analyticTaylorSeries_mul (fun _ => (x:ℂ)) f analyticAt_const ha,analyticTaylorSeries_const] at hser
    have hh := congrArg (PowerSeries.coeff (k+2)) hser
    rw [PowerSeries.coeff_X_pow_mul,map_add,PowerSeries.coeff_C_mul] at hh
    change PowerSeries.coeff (k+2) (analyticTaylorSeries (fun z => z*deriv f z)) =
      PowerSeries.coeff k (analyticTaylorSeries (fun z => z*deriv f z))+
        (x:ℂ)*PowerSeries.coeff k G at hh
    rw [analyticTaylorSeries_id_mul_deriv f ha,analyticTaylorSeries_id_mul_deriv f ha] at hh
    push_cast at hh
    change _*PowerSeries.coeff (k+2) (analyticTaylorSeries f) =
      _*PowerSeries.coeff k (analyticTaylorSeries f)
    linear_combination hh
  change PowerSeries.coeff (2*j) G = _
  induction j with
  | zero => simp [G,f,antipodalAnalytic,pochhammerCoefficient]
  | succ j ih =>
    rw [Nat.mul_succ,pochhammerCoefficient_succ]
    push_cast
    apply (eq_div_iff (by exact_mod_cast (Nat.succ_ne_zero j) : (j:ℂ)+1≠0)).mpr
    have h := hrec (2*j)
    rw [ih] at h
    push_cast at h
    linear_combination h/2
end EHP
end
end
section
noncomputable section
open Complex Filter Metric Set MeasureTheory Finset
open scoped ENNReal Topology BigOperators
namespace EHP
private theorem antipodal_norm_sq (x : ℝ) (z : ℂ) :
    ‖antipodalAnalytic x z‖^2 = ‖1-z^2‖^(-x) := by
  rw [antipodalAnalytic, Complex.norm_cpow_real, ←Real.rpow_natCast _ 2,
    ←Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring
private theorem antipodal_kernel_eq (x : ℝ) (z : ℂ) :
    mobiusPairKernel 1 (-1) x z = ‖1-z^2‖^(-x) := by
  simp only [mobiusPairKernel,mul_one,mul_neg,sub_neg_eq_add,←norm_mul]
  congr 2
  ring
private theorem radial_antipodal_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖=1) :
    r*‖1-z^2‖ ≤ ‖1-((r:ℂ)*z)^2‖ := by
  apply (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,mul_pow,←Complex.ofReal_pow,←Complex.real_smul,
    norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),norm_pow,hz,one_pow,norm_one]
  nlinarith only [sq_nonneg (1-r^2)]
private theorem antipodal_radial_parseval_lower (x r : ℝ) (hr : 0<r) (hr₁ : r<1) (J : ℕ) :
    (∑ j ∈ range J, pochhammerCoefficient (x/2) j ^ 2 * r^(4*j)) ≤
      Real.circleAverage (fun z => ‖antipodalAnalytic x z‖^2) 0 r := by
  classical
  let f := antipodalAnalytic x
  have ha := (antipodalAnalytic_analytic x).mono (closedBall_subset_ball hr₁)
  have h := analytic_circle_parseval f r hr ha
  have hsub := h.summable.sum_le_tsum ((range J).image (fun j : ℕ => 2*j)) (fun j _ => by positivity)
  rw [h.tsum_eq,Finset.sum_image (by
    intro i _ j _ hij
    change 2*i=2*j at hij
    omega)] at hsub
  apply le_of_eq_of_le _ hsub
  apply sum_congr rfl
  intro j _
  rw [←analyticTaylorSeries_coeff,antipodalAnalytic_even_coefficient,
    Complex.norm_real, Real.norm_eq_abs,sq_abs,show 2*(2*j)=4*j by omega]
theorem mobius_pair_mean_series_lower (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) (J : ℕ) :
    ENNReal.ofReal (∑ j∈range J, pochhammerCoefficient (x/2) j^2) ≤
      ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z) ∂unitCircleProbability := by
  apply le_trans _ (mobius_pair_mean_antipodal_minimum a b ha hb x hx)
  let S (r : ℝ) := ∑ j∈range J, pochhammerCoefficient (x/2) j^2*r^(4*j)
  let B := ∫⁻ z, ENNReal.ofReal (mobiusPairKernel 1 (-1) x z) ∂unitCircleProbability
  have hrad (r : ℝ) (hr : 0<r) (hr₁ : r<1) : ENNReal.ofReal (r^x*S r) ≤ B := by
    let K (z : ℂ) := ‖1-((r:ℂ)*z)^2‖^(-x)
    have hmeas : Measurable K := by dsimp [K]; fun_prop
    have ha := (antipodalAnalytic_analytic x).mono (closedBall_subset_ball hr₁)
    have hi : Integrable K unitCircleProbability := by
      apply integrable_unitCircleProbability_of_circleIntegrable K hmeas
      apply ContinuousOn.circleIntegrable zero_le_one
      have hmap : MapsTo (fun z : ℂ => (r:ℂ)*z) (sphere 0 1) (closedBall 0 r) := by
        intro z hz
        rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
          mem_sphere_zero_iff_norm.mp hz,mul_one]
      exact (((ha.continuousOn.comp (by fun_prop) hmap).norm.pow 2)).congr
        (fun z _ => (antipodal_norm_sq x _).symm)
    have hav : ENNReal.ofReal (S r) ≤ ∫⁻ z, ENNReal.ofReal (K z) ∂unitCircleProbability := by
      rw [←ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun z => Real.rpow_nonneg (norm_nonneg _) _)),
        integral_unitCircleProbability_eq_circleAverage K hmeas]
      apply ENNReal.ofReal_le_ofReal
      have h := antipodal_radial_parseval_lower x r hr hr₁ J
      rw [Real.circleAverage_eq_circleAverage_zero_one] at h
      simpa only [add_zero,antipodal_norm_sq] using h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    apply (mul_le_mul' (le_refl (ENNReal.ofReal (r^x))) hav).trans
    have hmeas' : Measurable (fun z => ENNReal.ofReal (K z)) := ENNReal.measurable_ofReal.comp hmeas
    rw [←lintegral_const_mul _ hmeas']
    apply lintegral_mono_ae
    have hu : ∀ᵐ z ∂unitCircleProbability, ‖z‖=1 := by
      apply Measure.ae_smul_measure
      filter_upwards [ae_restrict_mem (isClosed_sphere (x:=(0:ℂ)) (ε:=1)).measurableSet] with z hz
      exact mem_sphere_zero_iff_norm.mp hz
    filter_upwards [hu,unitCircleProbability.ae_ne (1:ℂ),unitCircleProbability.ae_ne (-1:ℂ)] with z hz hp hm
    have hden : 0<‖1-z^2‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      have hfactor : (z-1)*(z+1)=0 := by linear_combination -hzero
      rcases mul_eq_zero.mp hfactor with h | h
      · exact hp (sub_eq_zero.mp h)
      · exact hm (by linear_combination h)
    have hc := Real.rpow_le_rpow_of_nonpos (mul_pos hr hden)
      (radial_antipodal_bound r hr z hz) (neg_nonpos.mpr hx)
    rw [Real.mul_rpow hr.le hden.le,Real.rpow_neg hr.le] at hc
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), antipodal_kernel_eq]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hr.le _)).trans_eq
      (by rw [←mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos hr x).ne',one_mul])
  have hc : Continuous S := by dsimp [S]; fun_prop
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r^x*S r)) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (∑ j∈range J, pochhammerCoefficient (x/2) j^2))) := by
    have h := ENNReal.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).mul hc.continuousAt)
    simpa [S,Function.comp_def] using h.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (a:=0) (b:=1) zero_lt_one] with r hr
  exact hrad r hr.1 hr.2
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Finset
open scoped ENNReal BigOperators
namespace EHP
def antipodalPartialMean (n J : ℕ) : ℝ :=
  ∑ j∈range J, pochhammerCoefficient (((n:ℝ)⁻¹)/2) j^2
theorem antipodalPartialMean_nonneg (n J : ℕ) : 0≤antipodalPartialMean n J :=
  sum_nonneg fun _ _ => sq_nonneg _
theorem length_add_antipodal_mean_le (n : ℕ) (hn : 2≤n) (J : ℕ) (L : ℝ)
    (hL : 0≤L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) :
    (length p).toReal + L * (diam (criticalValues p)/2)^(n:ℝ)⁻¹ * antipodalPartialMean n J ≤
      mobiusUniversalBound n := by
  obtain ⟨F,h0,hF,hder⟩ := exists_global_mobius_polynomial_flow n hn p hp hd hc
    (fun ζ hζ => (hu ζ hζ).le)
  have hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖=1 := by simpa only [h0] using hu
  have hd0 : 2≤(F 0).natDegree := by rw [h0,hd]; exact hn
  obtain ⟨a,ha,b,hb,hD⟩ := compact_diameter_pair _
    (criticalValues_finite (F 0) (by omega)).isCompact (criticalValues_nonempty_of_two_le _ hd0)
  have hne : a≠b := by
    rintro rfl
    rw [sub_self,norm_zero,h0] at hD
    exact hpos.ne hD
  have h := mean_boundary_deficit_with_pair_kernel n hn L hL (by
    rintro q hq hdq hcq ⟨v,hv,w,hw,hvw⟩ w₀ u hdir hcol
    exact (collinear_line_deficit_of_diameter n (by omega) L hline q hq hdq hcq
      ((dist_pos.mpr hvw).trans_le (dist_le_diam_of_mem
        (criticalValues_finite q (by omega)).isCompact.isBounded hv hw)) w₀ u hdir hcol).le)
    F hF hder hcv a b ha hb hne
  have hunit (v : ℂ) (hv : v∈criticalValues (F 0)) : ‖v‖=1 := by
    obtain ⟨ζ,hζ,rfl⟩ := hv
    exact hcv ζ hζ
  have hk := mobius_pair_mean_series_lower a b (hunit _ ha) (hunit _ hb) (n:ℝ)⁻¹ (by positivity) J
  have hm := (mul_le_mul' (le_refl _) hk).trans h
  have hmass := mobius_boundary_mass_bound n hn F hF hder hcv
  rw [hD,h0] at hm
  rw [h0] at hmass
  let m := L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹
  have hm0 : 0≤m := mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le _)
  change ENNReal.ofReal m * ENNReal.ofReal (antipodalPartialMean n J) ≤ _ at hm
  rw [←ENNReal.ofReal_mul hm0] at hm
  have htotal := (add_le_add (le_add_right (le_refl (length p))) hm).trans hmass
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
  rw [ENNReal.toReal_add (length_lt_top p (by omega)).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hm0 (antipodalPartialMean_nonneg n J)),
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at hreal
  exact hreal
end EHP
end
end
section
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP
private theorem strict_of_antipodal_mass (n J : ℕ) (hn : 2≤n) (L gap r : ℝ)
    (hL : 0≤L) (hr : 0≤r)
    (hcost : gap ≤ L*r*antipodalPartialMean n J)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+gap)
    (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hroot : r^n≤diam (criticalValues p)/2) :
    length p < length (model n) := by
  have h := Real.rpow_le_rpow (pow_nonneg hr n) hroot
    (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n))
  rw [Real.pow_rpow_inv_natCast hr (by omega : n≠0)] at h
  have hlow := hcost.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hL)
    (antipodalPartialMean_nonneg n J))
  have hm := length_add_antipodal_mean_le n hn J L hL hline p hp hd hc hu hpos
  by_contra! bad
  linarith only [hlow,hm,hgap,ENNReal.toReal_mono (length_lt_top p (by omega)).ne bad]
set_option maxHeartbeats 1500000 in
theorem sextic_strict_of_antipodal_mean (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hdiam : 17/20≤diam (criticalValues p)/2) : length p < length (model 6) := by
  have hsum : 10119/10000≤antipodalPartialMean 6 13 := by
    norm_num [antipodalPartialMean,Finset.sum_range_succ,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  apply strict_of_antipodal_mass 6 13 (by decide) (73/100) (7188/10000) (97327/100000)
    (by norm_num) (by norm_num) _ sextic_universal_bounds.2 hline p hp hd hc hu
    (by linarith only [hdiam]) ((show (97327/100000:ℝ)^6≤17/20 by norm_num).trans hdiam)
  linarith only [hsum]
theorem sextic_maximizer_diameter_intervals (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Set.Ioo (1/601) (1/45) ∪ Set.Ioo (7/10) (17/20) := by
  have hmax := hm (model 6) (monic_X_pow_sub_C 1 (by decide : (6:ℕ)≠0)) (natDegree_X_pow_sub_C (1:ℂ))
  have hsmall : 1/601<diam (criticalValues p)/2 := by
    by_contra! hs
    exact (not_lt_of_ge hmax) (six_seven_short_arc_from_line 6 (by decide) (by decide)
      (73/100) (by norm_num) hline p hp hd hc hu hpos hs)
  have hlarge : diam (criticalValues p)/2<17/20 := by
    by_contra! hs
    exact (not_lt_of_ge hmax) (sextic_strict_of_antipodal_mean hline p hp hd hc hu hs)
  by_cases h : diam (criticalValues p)/2<1/45
  · exact Or.inl ⟨hsmall,h⟩
  · refine Or.inr ⟨?_,hlarge⟩
    by_contra! hs
    exact sextic_middle_diameter_from_line hline p hp hd hc (le_of_not_gt h) hs hm
theorem sextic_comparison_and_equality_on_remaining_intervals
    (hline : CollinearLineBound 6 (73/100))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Set.Ioo (1/601) (1/45) ∪ Set.Ioo (7/10) (17/20) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=6 → length r≤length q) →
      length q < length (model 6))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p ≤ length (model 6) ∧ (length p=length (model 6) ↔ IsExtremalForm 6 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 6 (by decide) _ p hp hd
  intro q hq hdq hc hu hpos hm
  exact hrest q hq hdq hc hu
    (sextic_maximizer_diameter_intervals hline q hq hdq hc hu hpos hm) hm
set_option maxHeartbeats 1500000 in
theorem septic_strict_of_antipodal_mean (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hdiam : 6/7≤diam (criticalValues p)/2) : length p < length (model 7) := by
  have hsum : 10086/10000≤antipodalPartialMean 7 13 := by
    norm_num [antipodalPartialMean,Finset.sum_range_succ,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  apply strict_of_antipodal_mass 7 13 (by decide) (367/500) (724/1000) (97821/100000)
    (by norm_num) (by norm_num) _ septic_universal_bounds.2 hline p hp hd hc hu
    (by linarith only [hdiam]) ((show (97821/100000:ℝ)^7≤6/7 by norm_num).trans hdiam)
  linarith only [hsum]
theorem septic_maximizer_diameter_intervals (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Set.Ioo (1/601) (1/98) ∪ Set.Ioo (7/12) (6/7) := by
  have hmax := hm (model 7) (monic_X_pow_sub_C 1 (by decide : (7:ℕ)≠0)) (natDegree_X_pow_sub_C (1:ℂ))
  have hsmall : 1/601<diam (criticalValues p)/2 := by
    by_contra! hs
    exact (not_lt_of_ge hmax) (six_seven_short_arc_from_line 7 (by decide) (by decide)
      (367/500) (by norm_num) hline p hp hd hc hu hpos hs)
  have hlarge : diam (criticalValues p)/2<6/7 := by
    by_contra! hs
    exact (not_lt_of_ge hmax) (septic_strict_of_antipodal_mean hline p hp hd hc hu hs)
  by_cases h : diam (criticalValues p)/2<1/98
  · exact Or.inl ⟨hsmall,h⟩
  · refine Or.inr ⟨?_,hlarge⟩
    by_contra! hs
    exact septic_middle_diameter_from_line hline p hp hd hc (le_of_not_gt h) hs hm
theorem septic_comparison_and_equality_on_remaining_intervals
    (hline : CollinearLineBound 7 (367/500))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Set.Ioo (1/601) (1/98) ∪ Set.Ioo (7/12) (6/7) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=7 → length r≤length q) →
      length q < length (model 7))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p=length (model 7) ↔ IsExtremalForm 7 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 7 (by decide) _ p hp hd
  intro q hq hdq hc hu hpos hm
  exact hrest q hq hdq hc hu
    (septic_maximizer_diameter_intervals hline q hq hdq hc hu hpos hm) hm
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set
namespace EHP
open Certificates
theorem sextic_arc_excludes_maximizer (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hlo : 1/54≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤17/20) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) := by
  refine not_maximizing_of_circular_arc_cover 6 6 (by decide) (Or.inl ⟨rfl,by norm_num⟩)
    FiniteCircle.sexticArcCells FiniteCircle.sexticArcCells_checked (14963/10000)
    (by norm_num) (by norm_num) (by norm_num) sextic_universal_bounds.1 ?_ ?_ ?_ p hp hd hc ?_ ?_
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · convert sextic_universal_bounds.2 using 1; norm_num
  · simpa using hline
  · simpa using hlo
  · simpa using hhi
theorem septic_arc_excludes_maximizer (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hlo : 1/130≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤7/9) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) := by
  refine not_maximizing_of_circular_arc_cover 7 6 (by decide) (Or.inr ⟨rfl,by norm_num⟩)
    FiniteCircle.septicArcCells FiniteCircle.septicArcCells_checked (18109/10000)
    (by norm_num) (by norm_num) (by norm_num) septic_universal_bounds.1 ?_ ?_ ?_ p hp hd hc ?_ ?_
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · convert septic_universal_bounds.2 using 1; norm_num
  · simpa using hline
  · simpa using hlo
  · simpa using hhi
theorem sextic_maximizer_remaining_arc (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/601) (1/54) := by
  have h := sextic_maximizer_diameter_intervals hline p hp hd hc hu hpos hm
  change (_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _) at h
  have low : 1/601<diam (criticalValues p)/2 := by rcases h with h | h <;> linarith only [h.1]
  have high : diam (criticalValues p)/2<17/20 := by rcases h with h | h <;> linarith only [h.2]
  refine ⟨low,?_⟩
  by_contra! hbad
  exact sextic_arc_excludes_maximizer hline p hp hd hc hbad high.le hm
theorem septic_maximizer_remaining_arcs (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/601) (1/130) ∪ Ioo (7/9) (6/7) := by
  have h := septic_maximizer_diameter_intervals hline p hp hd hc hu hpos hm
  change (_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _) at h
  have low : 1/601<diam (criticalValues p)/2 := by rcases h with h | h <;> linarith only [h.1]
  have high : diam (criticalValues p)/2<6/7 := by rcases h with h | h <;> linarith only [h.2]
  by_cases hsmall : diam (criticalValues p)/2<1/130
  · exact Or.inl ⟨low,hsmall⟩
  · refine Or.inr ⟨?_,high⟩
    by_contra! hbad
    exact septic_arc_excludes_maximizer hline p hp hd hc (le_of_not_gt hsmall) hbad hm
theorem sextic_comparison_and_equality_of_remaining_arc (hline : CollinearLineBound 6 (73/100))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/601) (1/54) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=6 → length r≤length q) →
      length q < length (model 6))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p ≤ length (model 6) ∧ (length p=length (model 6) ↔ IsExtremalForm 6 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 6 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu (sextic_maximizer_remaining_arc hline q hq hdeg hc hu hpos hm) hm
theorem septic_comparison_and_equality_of_remaining_arcs (hline : CollinearLineBound 7 (367/500))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/601) (1/130) ∪ Ioo (7/9) (6/7) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=7 → length r≤length q) →
      length q < length (model 7))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p=length (model 7) ↔ IsExtremalForm 7 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 7 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu (septic_maximizer_remaining_arcs hline q hq hdeg hc hu hpos hm) hm
end EHP
end
end
