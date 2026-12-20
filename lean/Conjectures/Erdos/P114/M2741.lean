import Conjectures.Erdos.P114.M0053
import Conjectures.Erdos.P114.M0258
section
noncomputable section
open Complex Filter Finset Metric Set MeasureTheory
open scoped ENNReal Topology BigOperators
namespace EHP
def mobiusChordFactor (a : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  (1-z*a)^((-x/2 : ℝ) : ℂ)
def mobiusPairAnalytic (a b : ℂ) (x : ℝ) : ℂ → ℂ :=
  mobiusChordFactor a x * mobiusChordFactor b x
private theorem chord_mem_slit (a z : ℂ) (ha : ‖a‖=1) (hz : z∈ball (0:ℂ) 1) :
    1-z*a ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.re_le_norm (z*a)
  rw [norm_mul,ha,mul_one] at h
  simp only [sub_re,one_re]
  linarith only [mem_ball_zero_iff.mp hz,h]
private theorem mobiusChordFactor_analytic (a : ℂ) (ha : ‖a‖=1) (x : ℝ) :
    AnalyticOnNhd ℂ (mobiusChordFactor a x) (ball (0:ℂ) 1) :=
  AnalyticOnNhd.cpow (analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const))
    analyticOnNhd_const (fun z hz => chord_mem_slit a z ha hz)
theorem mobiusPairAnalytic_analytic (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (x : ℝ) :
    AnalyticOnNhd ℂ (mobiusPairAnalytic a b x) (ball (0:ℂ) 1) :=
  (mobiusChordFactor_analytic a ha x).mul (mobiusChordFactor_analytic b hb x)
theorem mobiusPairAnalytic_norm_sq (a b : ℂ) (x : ℝ) (z : ℂ) :
    ‖mobiusPairAnalytic a b x z‖^2 = mobiusPairKernel a b x z := by
  simp only [mobiusPairAnalytic,Pi.mul_apply,mobiusChordFactor,mobiusPairKernel,norm_mul,
    Complex.norm_cpow_real]
  rw [←Real.mul_rpow (norm_nonneg _) (norm_nonneg _),←Real.rpow_natCast _ 2,
    ←Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  congr 1
  ring
private theorem mobiusChordFactor_deriv (a z : ℂ) (ha : ‖a‖=1) (hz : z∈ball (0:ℂ) 1) (x : ℝ) :
    HasDerivAt (mobiusChordFactor a x) (((x:ℂ)/2)*a*mobiusChordFactor a x z/(1-z*a)) z := by
  have hb := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).mul_const a)
  have hs := chord_mem_slit a z ha hz
  have hd := hb.cpow_const (c:=((-x/2:ℝ):ℂ)) hs
  have hn := Complex.slitPlane_ne_zero hs
  change HasDerivAt (mobiusChordFactor a x)
    (((-x/2:ℝ):ℂ)*(1-z*a)^(((-x/2:ℝ):ℂ)-1)*(0-1*a)) z at hd
  rw [Complex.cpow_sub _ _ hn,Complex.cpow_one] at hd
  convert hd using 1
  dsimp only [mobiusChordFactor]
  push_cast
  ring
private theorem pair_euler_equation (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (x : ℝ) :
    let f := mobiusPairAnalytic a b x
    let D := fun z => z*deriv f z
    D =ᶠ[𝓝 (0:ℂ)] (fun z => z*((a+b)*(D z+((x:ℂ)/2)*f z)) -
      z^2*((a*b)*(D z+(x:ℂ)*f z))) := by
  dsimp only
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  have hd := ((mobiusChordFactor_deriv a z ha hz x).mul (mobiusChordFactor_deriv b z hb hz x)).deriv
  change deriv (mobiusPairAnalytic a b x) z = _ at hd
  rw [hd]
  simp only [mobiusPairAnalytic,Pi.mul_apply]
  field_simp [Complex.slitPlane_ne_zero (chord_mem_slit a z ha hz),
    Complex.slitPlane_ne_zero (chord_mem_slit b z hb hz)]
  ring
theorem mobiusPairAnalytic_coeff_recurrence (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (k : ℕ) :
    let G := analyticTaylorSeries (mobiusPairAnalytic a b x)
    ((k:ℂ)+2)*PowerSeries.coeff (k+2) G =
      (a+b)*((k:ℂ)+1+(x:ℂ)/2)*PowerSeries.coeff (k+1) G -
      (a*b)*((k:ℂ)+x)*PowerSeries.coeff k G := by
  let f := mobiusPairAnalytic a b x
  let D := fun z => z*deriv f z
  let B (t : ℂ) := fun z => D z+t*f z
  have hf : AnalyticAt ℂ f 0 := mobiusPairAnalytic_analytic a b ha hb x _ (mem_ball_self zero_lt_one)
  have hD : AnalyticAt ℂ D 0 := analyticAt_id.mul hf.deriv
  have hB (t : ℂ) : AnalyticAt ℂ (B t) 0 := hD.add (analyticAt_const.mul hf)
  have hcoeff (t : ℂ) (i : ℕ) :
      PowerSeries.coeff i (analyticTaylorSeries (B t)) =
        ((i:ℂ)+t)*PowerSeries.coeff i (analyticTaylorSeries f) := by
    rw [show B t = (fun z => D z+t*f z) from rfl,
      analyticTaylorSeries_add D (fun z => t*f z) hD (analyticAt_const.mul hf),
      analyticTaylorSeries_mul (fun _ => t) f analyticAt_const hf,
      analyticTaylorSeries_const,map_add,PowerSeries.coeff_C_mul,
      show D = (fun z => z*deriv f z) from rfl,analyticTaylorSeries_id_mul_deriv f hf]
    ring
  have hser := analyticTaylorSeries_congr _ _ (pair_euler_equation a b ha hb x)
  change analyticTaylorSeries D =
    analyticTaylorSeries (fun z => z*((a+b)*B ((x:ℂ)/2) z) - z^2*((a*b)*B (x:ℂ) z)) at hser
  rw [analyticTaylorSeries_sub (fun z => z*((a+b)*B ((x:ℂ)/2) z))
        (fun z => z^2*((a*b)*B (x:ℂ) z))
        (analyticAt_id.mul (analyticAt_const.mul (hB _)))
        ((analyticAt_id.pow 2).mul (analyticAt_const.mul (hB _))),
      analyticTaylorSeries_mul (fun z:ℂ => z) (fun z => (a+b)*B ((x:ℂ)/2) z) analyticAt_id (analyticAt_const.mul (hB _)),
      analyticTaylorSeries_mul (fun z:ℂ => z^2) (fun z => (a*b)*B (x:ℂ) z) (analyticAt_id.pow 2) (analyticAt_const.mul (hB _)),
      analyticTaylorSeries_mul (fun _ => a+b) _ analyticAt_const (hB _),
      analyticTaylorSeries_mul (fun _ => a*b) _ analyticAt_const (hB _),
      analyticTaylorSeries_pow (fun z:ℂ => z) analyticAt_id,analyticTaylorSeries_id,
      analyticTaylorSeries_const,analyticTaylorSeries_const] at hser
  have hh := congrArg (PowerSeries.coeff (k+2)) hser
  rw [map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,hcoeff,hcoeff,
    show D = (fun z => z*deriv f z) from rfl,analyticTaylorSeries_id_mul_deriv f hf] at hh
  push_cast at hh
  dsimp only
  change _*PowerSeries.coeff (k+2) (analyticTaylorSeries f) = _
  linear_combination hh
theorem mobiusPairAnalytic_initial (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (x : ℝ) :
    let G := analyticTaylorSeries (mobiusPairAnalytic a b x)
    PowerSeries.coeff 0 G=1 ∧ PowerSeries.coeff 1 G=((x:ℂ)/2)*(a+b) := by
  have h := ((mobiusChordFactor_deriv a 0 ha (mem_ball_self zero_lt_one) x).mul
    (mobiusChordFactor_deriv b 0 hb (mem_ball_self zero_lt_one) x)).deriv
  change deriv (mobiusPairAnalytic a b x) 0 = _ at h
  simp [mobiusChordFactor] at h
  constructor
  · simp [mobiusPairAnalytic,mobiusChordFactor]
  · simp only [analyticTaylorSeries_coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,h]
    ring
end EHP
end
end
section
noncomputable section
open Complex Filter Finset Metric Set MeasureTheory
open scoped ComplexConjugate ENNReal Topology BigOperators
namespace EHP
def chordTaylorCoefficient (x C : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x*C
  | k+2 => (((2*((k:ℝ)+1)+x)*C)*chordTaylorCoefficient x C (k+1) -
      ((k:ℝ)+x)*chordTaylorCoefficient x C k)/((k:ℝ)+2)
private theorem chord_unit_phase (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hpos : 0<‖a+b‖) :
    ∃ u : ℂ, ‖u‖=1 ∧ a+b=(‖a+b‖:ℂ)*u ∧ a*b=u^2 := by
  have hn : (‖a+b‖:ℂ)≠0 := by exact_mod_cast hpos.ne'
  have hA : a*conj a=1 := by rw [Complex.mul_conj',ha]; norm_num
  have hB : b*conj b=1 := by rw [Complex.mul_conj',hb]; norm_num
  have hsum : a*b*conj (a+b)=a+b := by
    rw [map_add]
    linear_combination b*hA + a*hB
  have hs : (‖a+b‖:ℂ)^2*(a*b)=(a+b)^2 := by
    rw [←Complex.mul_conj']
    linear_combination (a+b)*hsum
  refine ⟨(a+b)/(‖a+b‖:ℂ),?_,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hpos.ne']
  · field_simp
  · rw [div_pow,eq_div_iff (pow_ne_zero 2 hn)]
    simpa [mul_comm] using hs
private theorem pair_coeff_eq_phase (a b u : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x C : ℝ) (hs : a+b=(2*(C:ℂ))*u) (hp : a*b=u^2) (k : ℕ) :
    PowerSeries.coeff k (analyticTaylorSeries (mobiusPairAnalytic a b x)) =
      u^k * (chordTaylorCoefficient x C k : ℂ) := by
  let G := analyticTaylorSeries (mobiusPairAnalytic a b x)
  let g := chordTaylorCoefficient x C
  have hpair (j : ℕ) :
      PowerSeries.coeff j G=u^j*(g j:ℂ) ∧
        PowerSeries.coeff (j+1) G=u^(j+1)*(g (j+1):ℂ) := by
    induction j with
    | zero =>
      obtain ⟨h₀,h₁⟩ := mobiusPairAnalytic_initial a b ha hb x
      constructor
      · simpa [G,g,chordTaylorCoefficient] using h₀
      · dsimp [G,g,chordTaylorCoefficient]
        rw [h₁,hs]
        push_cast
        ring
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      have h := mobiusPairAnalytic_coeff_recurrence a b ha hb x j
      change ((j:ℂ)+2)*PowerSeries.coeff (j+2) G = _ at h
      change _=(a+b)*((j:ℂ)+1+(x:ℂ)/2)*PowerSeries.coeff (j+1) G-
        (a*b)*((j:ℂ)+x)*PowerSeries.coeff j G at h
      rw [ih.1,ih.2,hs,hp] at h
      have hn : (j:ℂ)+2≠0 := by exact_mod_cast (by omega : j+2≠0)
      change PowerSeries.coeff (j+2) G=u^(j+2)*(chordTaylorCoefficient x C (j+2):ℂ)
      rw [chordTaylorCoefficient]
      push_cast
      change PowerSeries.coeff (j+2) G = _ * ((_ * (g (j+1) : ℂ) - _ * (g j : ℂ)) / _)
      field_simp [hn] at h ⊢
      simp only [pow_succ] at h ⊢
      linear_combination h
  exact (hpair k).1
private theorem pair_mean_taylor_lower (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) (J : ℕ) :
    ENNReal.ofReal (∑ k∈range J,
      ‖PowerSeries.coeff k (analyticTaylorSeries (mobiusPairAnalytic a b x))‖^2) ≤
      ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z) ∂unitCircleProbability := by
  let f := mobiusPairAnalytic a b x
  let S (r : ℝ) := ∑ k∈range J, ‖PowerSeries.coeff k (analyticTaylorSeries f)‖^2*r^(2*k)
  have hrad (r : ℝ) (hr : 0<r) (hr₁ : r<1) :
      ENNReal.ofReal (r^x*S r) ≤ ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z)
          ∂unitCircleProbability := by
    let K := fun z : ℂ => mobiusPairKernel a b x ((r:ℂ)*z)
    have hm : Measurable K := by dsimp [K,mobiusPairKernel]; fun_prop
    have ha' := (mobiusPairAnalytic_analytic a b ha hb x).mono (closedBall_subset_ball hr₁)
    have hi : Integrable K unitCircleProbability := by
      apply integrable_unitCircleProbability_of_circleIntegrable K hm
      apply ContinuousOn.circleIntegrable zero_le_one
      have hmap : MapsTo (fun z : ℂ => (r:ℂ)*z) (sphere 0 1) (closedBall 0 r) := by
        intro z hz
        rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
          mem_sphere_zero_iff_norm.mp hz,mul_one]
      exact ((ha'.continuousOn.comp (by fun_prop) hmap).norm.pow 2).congr
        (fun z _ => (mobiusPairAnalytic_norm_sq a b x _).symm)
    have hs : ENNReal.ofReal (S r) ≤ ∫⁻ z, ENNReal.ofReal (K z) ∂unitCircleProbability := by
      rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ =>
        Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)),
        integral_unitCircleProbability_eq_circleAverage K hm]
      apply ENNReal.ofReal_le_ofReal
      have h := analytic_circle_parseval f r hr ha'
      have hsum := h.summable.sum_le_tsum (range J) (fun k _ => by positivity)
      rw [h.tsum_eq,Real.circleAverage_eq_circleAverage_zero_one] at hsum
      simpa only [S,analyticTaylorSeries_coeff,f,add_zero,mobiusPairAnalytic_norm_sq] using hsum
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    exact (mul_le_mul' (le_refl (ENNReal.ofReal (r^x))) hs).trans
      (mobius_pair_radial_lintegral_le a b ha hb x hx r hr)
  have hc : Continuous S := by dsimp only [S]; fun_prop
  have hlim := ((ENNReal.continuous_ofReal.continuousAt.comp
    ((Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).mul hc.continuousAt)).tendsto).mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  apply le_of_tendsto (f:=fun r : ℝ => ENNReal.ofReal (r^x*S r)) (x:=(𝓝[<] (1:ℝ)))
      (by simpa [S,f,Function.comp_def] using hlim)
  filter_upwards [Ioo_mem_nhdsLT (a:=0) (b:=1) zero_lt_one] with r hr
  exact hrad r hr.1 hr.2
theorem mobius_pair_chord_taylor_lower (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) (J : ℕ) (hpos : 0<‖a+b‖) :
    ENNReal.ofReal (∑ k∈range J, chordTaylorCoefficient x (‖a+b‖/2) k ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z) ∂unitCircleProbability := by
  obtain ⟨u,hu,hs,hp⟩ := chord_unit_phase a b ha hb hpos
  have he : a+b=(2*((‖a+b‖/2:ℝ):ℂ))*u := by push_cast; convert hs using 1; ring
  apply le_trans _ (pair_mean_taylor_lower a b ha hb x hx J)
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  apply sum_congr rfl
  intro k _
  rw [pair_coeff_eq_phase a b u ha hb x _ he hp k,norm_mul,norm_pow,hu,one_pow,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
end EHP
end
end
