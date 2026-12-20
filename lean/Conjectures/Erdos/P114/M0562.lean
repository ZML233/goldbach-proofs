import Conjectures.Erdos.P114.M0546
import Conjectures.Erdos.P114.M0505
import Mathlib.Analysis.SpecialFunctions.Arcosh
noncomputable section
open Complex Polynomial Real Set MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace EHP
private theorem norm_sq_coordinates (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring
theorem ellipticMap_image_upper :
    ellipticMap '' ellipticStrip = {z : ℂ | 0<z.im} := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ellipticMap_im_pos hw
  intro hz
  change 0<z.im at hz
  let r := ‖z‖
  let s := ‖z-1‖
  have hr : r^2=z.re^2+z.im^2 := norm_sq_coordinates z
  have hs : s^2=(z.re-1)^2+z.im^2 := by simpa [s] using norm_sq_coordinates (z-1)
  have hr₀ : 0≤r := norm_nonneg _
  have hs₀ : 0≤s := norm_nonneg _
  have hri : |z.re|<r := by
    apply (sq_lt_sq₀ (abs_nonneg _) hr₀).mp
    rw [sq_abs,hr]
    linarith only [sq_pos_of_pos hz]
  have hsi : |z.re-1|<s := by
    apply (sq_lt_sq₀ (abs_nonneg _) hs₀).mp
    rw [sq_abs,hs]
    linarith only [sq_pos_of_pos hz]
  have hu : 1<r+s := by linarith only [(le_abs_self z.re).trans_lt hri,(neg_le_abs (z.re-1)).trans_lt hsi]
  have hv : -1<r-s ∧ r-s<1 := by
    constructor
    · have h := (neg_le_abs z.re).trans_lt hri
      by_contra! hh
      have hsq := (sq_le_sq₀ (by positivity : 0≤1+r) hs₀).mpr (by linarith only [hh])
      nlinarith only [hr,hs,hsq,h]
    · have h := (le_abs_self (z.re-1)).trans_lt hsi
      by_contra! hh
      have hsq := (sq_le_sq₀ (by positivity : 0≤1+s) hr₀).mpr (by linarith only [hh])
      nlinarith only [hr,hs,hsq,h]
  let y := Real.arcosh (r+s)
  let θ := Real.arccos (r-s)
  have hy : 0<y := Real.arcosh_pos hu
  have hθ : θ∈Ioo (0:ℝ) Real.pi := ⟨Real.arccos_pos.mpr hv.2,Real.arccos_lt_pi.mpr hv.1⟩
  let w : ℂ := (y:ℂ)+(θ:ℂ)*I
  have hw : w∈ellipticStrip := by simpa [ellipticStrip,w] using And.intro hy hθ
  refine ⟨w,hw,?_⟩
  have hcosh : Real.cosh y=r+s := Real.cosh_arcosh hu.le
  have hcos : Real.cos θ=r-s := Real.cos_arccos hv.1.le hv.2.le
  have hnorm : ‖ellipticMap w‖=r := by
    rw [(ellipticMap_norms y θ hy).1,hcosh,hcos]
    ring
  have hcoord := congrArg Complex.re (ellipticMap_coordinates y θ)
  simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero] at hcoord
  rw [hcosh,hcos] at hcoord
  have hre : (ellipticMap w).re=z.re := by nlinarith only [hcoord,hr,hs]
  apply Complex.ext hre
  apply (sq_eq_sq₀ (ellipticMap_im_pos hw).le hz.le).mp
  have hsq := norm_sq_coordinates (ellipticMap w)
  rw [hnorm,hre] at hsq
  linarith only [hr,hsq]
theorem lintegral_upper_half_twice (g : ℂ → ℝ≥0∞) (hg : Measurable g)
    (hc : ∀ z, g (conj z)=g z) :
    2*(∫⁻ z in {z : ℂ | 0<z.im}, g z)=∫⁻ z : ℂ, g z := by
  let H : Set ℂ := {z | 0<z.im}
  let L : Set ℂ := {z | z.im<0}
  have hH : MeasurableSet H := (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi).preimage Complex.measurable_im
  have hL : MeasurableSet L := (show MeasurableSet (Iio (0 : ℝ)) from measurableSet_Iio).preimage Complex.measurable_im
  have he (z : ℂ) : H.indicator g (conj z) = L.indicator g z := by
    classical
    by_cases hz : z.im<0 <;> simp [Set.indicator,H,L,hc,hz]
  have hs := Complex.conjLIE.measurePreserving.lintegral_comp (hg.indicator hH)
  have hsym : (∫⁻ z in L, g z)=∫⁻ z in H, g z := by
    rw [←lintegral_indicator hL,←lintegral_indicator hH]
    simpa only [Complex.conjLIE_apply,he] using hs
  have hadd : Disjoint H L := Set.disjoint_left.mpr (fun z hz hz' =>
    lt_asymm (show 0<z.im from hz) (show z.im<0 from hz'))
  have hn : ∀ᵐ z : ℂ, z.im≠0 := by
    rw [ae_iff]
    simpa using polynomial_inverse_real_line_volume_zero (Polynomial.X : ℂ[X]) (by simp)
  have hall : H∪L =ᵐ[volume] univ := by
    filter_upwards [hn] with z hz
    exact ⟨fun _ => trivial,fun _ => (lt_or_gt_of_ne hz).symm⟩
  change 2*(∫⁻ z in H, g z)=_
  rw [two_mul]
  nth_rw 2 [←hsym]
  rw [←lintegral_union hL hadd,Measure.restrict_congr_set hall,Measure.restrict_univ]
theorem elliptic_pair_energy_integral (t : ℝ) :
    2*(∫⁻ y in Ioi (0:ℝ), ∫⁻ θ in Ioo (0:ℝ) Real.pi,
      ENNReal.ofReal (‖Complex.sinh ((y:ℂ)+(θ:ℂ)*I)/2‖^2 *
        weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ)
          (ellipticMap ((y:ℂ)+(θ:ℂ)*I)))) =
      ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect
        (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z) := by
  let g (z : ℂ) := ENNReal.ofReal (weightedRootDefect
    (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect _ _)
  have hconj (z : ℂ) : g (conj z)=g z := congrArg ENNReal.ofReal (real_pair_defect_conj t z)
  let f (z : ℂ) := ENNReal.ofReal (‖Complex.sinh z/2‖^2)*g (ellipticMap z)
  have hf : Measurable f := by
    have h₁ : Measurable (fun z : ℂ => ENNReal.ofReal (‖Complex.sinh z/2‖^2)) := by fun_prop
    have h₂ := hg.comp (show Measurable ellipticMap from by unfold ellipticMap; fun_prop)
    simpa only [f,Pi.mul_apply,Function.comp_apply] using! h₁.mul h₂
  have hs := lintegral_complex_image ellipticStrip measurableSet_ellipticStrip
    ellipticMap (fun z => Complex.sinh z/2) (fun z _ => ellipticMap_hasDerivAt z) ellipticMap_injOn g
  rw [ellipticMap_image_upper] at hs
  have hr := lintegral_complex_rectangle (Ioi (0:ℝ)) (Ioo (0:ℝ) Real.pi)
    measurableSet_Ioi measurableSet_Ioo f hf
  change (∫⁻ z in ellipticStrip, f z)=_ at hr
  change (∫⁻ z in {z : ℂ | 0<z.im}, g z)=∫⁻ z in ellipticStrip, f z at hs
  rw [hr] at hs
  have he := lintegral_upper_half_twice g hg hconj
  rw [hs] at he
  simpa only [f,g,←ENNReal.ofReal_mul (sq_nonneg _)] using he
end EHP
