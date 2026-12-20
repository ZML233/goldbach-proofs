import Conjectures.Erdos.P114.M0529
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0006
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Conjectures.Erdos.P114.M0543
import Conjectures.Erdos.P114.M0562
import Conjectures.Erdos.P114.M0582
section
noncomputable section
open Complex Real Set Metric MeasureTheory
open scoped ENNReal ComplexConjugate
namespace EHP
def angularDiskWeight (z : ℂ) : ℝ := Real.sqrt (1-‖z‖^2)/Real.sqrt (1-z.re^2)
private theorem measurable_diskWeight : Measurable angularDiskWeight := by
  unfold angularDiskWeight
  fun_prop
private theorem disk_weight_nonneg (z : ℂ) : 0≤angularDiskWeight z :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
private theorem ball_integral_isometry (e : ℂ ≃ₗᵢ[ℝ] ℂ) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ball (0:ℂ) 1, f (e z))=∫⁻ z in ball (0:ℂ) 1, f z := by
  classical
  let D := ball (0:ℂ) 1
  have hmem (z : ℂ) : e z∈D ↔ z∈D := by simp [D,mem_ball]
  have hind (z : ℂ) : D.indicator f (e z)=D.indicator (fun w => f (e w)) z := by
    by_cases hz : z∈D
    · simp [Set.indicator_of_mem,hz,(hmem z).mpr hz]
    · have hz' : e z∉D := fun h => hz ((hmem z).mp h)
      rw [indicator_of_notMem hz',indicator_of_notMem hz]
  have h := e.measurePreserving.lintegral_comp (hf.indicator (s:=D) measurableSet_ball)
  rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator measurableSet_ball]
  exact (lintegral_congr hind).symm.trans h
private theorem ennreal_two_le_cancel {a b : ℝ≥0∞} (h : 2*a≤2*b) : a≤b := by
  have hh := mul_le_mul_left h (2:ℝ≥0∞)⁻¹
  rw [mul_comm _ (2:ℝ≥0∞)⁻¹,mul_comm _ (2:ℝ≥0∞)⁻¹] at hh
  simpa only [←mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠⊤),one_mul] using hh
private theorem disk_pair_integral_le (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    (f g : ℂ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ z∈ball (0:ℂ) 1, f z+f (e z)≤g z+g (e z)) :
    (∫⁻ z in ball (0:ℂ) 1, f z)≤∫⁻ z in ball (0:ℂ) 1, g z := by
  have hh : (∫⁻ z in ball (0:ℂ) 1, f z+f (e z))≤∫⁻ z in ball (0:ℂ) 1, g z+g (e z) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:ℂ)) (ε:=1))] with z hz
    exact h z hz
  rw [lintegral_add_left hf,lintegral_add_left hg,ball_integral_isometry e f hf,
    ball_integral_isometry e g hg,←two_mul,←two_mul] at hh
  exact ennreal_two_le_cancel hh
private def pairedResolvent (u v : ℝ) := 2*u/(u^2-v^2)
private theorem coord_bounds (e : ℂ ≃ₗᵢ[ℝ] ℂ) {z : ℂ} (hz : z∈ball (0:ℂ) 1) :
    |(e z).im|<1 ∧ |(e z).re|<1 := by
  have h : ‖e z‖<1 := by simpa [mem_ball] using hz
  exact ⟨(Complex.abs_im_le_norm _).trans_lt h,(Complex.abs_re_le_norm _).trans_lt h⟩
private theorem resolvent_den_pos {u v : ℝ} (hu : 1<u) (hv : |v|<1) : 0<u^2-v^2 := by
  have h := (sq_lt_sq₀ (abs_nonneg v) (by linarith : 0≤u)).mpr (hv.trans hu)
  rwa [sq_abs,←sub_pos] at h
private theorem pair_resolvent_nonneg {u v : ℝ} (hu : 1<u) (hv : |v|<1) : 0≤pairedResolvent u v :=
  div_nonneg (by linarith) (resolvent_den_pos hu hv).le
private theorem disk_resolvent_symmetry (e : ℂ ≃ₗᵢ[ℝ] ℂ) (u : ℝ) (hu : 1<u) :
    2*(∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-(e z).im))) =
      ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z*pairedResolvent u (e z).im) := by
  let f (z : ℂ) := ENNReal.ofReal (angularDiskWeight z/(u-(e z).im))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_diskWeight.div (measurable_const.sub (Complex.measurable_im.comp e.continuous.measurable)))
  let neg : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (-1)
  have he (z : ℂ) : neg z= -z := by simp [neg]
  have hsum := lintegral_add_left (μ:=volume.restrict (ball (0:ℂ) 1)) hf (fun z => f (neg z))
  rw [ball_integral_isometry neg f hf,←two_mul] at hsum
  change 2*(∫⁻ z in ball (0:ℂ) 1, f z)=_
  rw [←hsum]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:ℂ)) (ε:=1))] with z hz
  have h := abs_lt.mp (coord_bounds e hz).1
  have hminus : 0<u-(e z).im := by linarith only [hu,h.2]
  have hplus : 0<u+(e z).im := by linarith only [hu,h.1]
  have hd := resolvent_den_pos hu (coord_bounds e hz).1
  simp only [f,he,map_neg,Complex.neg_im,sub_neg_eq_add,
    show angularDiskWeight (-z)=angularDiskWeight z by simp [angularDiskWeight]]
  rw [←ENNReal.ofReal_add (div_nonneg (disk_weight_nonneg _) hminus.le)
    (div_nonneg (disk_weight_nonneg _) hplus.le)]
  congr 1
  unfold pairedResolvent
  field_simp [hminus.ne',hplus.ne',hd.ne']; ring
private theorem diskWeight_order (e : ℂ ≃ₗᵢ[ℝ] ℂ) {z : ℂ} (hz : z∈ball (0:ℂ) 1)
    (h : z.im^2≤(e z).im^2) : angularDiskWeight (e z)≤angularDiskWeight z := by
  have hsq (w : ℂ) : ‖w‖^2=w.re^2+w.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hrot := hsq (e z)
  rw [e.norm_map] at hrot
  have hx := (Complex.abs_re_le_norm z).trans_lt (show ‖z‖<1 by simpa [mem_ball] using hz)
  have hr := (sq_lt_sq₀ (abs_nonneg z.re) (by norm_num : (0:ℝ)≤1)).mpr hx
  rw [sq_abs,one_pow] at hr
  unfold angularDiskWeight
  rw [e.norm_map]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (sub_pos.mpr hr))
    (Real.sqrt_le_sqrt (by linarith only [hsq z,hrot,h]))
theorem disk_resolvent_reflection_minimum (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hi : Function.Involutive e) (u : ℝ) (hu : 1<u) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-z.im))) ≤
      ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-(e z).im)) := by
  let K (z : ℂ) := pairedResolvent u z.im
  let f (z : ℂ) := ENNReal.ofReal (angularDiskWeight z*K z)
  let g (z : ℂ) := ENNReal.ofReal (angularDiskWeight z*K (e z))
  have hK : Measurable K := by unfold K pairedResolvent; fun_prop
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_diskWeight.mul hK)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (measurable_diskWeight.mul (hK.comp e.continuous.measurable))
  have hm (w : ℂ) (hw : w∈ball (0:ℂ) 1) : e w∈ball (0:ℂ) 1 := by simpa [mem_ball] using hw
  have ha (z : ℂ) (hz : z∈ball (0:ℂ) 1) : |z.im|<1 :=
    (Complex.abs_im_le_norm _).trans_lt (by simpa [mem_ball] using hz)
  have hk₀ (z : ℂ) (hz : z∈ball (0:ℂ) 1) : 0≤K z := pair_resolvent_nonneg hu (ha z hz)
  have horder (z : ℂ) (hz : z∈ball (0:ℂ) 1) (h : z.im^2≤(e z).im^2) :
      K z≤K (e z) := div_le_div_of_nonneg_left (by linarith : 0≤2*u)
        (resolvent_den_pos hu (ha _ (hm z hz))) (by linarith only [h])
  have hcomp := disk_pair_integral_le e f g hf hg (by
    intro z hz
    have hze := hm z hz
    dsimp only [f,g]
    rw [hi z,←ENNReal.ofReal_add (mul_nonneg (disk_weight_nonneg _) (hk₀ z hz))
      (mul_nonneg (disk_weight_nonneg _) (hk₀ _ hze)),
      ←ENNReal.ofReal_add (mul_nonneg (disk_weight_nonneg _) (hk₀ _ hze))
      (mul_nonneg (disk_weight_nonneg _) (hk₀ z hz))]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : z.im^2≤(e z).im^2
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (diskWeight_order e hz h))
          (sub_nonneg.mpr (horder z hz h))]
    · have hr : (e z).im^2≤(e (e z)).im^2 := by rw [hi]; exact le_of_not_ge h
      have hw := diskWeight_order e hze hr
      have hk := horder (e z) hze hr
      rw [hi] at hw hk
      nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hk)])
  apply ennreal_two_le_cancel
  have h0 := disk_resolvent_symmetry (LinearIsometryEquiv.refl ℝ ℂ) u hu
  change 2*(∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-z.im))) =
    ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z*pairedResolvent u z.im) at h0
  rw [h0,disk_resolvent_symmetry e u hu]
  exact hcomp
theorem disk_directional_resolvent_minimum (u η σ : ℝ) (hu : 1<u) (hun : η^2+σ^2=1) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-z.im))) ≤
      ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-(η*z.re+σ*z.im))) := by
  let c : ℂ := ⟨-σ,η⟩
  have hc : ‖c‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg c) (by norm_num : (0:ℝ)≤1)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (-σ)*(-σ)+η*η=1^2
    nlinarith only [hun]
  let a : Circle := ⟨c,mem_sphere_zero_iff_norm.mpr hc⟩
  let e := Complex.conjLIE.trans (rotation a)
  have hm (z : ℂ) : e z=c*conj z := rfl
  have hi : Function.Involutive e := by
    intro z
    rw [hm,hm,map_mul,conj_conj,←mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    simp
  have hp (z : ℂ) : (e z).im=η*z.re+σ*z.im := by
    rw [hm,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    change -σ*(-z.im)+η*z.re=_
    ring
  simpa only [hp] using disk_resolvent_reflection_minimum e hi u hu
end EHP
end
end
section
noncomputable section
open Complex Real Set Metric MeasureTheory
open scoped ENNReal
namespace EHP
private theorem lintegral_scaled_cos (b : ℝ) (hb : 0<b) (f : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ioo (-b) b, f v) = ∫⁻ θ in Ioo (0:ℝ) Real.pi,
      ENNReal.ofReal (b*Real.sin θ)*f (b*Real.cos θ) := by
  have image : (fun θ : ℝ => b*Real.cos θ) '' Ioo 0 Real.pi = Ioo (-b) b := by
    ext v
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      have h0 : (0:ℝ)∈Icc 0 Real.pi := ⟨le_rfl,Real.pi_pos.le⟩
      have hp : Real.pi∈Icc 0 Real.pi := ⟨Real.pi_pos.le,le_rfl⟩
      have hi : θ∈Icc 0 Real.pi := ⟨hθ.1.le,hθ.2.le⟩
      have hl := Real.strictAntiOn_cos hi hp hθ.2
      have hr := Real.strictAntiOn_cos h0 hi hθ.1
      rw [Real.cos_pi] at hl
      rw [Real.cos_zero] at hr
      exact ⟨by nlinarith only [mul_lt_mul_of_pos_left hl hb],
        by nlinarith only [mul_lt_mul_of_pos_left hr hb]⟩
    · rintro ⟨hl,hr⟩
      have hx : -1<v/b ∧ v/b<1 := ⟨(lt_div_iff₀ hb).mpr (by linarith),
        (div_lt_iff₀ hb).mpr (by linarith)⟩
      refine ⟨Real.arccos (v/b),⟨Real.arccos_pos.mpr hx.2,Real.arccos_lt_pi.mpr hx.1⟩,?_⟩
      dsimp only
      rw [Real.cos_arccos hx.1.le hx.2.le]
      field_simp
  have hi : InjOn (fun θ : ℝ => b*Real.cos θ) (Ioo 0 Real.pi) := fun x hx y hy he =>
    Real.strictAntiOn_cos.injOn ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ (mul_left_cancel₀ hb.ne' he)
  have hs := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f:=fun θ : ℝ => b*Real.cos θ) (f':=fun θ => b*(-Real.sin θ))
    (fun θ _ => ((Real.hasDerivAt_cos θ).const_mul b).hasDerivWithinAt) hi f
  rw [image] at hs
  rw [hs]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [abs_mul,abs_of_pos hb,abs_neg,abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
private theorem disk_section (x y : ℝ) (hx : x∈Ioo (-1:ℝ) 1) :
    ((⟨x,y⟩:ℂ)∈ball (0:ℂ) 1) ↔ y∈Ioo (-Real.sqrt (1-x^2)) (Real.sqrt (1-x^2)) := by
  have hpos : 0<1-x^2 := by
    have h := (sq_lt_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ)≤1)).mpr (abs_lt.mpr hx)
    rw [sq_abs,one_pow] at h
    linarith
  rw [mem_ball,dist_zero_right,←sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1),
    Complex.sq_norm,Complex.normSq_apply,one_pow]
  change x*x+y*y<1 ↔ -_ < y ∧ y < _
  rw [←abs_lt,←sq_lt_sq₀ (abs_nonneg y) (Real.sqrt_nonneg _),sq_abs,Real.sq_sqrt hpos.le]
  constructor <;> intro h <;> nlinarith only [h]
private theorem lintegral_disk_vertical (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ball (0:ℂ) 1, f z) = ∫⁻ x in Ioo (-1:ℝ) 1,
      ∫⁻ y in Ioo (-Real.sqrt (1-x^2)) (Real.sqrt (1-x^2)), f ⟨x,y⟩ := by
  classical
  let D := ball (0:ℂ) 1
  have hh := lintegral_complex_rectangle (univ : Set ℝ) univ MeasurableSet.univ MeasurableSet.univ
    (D.indicator f) (hf.indicator measurableSet_ball)
  have hmk (x y : ℝ) : (x:ℂ)+(y:ℂ)*I=⟨x,y⟩ := (Complex.re_add_im (⟨x,y⟩:ℂ))
  simp only [Set.mem_univ,true_and,Set.ofPred_true,Measure.restrict_univ,hmk] at hh
  rw [←lintegral_indicator measurableSet_ball,hh,←lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases hx : x∈Ioo (-1:ℝ) 1
  · rw [indicator_of_mem hx,←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro y
    by_cases hy : y∈Ioo (-Real.sqrt (1-x^2)) (Real.sqrt (1-x^2))
    · rw [indicator_of_mem hy,indicator_of_mem ((disk_section x y hx).mpr hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (mt (disk_section x y hx).mp hy)]
  · rw [indicator_of_notMem hx]
    have he (y : ℝ) : (⟨x,y⟩:ℂ)∉D := by
      intro h
      have hxy : ‖(⟨x,y⟩:ℂ)‖<1 := by simpa [D,mem_ball] using h
      exact hx (abs_lt.mp ((Complex.abs_re_le_norm (⟨x,y⟩:ℂ)).trans_lt hxy))
    simp only [indicator_of_notMem (he _),lintegral_zero]
def angularDiskPoint (θ φ : ℝ) : ℂ := ⟨Real.cos θ,Real.sin θ*Real.cos φ⟩
theorem lintegral_disk_angles (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ball (0:ℂ) 1, f z) = ∫⁻ θ in Ioo (0:ℝ) Real.pi, ∫⁻ φ in Ioo (0:ℝ) Real.pi,
      ENNReal.ofReal ((Real.sin θ)^2*Real.sin φ)*f (angularDiskPoint θ φ) := by
  rw [lintegral_disk_vertical f hf,lintegral_scaled_cos 1 (by norm_num)]
  simp only [one_mul]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hθs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hroot : Real.sqrt (1-(Real.cos θ)^2)=Real.sin θ := by
    rw [←Real.sin_sq,Real.sqrt_sq hθs.le]
  dsimp only
  rw [hroot,lintegral_scaled_cos _ hθs,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro φ _
  dsimp only
  rw [←mul_assoc,←ENNReal.ofReal_mul hθs.le]
  rw [show Real.sin θ*(Real.sin θ*Real.sin φ)=(Real.sin θ)^2*Real.sin φ by ring]
  rfl
theorem angularDiskWeight_at_point {θ φ : ℝ} (hθ : θ∈Ioo (0:ℝ) Real.pi)
    (hφ : φ∈Ioo (0:ℝ) Real.pi) : angularDiskWeight (angularDiskPoint θ φ)=Real.sin φ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hsq : 1-‖angularDiskPoint θ φ‖^2 = (Real.sin θ*Real.sin φ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change 1-(Real.cos θ*Real.cos θ+(Real.sin θ*Real.cos φ)*(Real.sin θ*Real.cos φ))=_
    linear_combination -(Real.sin_sq_add_cos_sq θ) - (Real.sin θ)^2*(Real.sin_sq_add_cos_sq φ)
  unfold angularDiskWeight
  rw [hsq,Real.sqrt_sq (mul_nonneg hs.le ht.le)]
  change _/Real.sqrt (1-(Real.cos θ)^2)=_
  rw [←Real.sin_sq,Real.sqrt_sq hs.le]
  field_simp
theorem lintegral_weighted_disk_angles (f : ℂ → ℝ) (hf : Measurable f) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z*f z)) =
      ∫⁻ θ in Ioo (0:ℝ) Real.pi, ∫⁻ φ in Ioo (0:ℝ) Real.pi,
        ENNReal.ofReal ((Real.sin θ)^2*(Real.sin φ)^2*f (angularDiskPoint θ φ)) := by
  have hW : Measurable angularDiskWeight := by unfold angularDiskWeight; fun_prop
  rw [lintegral_disk_angles (fun z => ENNReal.ofReal (angularDiskWeight z*f z))
    (ENNReal.measurable_ofReal.comp (hW.mul hf))]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro φ hφ
  dsimp only
  rw [angularDiskWeight_at_point hθ hφ,←ENNReal.ofReal_mul
    (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le)]
  congr 1
  ring
end EHP
end
end
section
noncomputable section
open Complex Real Set MeasureTheory
open scoped ENNReal
namespace EHP
def pairStripDensity (t y θ : ℝ) : ℝ :=
  ‖Complex.sinh ((y:ℂ)+(θ:ℂ)*I)/2‖^2 *
    weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ)
      (ellipticMap ((y:ℂ)+(θ:ℂ)*I))
theorem elliptic_resolvent_section (t η σ y θ : ℝ) (ht : 0<t)
    (hη : ((1+t)/2)*η=(t-1)/2) (hσ : ((1+t)/2)*σ=Real.sqrt t)
    (hun : η^2+σ^2=1) (hy : 0<y) (hθ : θ∈Ioo (0:ℝ) Real.pi) :
    (∫⁻ φ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal
      ((Real.sin θ)^2*(Real.sin φ)^2/(Real.cosh y-(η*Real.cos θ+σ*Real.sin θ*Real.cos φ)))) =
      ENNReal.ofReal (Real.pi*((1+t)/(2*t))*pairStripDensity t y θ) := by
  let k := (1+t)/2
  let d := Real.cosh y-η*Real.cos θ
  let h := σ*Real.sin θ
  let z := ellipticMap ((y:ℂ)+(θ:ℂ)*I)
  let A := ‖z‖+t*‖z-1‖
  let B := ‖((t:ℂ)+1)*z-t‖
  have hk : 0<k := by dsimp [k]; positivity
  have hθs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hσ₀ : 0≤σ := by
    exact nonneg_of_mul_nonneg_right (by rw [hσ]; exact Real.sqrt_nonneg t) hk
  have hh : 0≤h := mul_nonneg hσ₀ hθs.le
  have htriangle : η*Real.cos θ+σ*Real.sin θ≤1 := by
    nlinarith only [hun,Real.sin_sq_add_cos_sq θ,sq_nonneg (η-Real.cos θ),sq_nonneg (σ-Real.sin θ)]
  have hd : |h|<d := by
    rw [abs_of_nonneg hh]
    dsimp only [h,d]
    linarith only [htriangle,Real.one_lt_cosh.mpr hy.ne']
  have hd₀ : 0<d := (abs_nonneg _).trans_lt hd
  have hA : A=k*d := by
    dsimp only [A,z,d]
    rw [(ellipticMap_norms y θ hy).1,(ellipticMap_norms y θ hy).2,mul_sub,←mul_assoc k η,hη]
    dsimp only [k]
    ring
  have hB : 0≤B := norm_nonneg _
  have hzi : 0<z.im := ellipticMap_im_pos (by simpa [ellipticStrip] using And.intro hy hθ)
  have hz₀ : z≠0 := by intro he; simp [he] at hzi
  have hz₁ : z-1≠0 := by intro he; rw [sub_eq_zero.mp he] at hzi; norm_num at hzi
  have hJ : pairStripDensity t y θ=A-B := by
    unfold pairStripDensity
    rw [elliptic_derivative_norm y θ hy]
    exact two_root_weighted_density t z hz₀ hz₁
  have hab : A^2-B^2=t*(Real.sin θ)^2 := elliptic_weighted_norm_identity t y θ hy
  have hkh : (k*h)^2=t*(Real.sin θ)^2 := by
    dsimp only [h]
    rw [←mul_assoc,hσ,mul_pow,Real.sq_sqrt ht.le]
  have hrad : d^2-h^2=(B/k)^2 := by
    rw [div_pow,eq_div_iff (pow_ne_zero 2 hk.ne')]
    rw [hA] at hab
    nlinarith only [hab,hkh]
  have hsqrt : Real.sqrt (d^2-h^2)=B/k := by
    rw [hrad,Real.sqrt_sq (div_nonneg hB hk.le)]
  have hden : 0<d+B/k := add_pos_of_pos_of_nonneg hd₀ (div_nonneg hB hk.le)
  have hdB : d+B/k=(A+B)/k := by rw [hA]; field_simp [hk.ne']
  have hrel : (Real.sin θ)^2/(d+Real.sqrt (d^2-h^2)) =
      ((1+t)/(2*t))*pairStripDensity t y θ := by
    rw [hsqrt,hJ,show (1+t)/(2*t)=k/t by dsimp only [k]; ring]
    symm
    apply (eq_div_iff hden.ne').mpr
    rw [hdB]
    calc
      (k/t)*(A-B)*((A+B)/k) = (A^2-B^2)/t := by field_simp [hk.ne',ht.ne']; ring
      _ = (Real.sin θ)^2 := by rw [hab]; field_simp
  have he (φ : ℝ) : (Real.sin θ)^2*(Real.sin φ)^2/
      (Real.cosh y-(η*Real.cos θ+σ*Real.sin θ*Real.cos φ)) =
      (Real.sin θ)^2*((Real.sin φ)^2/(d-h*Real.cos φ)) := by
    dsimp only [d,h]
    ring
  simp_rw [he,ENNReal.ofReal_mul (sq_nonneg (Real.sin θ))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_sin_sq_div_affine_cos _ _ hd,
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  calc
    _ = Real.pi*((Real.sin θ)^2/(d+Real.sqrt (d^2-h^2))) := by ring
    _ = _ := by rw [hrel]; ring
end EHP
end
end
section
noncomputable section
open Complex Real Set Metric MeasureTheory
open scoped ENNReal
namespace EHP
private theorem disk_integral_pair_section (t η σ y : ℝ) (ht : 0<t)
    (hη : ((1+t)/2)*η=(t-1)/2) (hσ : ((1+t)/2)*σ=Real.sqrt t)
    (hun : η^2+σ^2=1) (hy : 0<y) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z /
      (Real.cosh y-(η*z.re+σ*z.im)))) =
      ENNReal.ofReal (Real.pi*((1+t)/(2*t))) *
        ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (pairStripDensity t y θ) := by
  let f (z : ℂ) := (Real.cosh y-(η*z.re+σ*z.im))⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hh := lintegral_weighted_disk_angles f hf
  simp only [f,←div_eq_mul_inv] at hh
  rw [hh,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  have h := elliptic_resolvent_section t η σ y θ ht hη hσ hun hy hθ
  rw [ENNReal.ofReal_mul (p:=Real.pi*((1+t)/(2*t))) (by positivity)] at h
  simpa only [angularDiskPoint,mul_assoc] using h
private theorem pair_section_comparison (t y : ℝ) (ht : 0<t) (hy : 0<y) :
    (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (pairStripDensity 1 y θ)) ≤
      ENNReal.ofReal ((1+t)/(2*t))*(∫⁻ θ in Ioo (0:ℝ) Real.pi,
        ENNReal.ofReal (pairStripDensity t y θ)) := by
  let η := (t-1)/(1+t)
  let σ := 2*Real.sqrt t/(1+t)
  have h₁ : (1+t)/2*η=(t-1)/2 := by dsimp [η]; field_simp
  have h₂ : (1+t)/2*σ=Real.sqrt t := by dsimp [σ]; field_simp
  have hun : η^2+σ^2=1 := by
    dsimp only [η,σ]
    field_simp
    nlinarith only [Real.sq_sqrt ht.le]
  have hl := disk_integral_pair_section 1 0 1 y (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy
  norm_num only [zero_mul,one_mul,zero_add,show (1+(1:ℝ))/(2*1)=1 by norm_num,mul_one] at hl
  have h := disk_directional_resolvent_minimum (Real.cosh y) η σ (Real.one_lt_cosh.mpr hy.ne') hun
  rw [hl,disk_integral_pair_section t η σ y ht h₁ h₂ hun hy,
    ENNReal.ofReal_mul Real.pi_pos.le,mul_assoc] at h
  let πe := ENNReal.ofReal Real.pi
  have hπ : πe⁻¹*πe=1 := ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos))
    ENNReal.ofReal_ne_top
  have he := mul_le_mul_left h πe⁻¹
  rw [mul_comm _ πe⁻¹,mul_comm _ πe⁻¹,←mul_assoc,←mul_assoc,hπ,one_mul,one_mul] at he
  exact he
private theorem scaled_unit_pair_comparison (t : ℝ) (ht : 0<t) :
    weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![1,1] : Fin 2 → ℝ) ≤
      ENNReal.ofReal ((1+t)/(2*t))*weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
  let J (t y : ℝ) := ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (pairStripDensity t y θ)
  let m := ENNReal.ofReal ((1+t)/(2*t))
  have h : (∫⁻ y in Ioi (0:ℝ), J 1 y) ≤ ∫⁻ y in Ioi (0:ℝ), m*J t y := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    exact pair_section_comparison t y ht hy
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have hrep (q : ℝ) : weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![q,1] : Fin 2 → ℝ) =
      (ENNReal.ofReal Real.pi)⁻¹*(2*∫⁻ y in Ioi (0:ℝ), J q y) := by
    unfold weightedRootEnergy
    rw [←elliptic_pair_energy_integral q]
    rfl
  rw [hrep,hrep]
  change _≤m*_
  calc
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹*(2*(m*∫⁻ y in Ioi (0:ℝ), J t y)) := by gcongr
    _ = _ := by ring
theorem sharp_unit_pair_energy (t : ℝ) (ht : 0<t) :
    ENNReal.ofReal (2*equalPairConstant*t/(1+t)) ≤
      weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
  let m := (1+t)/(2*t)
  let a := 2*t/(1+t)
  have ha : 0<a := by dsimp [a]; positivity
  have ham : a*m=1 := by dsimp [a,m]; field_simp
  have he := scaled_unit_pair_comparison t ht
  have hv : (![1,1] : Fin 2 → ℝ)=fun _ => 1 := by funext j; fin_cases j <;> simp
  rw [hv,equal_pair_root_energy] at he
  simp only [zero_sub,norm_neg,norm_one,mul_one] at he
  change ENNReal.ofReal equalPairConstant≤ENNReal.ofReal m*_ at he
  calc
    _ = ENNReal.ofReal a*ENNReal.ofReal equalPairConstant := by
      rw [←ENNReal.ofReal_mul ha.le]; congr 1; dsimp only [a]; ring
    _ ≤ ENNReal.ofReal a*(ENNReal.ofReal m*_) := by gcongr
    _ = _ := by rw [←mul_assoc,←ENNReal.ofReal_mul ha.le,ham,ENNReal.ofReal_one,one_mul]
theorem sharp_two_atom_root_energy (a b : ℝ) (ha : 0<a) (hb : 0<b) (v w : ℂ) :
    ENNReal.ofReal (2*equalPairConstant*(a*b/(a+b))*‖v-w‖) ≤
      weightedRootEnergy (![v,w] : Fin 2 → ℂ) (![a,b] : Fin 2 → ℝ) := by
  by_cases hw : v=w
  · subst w
    simp
  let t := a/b
  have ht : 0<t := div_pos ha hb
  let d := w-v
  have hd : d≠0 := sub_ne_zero.mpr (Ne.symm hw)
  have hdist : ‖v-w‖=‖d‖ := norm_sub_rev _ _
  have hvec : (![v,w] : Fin 2 → ℂ)=fun j => d*(![0,1] : Fin 2 → ℂ) j+v := by
    funext j; fin_cases j <;> simp [d]
  have hmass : (![a,b] : Fin 2 → ℝ)=fun j => b*(![t,1] : Fin 2 → ℝ) j := by
    funext j; fin_cases j <;> simp [t]; field_simp
  have hscale : b*(2*equalPairConstant*t/(1+t))=2*equalPairConstant*(a*b/(a+b)) := by
    dsimp only [t]
    field_simp [hb.ne',(add_pos ha hb).ne']; ring
  rw [hvec,hmass,weightedRootEnergy_affine _ _ d v hd,weightedRootEnergy_smul _ _ b hb.le,hdist]
  calc
    _ = ENNReal.ofReal ‖d‖*(ENNReal.ofReal b*ENNReal.ofReal (2*equalPairConstant*t/(1+t))) := by
      rw [←ENNReal.ofReal_mul hb.le,←ENNReal.ofReal_mul (norm_nonneg _),hscale,mul_comm]
    _ ≤ _ := by gcongr; exact sharp_unit_pair_energy t ht
end EHP
end
end
