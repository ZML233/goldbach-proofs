import Conjectures.TriangleLogSaving.B05bV2.Mellin

/-! Differentiation on the original half-plane of convergence. -/

noncomputable section
namespace TLSJoin
open Real MeasureTheory Set Filter Topology

def logKernel (s : ℂ) (x : ℝ) := ((f x / log x:ℝ):ℂ) * chi s x
def logInt (s : ℂ) := ∫ x in Ici (2:ℝ), logKernel s x
def source (s : ℂ) := (s-1) * Complex.exp (logInt s)
def halfPlane : Set ℂ := {s : ℂ | 1 < s.re}

theorem half_open : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_re

theorem half_two : (2:ℂ) ∈ halfPlane := by
  change (1:ℝ) < (2:ℂ).re
  norm_num

theorem half_ne_one {s : ℂ} (hs : s ∈ halfPlane) : s ≠ 1 := by
  change 1 < s.re at hs
  rintro rfl
  norm_num at hs

theorem half_ne_rho {s : ℂ} (hs : s ∈ halfPlane) (y : ℝ) : s ≠ rho y := by
  change 1 < s.re at hs
  rintro rfl
  rw [rho_re] at hs
  linarith

theorem source_ne {s : ℂ} (hs : s ∈ halfPlane) : source s ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (half_ne_one hs)) (Complex.exp_ne_zero _)

theorem logKernel_int {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (logKernel s) (Ici 2) := by
  have h := chi_int hs (by norm_num : (0:ℝ)<2)
  have hm : Measurable (fun x => ((f x / log x:ℝ):ℂ)) :=
    Complex.measurable_ofReal.comp (f_meas.div Real.measurable_log)
  refine (h.norm.const_mul (2/log 2)).mono'
    (hm.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have ht : 2 ≤ x := hx
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hxl := Real.log_le_log (by norm_num : (0:ℝ)<2) ht
  rw [logKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (hl.trans_le hxl)]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ (by norm_num) (f_abs x) hl hxl)
    (norm_nonneg _)

theorem logKernel_deriv (s : ℂ) {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (fun z => logKernel z x) (-((f x:ℂ)*chi s x)) s := by
  have hp : 0 < x := by linarith
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hl := Real.log_pos (by linarith : 1 < x)
  have hn' : (log x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  refine ((((hasDerivAt_id' s).neg).const_cpow (.inl hn)).const_mul
    ((f x / log x:ℝ):ℂ)).congr_deriv ?_
  rw [Pi.neg_apply,← Complex.ofReal_log hp.le,Complex.ofReal_div]
  unfold chi
  field_simp

theorem logInt_deriv {s : ℂ} (hs : s ∈ halfPlane) :
    HasDerivAt logInt (-mellin s) s := by
  let σ : ℝ := (s.re+1)/2
  have hs' : 1 < s.re := hs
  have hσ : 1 < σ := by unfold σ; linarith
  have hσs : σ < s.re := by unfold σ; linarith
  let U := {z : ℂ | σ < z.re}
  have hU : U ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσs
  let F' (z : ℂ) (x : ℝ) := -((f x:ℂ)*chi z x)
  let μ := volume.restrict (Ici (2:ℝ))
  have hm : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (logKernel z) μ := by
    filter_upwards [half_open.mem_nhds hs] with z hz using (logKernel_int hz).aestronglyMeasurable
  have hme : AEStronglyMeasurable (F' s) μ := (chi_f_int hs').neg.aestronglyMeasurable
  have hi := chi_f_int (s := (σ:ℂ)) (by simpa using hσ)
  have hb : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖F' z x‖ ≤ ‖(f x:ℂ) * chi (σ:ℂ) x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    intro z hz
    have hx' : (2:ℝ) ≤ x := hx
    have hp : 0 < x := by linarith
    have hz' : σ < z.re := hz
    unfold F'
    rw [norm_neg,norm_mul,norm_mul,chi,chi,
      Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.neg_re,Complex.neg_re,Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (norm_nonneg _)
  have hd : ∀ᵐ x ∂μ, ∀ z ∈ U, HasDerivAt (fun w => logKernel w x) (F' z x) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx using fun z _ => logKernel_deriv z hx
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := logKernel) (F' := F')
    hU hm (logKernel_int hs') hme hb hi.norm hd).2
  unfold F' at hh
  rw [integral_neg] at hh
  exact hh

theorem source_deriv {s : ℂ} (hs : s ∈ halfPlane) :
    HasDerivAt source (source s * (1/(s-1) - mellin s)) s := by
  have hn := sub_ne_zero.mpr (half_ne_one hs)
  refine (((hasDerivAt_id' s).sub_const 1).mul (logInt_deriv hs).cexp).congr_deriv ?_
  unfold source
  field_simp
  ring

end TLSJoin
