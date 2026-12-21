import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Anal
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.B16Twist

noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical Real
namespace SM4

abbrev U : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

private lemma phase_polar (x : ℝ) (A : ℂ) :
    e x * A = (‖A‖ : ℂ) * e (A.arg + x) := by
  unfold e
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_assoc,
    mul_comm Complex.I (A.arg : ℂ), Complex.norm_mul_exp_arg_mul_I, mul_comm]

lemma phase_re (x : ℝ) (A : ℂ) :
    (e x * A).re = ‖A‖ * Real.cos (A.arg + x) := by
  rw [phase_polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold e
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

private lemma phase_sin_arc (t v : ℝ) (ht : |t| ≤ π) (hv : 0 < v) (hv' : v < |t|) :
    Real.sin (v - max t 0) * Real.sin (t + (v - max t 0)) < 0 := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht hv'
    rw [max_eq_left h]
    exact mul_neg_of_neg_of_pos
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [abs_of_nonpos h] at ht hv'
    rw [max_eq_right h]
    exact mul_neg_of_pos_of_neg
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

private lemma phase_arc (A C : ℂ) (hA : A ≠ 0) (hC : C ≠ 0) (x : ℝ)
    (hx : 0 < x) (hx' : x < |C.arg|) :
    let θ := π / 2 - max C.arg 0 - A.arg + x
    (e θ * A).re * (e θ * (A * C)).re < 0 := by
  intro θ
  have hθ : A.arg + θ = (x - max C.arg 0) + π / 2 := by unfold θ; ring
  rw [← mul_assoc (e θ) A C, phase_polar θ A, mul_assoc (‖A‖ : ℂ),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re (‖A‖ : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    phase_re, hθ, ← add_assoc, Real.cos_add_pi_div_two]
  have he : (e (x - max C.arg 0 + π / 2)).re = -Real.sin (x - max C.arg 0) := by
    unfold e
    rw [mul_comm, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two]
  rw [he]
  have hh := mul_neg_of_pos_of_neg
    (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hA)) (norm_pos_iff.mpr hC))
    (phase_sin_arc _ _ (Complex.abs_arg_le_pi C) hx hx')
  convert hh using 1
  ring

theorem phase_opposite_arg (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    |(B / A).arg| / (2 * π) ≤
      U.real {u | (e (2 * π * u) * A).re * (e (2 * π * u) * B).re < 0} := by
  let C := B / A
  let d := |C.arg| / (2 * π)
  let b := (π / 2 - max C.arg 0 - A.arg) / (2 * π)
  let E := {u : ℝ | (e (2 * π * u) * A).re * (e (2 * π * u) * B).re < 0}
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * π)).mpr
    linarith [Complex.abs_arg_le_pi C, Real.pi_pos]
  have hvol : U.real (Set.Ioo 0 d) = d := by
    have hs : Set.Ioo 0 d ⊆ Set.Icc (0:ℝ) 1 := fun _ hx => ⟨hx.1.le, hx.2.le.trans hd'⟩
    rw [measureReal_def, U, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left hs, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hd]
  have hm : MeasurableSet E := by
    unfold E e
    apply measurableSet_lt <;> fun_prop
  have hrot : U ((fun u : ℝ => Int.fract (b + u)) ⁻¹' E) = U E := by
    have hp := Am16Twist.rotate_one_mp b
    exact (Measure.map_apply hp.measurable hm).symm.trans (congrArg (fun m : Measure ℝ => m E) hp.map_eq)
  change d ≤ U.real E
  rw [← hvol, measureReal_def, measureReal_def, ← hrot]
  apply ENNReal.toReal_mono (by unfold U; finiteness)
  apply measure_mono
  intro u hu
  change (e (2 * π * Int.fract (b + u)) * A).re * (e (2 * π * Int.fract (b + u)) * B).re < 0
  have hf : e (2 * π * Int.fract (b + u)) = e (2 * π * (b + u)) := by
    simpa only [sub_zero] using Am16Twist.e_fract_sub (b + u) 0
  have hb : 2 * π * (b + u) = π / 2 - max C.arg 0 - A.arg + 2 * π * u := by
    unfold b
    rw [mul_add, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  have hx := (lt_div_iff₀ (by positivity : 0 < 2 * π)).mp hu.2
  rw [mul_comm u] at hx
  have hh := phase_arc A C hA (div_ne_zero hB hA) (2 * π * u)
    (mul_pos (by positivity) hu.1) hx
  rw [show A * C = B from mul_div_cancel₀ B hA] at hh
  rw [hf, hb]
  exact hh

theorem phase_opposite (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    |(B / A).im| / (10 * ‖B / A‖) ≤
      U.real {u | (e (2 * π * u) * A).re * (e (2 * π * u) * B).re < 0} := by
  refine le_trans ?_ (phase_opposite_arg A B hA hB)
  have hs : |Real.sin (B / A).arg| ≤ |(B / A).arg| := Real.abs_sin_le_abs
  rw [Complex.sin_arg, abs_div, abs_norm] at hs
  rw [div_mul_eq_div_div_swap]
  exact (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 10)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith [Real.pi_lt_four]))

lemma phase_js_norm (A : ℂ) (hA : A ≠ 0) (u : ℝ) :
    ‖jsPhase A.arg 0 u‖ = 2 * (|(e (2 * π * u) * A).re| / ‖A‖) := by
  rw [jsPhase, zero_add, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), phase_re, abs_mul, abs_norm,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hA)]

theorem phase_re_ae_ne_zero (A : ℂ) (hA : A ≠ 0) :
    ∀ᵐ u ∂U, (e (2 * π * u) * A).re ≠ 0 := by
  filter_upwards [jsPhase_ae_ne_zero A.arg 0] with u hu
  intro hz
  apply hu
  rw [← norm_eq_zero, phase_js_norm A hA, hz, abs_zero, zero_div, mul_zero]

private lemma phase_log_double (r : ℝ) :
    (max 0 (-Real.log r))^2 ≤ 2 + 2 * (max 0 (-Real.log (2*r)))^2 := by
  by_cases hr : r = 0
  · simp [hr]
  let v := max 0 (-Real.log (2*r))
  have hv : 0 ≤ v := le_max_left _ _
  have h : max 0 (-Real.log r) ≤ 1 + v := by
    refine max_le (by linarith) ?_
    have hx : -Real.log (2*r) ≤ v := le_max_right _ _
    rw [Real.log_mul (by norm_num) hr] at hx
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans
    (show (1 + v)^2 ≤ 2 + 2 * v^2 by nlinarith [sq_nonneg (1 - v)])

theorem phase_logNeg_sq (A : ℂ) (hA : A ≠ 0) :
    Integrable (fun u => (max 0 (-Real.log (|(e (2 * π * u) * A).re| / ‖A‖)))^2) U ∧
    (∫ u, (max 0 (-Real.log (|(e (2 * π * u) * A).re| / ‖A‖)))^2 ∂U) ≤ 66 := by
  have : IsProbabilityMeasure U := by
    constructor
    simp [U, Real.volume_Icc]
  let f := fun u : ℝ => (max 0 (-Real.log (|(e (2 * π * u) * A).re| / ‖A‖)))^2
  let g := fun u : ℝ => (max 0 (-Real.log ‖jsPhase A.arg 0 u‖))^2
  obtain ⟨hg, hb⟩ : Integrable g U ∧ (∫ u, g u ∂U) ≤ 32 := jsPhase_logNeg_sq A.arg 0
  have hle (u : ℝ) : f u ≤ 2 + 2 * g u := by
    unfold f g
    rw [phase_js_norm A hA]
    exact phase_log_double _
  have hi : Integrable (fun u => 2 + 2 * g u) U :=
    (integrable_const _).add (hg.const_mul _)
  have hf : Integrable f U := by
    refine hi.mono' (show Measurable f by unfold f e; fun_prop).aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f u from sq_nonneg _)]
      exact hle u
  refine ⟨hf, (integral_mono hf hi hle).trans ?_⟩
  rw [integral_add (integrable_const _) (hg.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul]
  linarith

theorem phase_logNeg_sq_le (A : ℂ) (hA : A ≠ 0) :
    (∫ u, (max 0 (-Real.log (|(e (2 * π * u) * A).re| / ‖A‖)))^2 ∂U) ≤ 1000 :=
  (phase_logNeg_sq A hA).2.trans (by norm_num)

end SM4
end
