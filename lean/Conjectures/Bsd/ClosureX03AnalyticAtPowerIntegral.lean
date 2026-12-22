import Mathlib

namespace PowerEnvelope

lemma bound (t : ℝ) (z s : ℂ) (hz : z ∈ Metric.ball s 1) :
    ‖Complex.exp (t*z) * t‖ ≤ ‖Complex.exp (t*(s+2))‖ + ‖Complex.exp (t*(s-2))‖ := by
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have h := (Complex.abs_re_le_norm (z-s)).trans hz.le
  rw [Complex.sub_re,abs_le] at h
  simp only [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.sub_re,
    show (2:ℂ).re = 2 by norm_num]
  calc
    _ ≤ Real.exp (t*z.re) * Real.exp |t| := by
      gcongr
      linarith [Real.add_one_le_exp |t|]
    _ = Real.exp (t*z.re + |t|) := (Real.exp_add ..).symm
    _ ≤ _ := by
      rcases le_total 0 t with hp|hp
      · refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
        rw [Real.exp_le_exp,abs_of_nonneg hp]
        nlinarith
      · refine le_add_of_nonneg_of_le (Real.exp_pos _).le ?_
        rw [Real.exp_le_exp,abs_of_nonpos hp]
        nlinarith

open MeasureTheory
lemma entire {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : Measurable g) (f : X → ℂ)
    (hi : ∀ s : ℂ, Integrable (fun x => f x * Complex.exp (g x*s)) μ) :
    Differentiable ℂ (fun s : ℂ => ∫ x, f x * Complex.exp (g x*s) ∂μ) := by
  let F := fun (s : ℂ) x => f x * Complex.exp (g x*s)
  let G := fun (s : ℂ) x => F s x * g x
  intro s
  have m : AEStronglyMeasurable (G s) μ :=
    (hi s).aestronglyMeasurable.mul (show Measurable (fun x => (g x : ℂ)) by fun_prop).aestronglyMeasurable
  have a : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s 1,
      ‖G z x‖ ≤ ‖F (s+2) x‖ + ‖F (s-2) x‖ := by
    refine Filter.Eventually.of_forall fun x z hz => ?_
    dsimp [G,F]
    rw [mul_assoc,norm_mul,norm_mul (f x),norm_mul (f x),← mul_add]
    exact mul_le_mul_of_nonneg_left (bound (g x) z s hz) (norm_nonneg _)
  have b : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s 1, HasDerivAt (fun w => F w x) (G z x) z := by
    refine Filter.Eventually.of_forall fun x z _ => ?_
    simpa [F,G,mul_assoc] using
      (((hasDerivAt_id' z).const_mul (g x : ℂ)).cexp.const_mul (f x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (bound:=fun x => ‖F (s+2) x‖+‖F (s-2) x‖)
    (Metric.ball_mem_nhds s zero_lt_one)
    (Filter.Eventually.of_forall fun z => (hi z).aestronglyMeasurable)
    (hi s) m a ((hi _).norm.add (hi _).norm) b).2.differentiableAt

end PowerEnvelope

theorem Conjectures.Bsd.ClosureX03AnalyticAtPowerIntegral : (by classical exact (∀ {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X} (m : X → ℝ), Measurable m →
  (∀ x, 0 < m x) → ∀ (f : X → ℂ), (∀ s : ℂ, MeasureTheory.Integrable (fun x => f x * (m x : ℂ) ^ s) μ) →
  ∀ (s : ℂ), AnalyticAt ℂ (fun s : ℂ => ∫ x, f x * (m x : ℂ) ^ s ∂μ) s)) := by
  intro X _ μ m hm hp f hi s
  have cp (x : X) (z : ℂ) : (m x : ℂ)^z = Complex.exp ((Real.log (m x) : ℂ)*z) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hp x).ne'),Complex.ofReal_log (hp x).le]
  simp only [cp] at hi ⊢
  exact (PowerEnvelope.entire (μ:=μ) hm.log f hi).analyticAt s
