import Conjectures.Erdos.P114.M0009
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Erdos.P114.M0525
section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem reciprocal_affine_integral_lower (σ : ℝ) (hσ : 0 ≤ σ) :
    1/(1+σ/2) ≤ ∫ s in (0 : ℝ)..1, 1/(1+σ*s) := by
  let A : ℝ := 1+σ/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      1/A-σ*(s-1/2)/A^2 ≤ 1/(1+σ*s) := by
    have hs0 := hs.1
    have hD : 0 < 1+σ*s := by positivity
    have he : 1/(1+σ*s)-(1/A-σ*(s-1/2)/A^2) =
        (σ*(s-1/2))^2/(A^2*(1+σ*s)) := by
      field_simp [hA.ne', hD.ne']
      dsimp [A]
      ring
    have hh : 0 ≤ 1/(1+σ*s)-(1/A-σ*(s-1/2)/A^2) := by
      rw [he]
      positivity
    linarith
  have hf : IntervalIntegrable (fun s : ℝ => 1/A-σ*(s-1/2)/A^2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hg : IntervalIntegrable (fun s : ℝ => 1/(1+σ*s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (show ContinuousOn (fun s : ℝ => 1+σ*s) (uIcc 0 1) from (show Continuous (fun s : ℝ => 1+σ*s) by fun_prop).continuousOn)
    intro s hs
    change 1+σ*s ≠ 0
    have hs0 : 0 ≤ s := (show s ∈ Icc (0 : ℝ) 1 by simpa using hs).1
    positivity
  have hm := intervalIntegral.integral_mono_on zero_le_one hf hg hpoint
  have he : (∫ s in (0 : ℝ)..1, 1/A-σ*(s-1/2)/A^2) = 1/A := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      integral_id, intervalIntegral.integral_const]
    norm_num
  rw [he] at hm
  exact hm
theorem exp_neg_image_positive :
    (fun y : ℝ => Real.exp (-y)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext s
  constructor
  · rintro ⟨y,hy,rfl⟩
    change 0 < y at hy
    exact ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
  · rintro ⟨hs0,hs1⟩
    refine ⟨-Real.log s, neg_pos.mpr (Real.log_neg hs0 hs1), ?_⟩
    simp [Real.exp_log hs0]
theorem lintegral_exponential_denominator_lower (σ : ℝ) (hσ : 0 ≤ σ) :
    ENNReal.ofReal (1/(1+σ/2)) ≤
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1/(Real.exp y+σ)) := by
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
    simpa using! (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
  have hi : InjOn (fun y : ℝ => Real.exp (-y)) (Ioi (0 : ℝ)) :=
    (Real.exp_injective.comp neg_injective).injOn
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun y _ => (hd y).hasDerivWithinAt) hi (fun s : ℝ => ENNReal.ofReal (1/(1+σ*s)))
  rw [exp_neg_image_positive] at hsub
  have hpoint (y : ℝ) : ENNReal.ofReal |-Real.exp (-y)| *
      ENNReal.ofReal (1/(1+σ*Real.exp (-y))) =
        ENNReal.ofReal (1/(Real.exp y+σ)) := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [Real.exp_neg]
    field_simp
  simp_rw [hpoint] at hsub
  rw [← hsub]
  have hg : IntegrableOn (fun s : ℝ => 1/(1+σ*s)) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.integrableOn_Icc
    apply continuousOn_const.div (show ContinuousOn (fun s : ℝ => 1+σ*s) (Icc 0 1) from (show Continuous (fun s : ℝ => 1+σ*s) by fun_prop).continuousOn)
    intro s hs
    change 1+σ*s ≠ 0
    have hs0 := hs.1
    positivity
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hg (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact div_nonneg (by norm_num) (by have hs0 := hs.1; positivity)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact ENNReal.ofReal_le_ofReal (reciprocal_affine_integral_lower σ hσ)
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem affine_cos_pos (a b θ : ℝ) (hab : |b| < a) : 0 < a-b*Real.cos θ := by
  have h : b*Real.cos θ ≤ |b| := calc
    _ ≤ |b*Real.cos θ| := le_abs_self _
    _ = |b| * |Real.cos θ| := abs_mul _ _
    _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
    _ = _ := mul_one _
  linarith
theorem lintegral_inv_affine_cos (a b : ℝ) (hab : |b| < a) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (1/(a-b*Real.cos θ))) =
      ENNReal.ofReal (Real.pi/Real.sqrt (a^2-b^2)) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hm : 0 < a-b := by linarith [le_abs_self b]
  have hp : 0 < a+b := by linarith [neg_abs_le b]
  rw [lintegral_arctan_double]
  have hc (x : ℝ) : Real.cos (2*Real.arctan x) = (1-x^2)/(1+x^2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
    ring
  have he (x : ℝ) : (2/(1+x^2))*(1/(a-b*Real.cos (2*Real.arctan x))) =
      2*(1/((a-b)+(a+b)*x^2)) := by
    rw [hc]
    have hD : (a-b)+(a+b)*x^2 ≠ 0 := by positivity
    have hq : a-b*((1-x^2)/(1+x^2)) = ((a-b)+(a+b)*x^2)/(1+x^2) := by
      field_simp
      ring
    rw [hq, one_div_div]
    field_simp [hD]
  have hpoint (x : ℝ) : ENNReal.ofReal (2/(1+x^2))*
      ENNReal.ofReal (1/(a-b*Real.cos (2*Real.arctan x))) =
      ENNReal.ofReal 2 * ENNReal.ofReal (1/((a-b)+(a+b)*x^2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), he, ENNReal.ofReal_mul (by norm_num)]
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_inv_positive_quadratic _ _ hm hp,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (a-b)*(a+b)=a^2-b^2 by ring]
  congr 1
  ring
theorem integral_inv_affine_cos (a b : ℝ) (hab : |b| < a) :
    (∫ θ in (0 : ℝ)..Real.pi, 1/(a-b*Real.cos θ)) =
      Real.pi/Real.sqrt (a^2-b^2) := by
  have hc : Continuous (fun θ : ℝ => 1/(a-b*Real.cos θ)) :=
    continuous_const.div (show Continuous (fun θ : ℝ => a-b*Real.cos θ) by fun_prop) (fun θ => (affine_cos_pos a b θ hab).ne')
  have hi := hc.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
  have h := lintegral_inv_affine_cos a b hab
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
      (fun θ => (one_div_pos.mpr (affine_cos_pos a b θ hab)).le))] at h
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun θ =>
    (one_div_pos.mpr (affine_cos_pos a b θ hab)).le)),
    ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le] at ht
  exact ht
theorem integral_sin_sq_div_affine_cos (a b : ℝ) (hab : |b| < a) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ)^2/(a-b*Real.cos θ)) =
      Real.pi/(a+Real.sqrt (a^2-b^2)) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [intervalIntegral.integral_div, integral_sin_sq, Real.sqrt_sq ha.le]
    simp
    ring
  let d : ℝ := Real.sqrt (a^2-b^2)
  have hd2 : d^2 = a^2-b^2 := Real.sq_sqrt (by nlinarith [sq_abs b, abs_nonneg b])
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith [sq_abs b, abs_nonneg b])
  have hden := affine_cos_pos a b
  have hc : Continuous (fun θ : ℝ => 1/(a-b*Real.cos θ)) :=
    continuous_const.div (show Continuous (fun θ : ℝ => a-b*Real.cos θ) by fun_prop) (fun θ => (hden θ hab).ne')
  have hi := hc.intervalIntegrable (μ := volume) (0 : ℝ) Real.pi
  have hpt (θ : ℝ) : b^2*((Real.sin θ)^2/(a-b*Real.cos θ)) =
      (a+b*Real.cos θ) - d^2*(1/(a-b*Real.cos θ)) := by
    rw [hd2]
    field_simp [(hden θ hab).ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hInt : b^2*(∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ)^2/(a-b*Real.cos θ)) =
      Real.pi*(a-d) := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (hi.const_mul _), intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_cos, integral_inv_affine_cos a b hab]
    change (Real.pi-0)*a+b*(Real.sin Real.pi-Real.sin 0)-d^2*(Real.pi/d) = _
    simp only [Real.sin_pi, Real.sin_zero, sub_zero, mul_zero, add_zero]
    field_simp
  have had : a-d ≠ 0 := by
    intro he
    have : a = d := sub_eq_zero.mp he
    rw [this] at hd2
    have : b^2 = 0 := by linarith
    exact hb (sq_eq_zero_iff.mp this)
  apply (eq_div_iff (ne_of_gt (add_pos ha hd))).mpr
  apply mul_left_cancel₀ had
  calc
    _ = b^2*(∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ)^2/(a-b*Real.cos θ)) := by
      have he : (a-d)*(a+d) = b^2 := by nlinarith
      rw [mul_comm (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ)^2/(a-b*Real.cos θ)), ← mul_assoc, he]
    _ = _ := by rw [hInt]; ring
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem lintegral_sin_sq_div_affine_cos (a b : ℝ) (hab : |b| < a) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal ((Real.sin θ)^2/(a-b*Real.cos θ))) =
        ENNReal.ofReal (Real.pi/(a+Real.sqrt (a^2-b^2))) := by
  have hc : Continuous (fun θ : ℝ => (Real.sin θ)^2/(a-b*Real.cos θ)) :=
    (show Continuous (fun θ : ℝ => (Real.sin θ)^2) from by fun_prop).div
      (by fun_prop) (fun θ => (affine_cos_pos a b θ hab).ne')
  have hi := hc.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
      (fun θ => div_nonneg (sq_nonneg _) (affine_cos_pos a b θ hab).le)),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin_sq_div_affine_cos a b hab]
theorem elliptic_cosine_denominator (t y : ℝ) (ht : 0 < t) :
    |t-1| < (1+t)*Real.cosh y := by
  have h : |t-1| < 1+t := abs_lt.mpr (by constructor <;> linarith)
  exact h.trans_le (by nlinarith [Real.one_le_cosh y])
theorem elliptic_sqrt_denominator_upper (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    (1+t)*Real.cosh y +
      Real.sqrt (((1+t)*Real.cosh y)^2-(t-1)^2) ≤
        (1+t)*Real.exp y+2*Real.sqrt t := by
  have hs : 0 ≤ Real.sinh y := (Real.sinh_pos_iff.mpr hy).le
  have hsq := Real.sq_sqrt ht.le
  have hc := Real.cosh_sq_sub_sinh_sq y
  have hu : Real.sqrt (((1+t)*Real.cosh y)^2-(t-1)^2) ≤
      (1+t)*Real.sinh y+2*Real.sqrt t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have he : ((1+t)*Real.sinh y+2*Real.sqrt t)^2 -
        (((1+t)*Real.cosh y)^2-(t-1)^2) =
          4*(1+t)*Real.sinh y*Real.sqrt t := by
      linear_combination 4*hsq - (1+t)^2*hc
    have hh : 0 ≤ 4*(1+t)*Real.sinh y*Real.sqrt t := by positivity
    linarith
  calc
    _ ≤ (1+t)*Real.cosh y+((1+t)*Real.sinh y+2*Real.sqrt t) := by linarith
    _ = _ := by rw [← Real.cosh_add_sinh]; ring
theorem elliptic_inner_integral_lower (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    ENNReal.ofReal (t*Real.pi/(1+t)) *
        ENNReal.ofReal (1/(Real.exp y+2*Real.sqrt t/(1+t))) ≤
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (t*(Real.sin θ)^2 /
          ((1+t)*Real.cosh y+(1-t)*Real.cos θ)) := by
  have hab := elliptic_cosine_denominator t y ht
  have he (θ : ℝ) :
      t*(Real.sin θ)^2/((1+t)*Real.cosh y+(1-t)*Real.cos θ) =
        t*((Real.sin θ)^2/((1+t)*Real.cosh y-(t-1)*Real.cos θ)) := by ring
  simp_rw [he, ENNReal.ofReal_mul ht.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sin_sq_div_affine_cos _ _ hab,
    ← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ t*Real.pi/(1+t))]
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < (1+t)*Real.cosh y+
      Real.sqrt (((1+t)*Real.cosh y)^2-(t-1)^2) := by
    have hc := Real.cosh_pos y
    positivity
  have hbound := div_le_div_of_nonneg_left (by positivity : 0 ≤ t*Real.pi) hd
    (elliptic_sqrt_denominator_upper t y ht hy)
  have ht1 : 1+t ≠ 0 := by positivity
  have he2 : (t*Real.pi/(1+t))*(1/(Real.exp y+2*Real.sqrt t/(1+t))) =
      t*Real.pi/((1+t)*Real.exp y+2*Real.sqrt t) := by
    field_simp
  rw [he2]
  simpa only [mul_div_assoc] using hbound
theorem elliptic_double_integral_lower (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal (t*Real.pi/(1+t+Real.sqrt t)) ≤
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (t*(Real.sin θ)^2 /
          ((1+t)*Real.cosh y+(1-t)*Real.cos θ)) := by
  let σ : ℝ := 2*Real.sqrt t/(1+t)
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hm := lintegral_mono_ae (μ := volume.restrict (Ioi (0 : ℝ))) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact elliptic_inner_integral_lower t y ht hy)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hm
  have hbase := lintegral_exponential_denominator_lower σ hσ
  have hscale : ENNReal.ofReal (t*Real.pi/(1+t)) * ENNReal.ofReal (1/(1+σ/2)) ≤
      ENNReal.ofReal (t*Real.pi/(1+t)) *
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1/(Real.exp y+σ)) := by
    simpa only [mul_comm] using mul_le_mul_left hbase (ENNReal.ofReal (t*Real.pi/(1+t)))
  have htotal := le_trans hscale hm
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t*Real.pi/(1+t))] at htotal
  have he : (t*Real.pi/(1+t))*(1/(1+σ/2)) = t*Real.pi/(1+t+Real.sqrt t) := by
    dsimp [σ]
    have ht1 : 1+t ≠ 0 := by positivity
    field_simp
  rwa [he] at htotal
end EHP
end
end
