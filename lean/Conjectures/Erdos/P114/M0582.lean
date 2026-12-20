import Conjectures.Erdos.P114.M0523
import Mathlib.Algebra.QuadraticDiscriminant
import Conjectures.Erdos.P114.M0246
import Conjectures.Erdos.P114.M0541
import Conjectures.Erdos.P114.M0529
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def realQuadraticZeroCount (a b c : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | a * (x * x) + b * x + c = 0}.encard : ℝ≥0∞)
theorem realQuadraticZeroCount_discrim_neg (a b c : ℝ)
    (hd : discrim a b c < 0) : realQuadraticZeroCount a b c = 0 := by
  have he : {x : ℝ | a * (x * x) + b * x + c = 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := discrim_eq_sq_of_quadratic_eq_zero hx
    exact (not_le_of_gt hd) (hh ▸ sq_nonneg _)
  simp [realQuadraticZeroCount, he]
theorem realQuadraticZeroCount_discrim_pos (a b c : ℝ)
    (ha : a ≠ 0) (hd : 0 < discrim a b c) :
    realQuadraticZeroCount a b c = 2 := by
  let d := Real.sqrt (discrim a b c)
  have hdp : 0 < d := Real.sqrt_pos.mpr hd
  have hsq : discrim a b c = d * d := by
    simpa only [sq] using (Real.sq_sqrt hd.le).symm
  have he : {x : ℝ | a * (x * x) + b * x + c = 0} =
      {(-b + d) / (2 * a), (-b - d) / (2 * a)} := by
    ext x
    simp only [Set.mem_ofPred_eq, quadratic_eq_zero_iff ha hsq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hne : (-b + d) / (2 * a) ≠ (-b - d) / (2 * a) := by
    intro hh
    have heq := (div_left_inj₀ (mul_ne_zero (by norm_num) ha)).mp hh
    linarith
  simp only [realQuadraticZeroCount, he, Set.encard_pair hne]
  norm_num
theorem realQuadraticZeroCount_ae_parameter (a b c : ℝ) (ha : a ≠ 0)
    (hab : a ^ 2 + b ^ 2 = 1) :
    ∀ᵐ h : ℝ,
      (2 : ℝ≥0∞) - realQuadraticZeroCount a (2 * b * h) (c - a * h ^ 2) =
        (Ioo (-Real.sqrt (a * c)) (Real.sqrt (a * c))).indicator
          (fun _ => (2 : ℝ≥0∞)) h := by
  have hex : ({h : ℝ | h ^ 2 = a * c} : Set ℝ).Finite := by
    apply (show ({h : ℝ | (Polynomial.X ^ 2 - Polynomial.C (a*c) : ℝ[X]).IsRoot h} :
      Set ℝ).Finite from Polynomial.finite_setOfPred_isRoot (by
        intro he
        have hh := congrArg (fun Q : ℝ[X] => Q.coeff 2) he
        norm_num at hh)).subset
    intro h hh
    simpa using sub_eq_zero.mpr hh
  have hae : ∀ᵐ h : ℝ, h ^ 2 ≠ a * c := by
    rw [ae_iff]
    simpa using hex.measure_zero volume
  filter_upwards [hae] with h hh
  have he : discrim a (2*b*h) (c-a*h^2) = 4 * (h^2-a*c) := by
    unfold discrim
    nlinarith [hab]
  by_cases hk : 0 < a*c
  · have hs : (Real.sqrt (a*c))^2 = a*c := Real.sq_sqrt hk.le
    have hsp : 0 < Real.sqrt (a*c) := Real.sqrt_pos.mpr hk
    by_cases hl : h^2 < a*c
    · have hi : h ∈ Ioo (-Real.sqrt (a*c)) (Real.sqrt (a*c)) := by
        constructor <;> nlinarith [sq_nonneg (h + Real.sqrt (a*c)),
          sq_nonneg (h - Real.sqrt (a*c))]
      rw [realQuadraticZeroCount_discrim_neg a _ _ (by rw [he]; linarith),
        Set.indicator_of_mem hi]
      simp
    · have hi : h ∉ Ioo (-Real.sqrt (a*c)) (Real.sqrt (a*c)) := by
        intro hi
        nlinarith [hi.1, hi.2, mul_pos (sub_pos.mpr hi.2) (sub_pos.mpr hi.1)]
      rw [realQuadraticZeroCount_discrim_pos a _ _ ha (by rw [he]; rcases lt_or_gt_of_ne hh with hlt | hgt <;> linarith),
        Set.indicator_of_notMem hi]
      simp
  · have hs : Real.sqrt (a*c) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hk)
    rw [hs, neg_zero, Set.Ioo_self, Set.indicator_empty]
    rw [realQuadraticZeroCount_discrim_pos a _ _ ha (by
      rw [he]
      rcases lt_or_gt_of_ne hh with hl | hg <;> linarith [sq_nonneg h])]
    simp
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem realQuadraticZeroCount_missing_integral (a b c : ℝ) (ha : a ≠ 0)
    (hab : a^2 + b^2 = 1) :
    (∫⁻ h : ℝ, (2 : ℝ≥0∞) -
      realQuadraticZeroCount a (2*b*h) (c-a*h^2)) =
        ENNReal.ofReal (4 * Real.sqrt (a*c)) := by
  rw [lintegral_congr_ae (realQuadraticZeroCount_ae_parameter a b c ha hab),
    lintegral_indicator measurableSet_Ioo, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [show Real.sqrt (a*c) - -Real.sqrt (a*c) = 2 * Real.sqrt (a*c) by ring]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  norm_num
  ring
theorem quadratic_angular_count (A : ℂ) (φ θ h : ℝ) :
    polynomialAngularCount (X^2 + C A) φ θ h =
      realQuadraticZeroCount (Real.sin (2*θ-φ))
        (2 * Real.cos (2*θ-φ) * h)
        ((Complex.exp (-(φ:ℂ)*Complex.I)*A).im -
          Real.sin (2*θ-φ)*h^2) := by
  have he : Complex.exp (-(φ:ℂ)*Complex.I) *
      (Complex.exp ((θ:ℂ)*Complex.I))^2 =
      Complex.exp (((2*θ-φ:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hv (x : ℝ) :
      (Complex.exp (-(φ:ℂ)*Complex.I) *
        (X^2 + C A).eval (Complex.exp ((θ:ℂ)*Complex.I) *
          ((x:ℂ)+(h:ℂ)*Complex.I))).im =
        Real.sin (2*θ-φ) * (x*x) + (2*Real.cos (2*θ-φ)*h)*x +
          ((Complex.exp (-(φ:ℂ)*Complex.I)*A).im - Real.sin (2*θ-φ)*h^2) := by
    simp only [eval_add, eval_pow, eval_X, eval_C]
    have hp : Complex.exp (-(φ:ℂ)*Complex.I) *
        ((Complex.exp ((θ:ℂ)*Complex.I) * ((x:ℂ)+(h:ℂ)*Complex.I))^2 + A) =
        Complex.exp (((2*θ-φ:ℝ):ℂ)*Complex.I) * ((x:ℂ)+(h:ℂ)*Complex.I)^2 +
          Complex.exp (-(φ:ℂ)*Complex.I)*A := by
      calc
        _ = (Complex.exp (-(φ:ℂ)*Complex.I) *
          (Complex.exp ((θ:ℂ)*Complex.I))^2) * ((x:ℂ)+(h:ℂ)*Complex.I)^2 +
            Complex.exp (-(φ:ℂ)*Complex.I)*A := by ring
        _ = _ := by rw [he]
    rw [hp]
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.exp_im, Complex.exp_re]
    ring
  unfold polynomialAngularCount targetAngleCount realQuadraticZeroCount
  simp_rw [hv]
theorem quadratic_angular_missing_integral (A : ℂ) (φ θ : ℝ)
    (hθ : Real.sin (2*θ-φ) ≠ 0) :
    (∫⁻ h : ℝ, (2 : ℝ≥0∞) -
      polynomialAngularCount (X^2 + C A) φ θ h) =
      ENNReal.ofReal (4 * Real.sqrt
        (Real.sin (2*θ-φ) * (Complex.exp (-(φ:ℂ)*Complex.I)*A).im)) := by
  simp_rw [quadratic_angular_count]
  exact realQuadraticZeroCount_missing_integral _ _ _ hθ
    (Real.sin_sq_add_cos_sq _)
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem quadratic_affineLineDeficit (A : ℂ) (φ : ℝ) :
    affineLineDeficit (X^2 + C A) 0 (Complex.exp ((φ:ℂ)*Complex.I)) =
      sineRootIntegral * Real.sqrt |(Complex.exp (-(φ:ℂ)*Complex.I)*A).im| := by
  have hp : (X^2 + C A : ℂ[X]).Monic := monic_X_pow_add_C _ (by decide)
  have hn : 0 < (X^2 + C A : ℂ[X]).natDegree := by rw [natDegree_X_pow_add_C]; decide
  have hu : ‖Complex.exp ((φ:ℂ)*Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hae : ∀ᵐ θ : ℝ, Real.sin (2*θ-φ) ≠ 0 := by
    rw [ae_iff]
    simpa [sub_eq_add_neg] using (countable_sine_zero_directions 2 (by decide) (-φ)).measure_zero volume
  have hi :
      ENNReal.ofReal (2 * affineLineDeficit (X^2 + C A) 0
        (Complex.exp ((φ:ℂ)*Complex.I))) =
      ENNReal.ofReal (2*sineRootIntegral *
        Real.sqrt |(Complex.exp (-(φ:ℂ)*Complex.I)*A).im|) := by
    rw [affineLineDeficit_crofton _ hp hn _ _ hu, natDegree_X_pow_add_C]
    calc
      _ = ∫⁻ θ in Icc (0:ℝ) Real.pi,
          ENNReal.ofReal (4 * Real.sqrt (Real.sin (2*θ-φ) *
            (Complex.exp (-(φ:ℂ)*Complex.I)*A).im)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hae] with θ hθ
        simp_rw [← polynomialAngularCount_eq_intersections]
        exact quadratic_angular_missing_integral A φ θ hθ
      _ = _ := by
        simpa only [mul_comm] using lintegral_sqrt_sin_product
          (Complex.exp (-(φ:ℂ)*Complex.I)*A).im φ
  have hd := affineLineDeficit_nonneg (X^2 + C A) hp hn 0 _ hu
  have hI := sineRootIntegral_nonneg
  have he := congrArg ENNReal.toReal hi
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at he
  linarith
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def equalPairConstant : ℝ := sineRootIntegral ^ 2 / (2*Real.pi)
theorem equalPairConstant_nonneg : 0 ≤ equalPairConstant :=
  div_nonneg (sq_nonneg _) Real.two_pi_pos.le
theorem opposite_unit_roots :
    (List.ofFn (![-1,1] : Fin 2 → ℂ) : Multiset ℂ) =
      (X^2 + C (-1) : ℂ[X]).roots := by
  have he : (X^2 + C (-1) : ℂ[X]) = (X-C (-1))*(X-C 1) := by
    simp
    ring
  rw [he, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  simp [List.ofFn_succ]
  rfl
theorem opposite_unit_root_energy :
    weightedRootEnergy (![-1,1] : Fin 2 → ℂ) (fun _ => 1) =
      ENNReal.ofReal (sineRootIntegral^2 / Real.pi) := by
  have hp : (X^2 + C (-1) : ℂ[X]).Monic := monic_X_pow_add_C _ (by decide)
  have hn : 0 < (X^2 + C (-1) : ℂ[X]).natDegree := by rw [natDegree_X_pow_add_C]; decide
  rw [← angular_mean_eq_weightedRootEnergy _ hp hn _ opposite_unit_roots]
  have he (φ : ℝ) : affineLineDeficit (X^2 + C (-1)) 0
      (Complex.exp ((φ:ℂ)*Complex.I)) =
      sineRootIntegral * Real.sqrt |Real.sin φ| := by
    rw [quadratic_affineLineDeficit]
    simp [Complex.mul_im, Complex.exp_im]
  simp_rw [he]
  have hI := sineRootIntegral_nonneg
  have hc : Continuous (fun φ : ℝ => sineRootIntegral * Real.sqrt |Real.sin φ|) := by fun_prop
  have hi := hc.continuousOn.integrableOn_Icc
    (a := -(Real.pi/2)) (b := Real.pi/2) (μ := volume)
  have hint : (∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
      ENNReal.ofReal (sineRootIntegral * Real.sqrt |Real.sin φ|)) =
        ENNReal.ofReal (sineRootIntegral^2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => by positivity)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const_mul, integral_sqrt_abs_sin_symmetric, ← sq]
  rw [hint, ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1
  ring
theorem equal_pair_root_energy (a b : ℂ) :
    weightedRootEnergy (![a,b] : Fin 2 → ℂ) (fun _ => 1) =
      ENNReal.ofReal (equalPairConstant * ‖a-b‖) := by
  by_cases hab : a = b
  · subst b
    have he (z : ℂ) :
        weightedRootDefect (![a,a] : Fin 2 → ℂ) (fun _ => 1) z = 0 := by
      simp only [weightedRootDefect, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, one_smul]
      rw [← two_smul ℝ (1/(z-a)), norm_smul]
      norm_num
      ring
    simp only [weightedRootEnergy, he, ENNReal.ofReal_zero, lintegral_zero,
      mul_zero, sub_self, norm_zero]
  · let s : ℂ := (b-a)/2
    let t : ℂ := (a+b)/2
    have hs : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) (by norm_num)
    have he : (![a,b] : Fin 2 → ℂ) = fun j => s * (![-1,1] : Fin 2 → ℂ) j + t := by
      funext j
      fin_cases j <;> simp [s,t] <;> ring
    rw [he, weightedRootEnergy_affine _ _ s t hs, opposite_unit_root_energy,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    have hnorm : ‖s‖ = ‖a-b‖/2 := by
      simp only [s, norm_div, norm_sub_rev]
      norm_num
    rw [hnorm]
    congr 1
    unfold equalPairConstant
    ring
end EHP
end
end
