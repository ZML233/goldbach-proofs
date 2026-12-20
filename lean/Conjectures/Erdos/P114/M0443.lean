import Conjectures.Erdos.P114.M0236
import Conjectures.Erdos.P114.M0430
import Mathlib.Analysis.Calculus.Deriv.Polynomial
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem polynomial_real_parameter_hasStrictDerivAt (P : ℂ[X]) (x : ℝ) :
    HasStrictDerivAt (fun t : ℝ => P.eval (t : ℂ)) (P.derivative.eval (x : ℂ)) x := by
  have h := ((P.hasStrictDerivAt (x : ℂ)).hasStrictFDerivAt.restrictScalars ℝ).comp
    x Complex.ofRealCLM.hasStrictFDerivAt
  simpa using! h.hasStrictDerivAt
theorem polynomial_real_part_zero_null (P : ℂ[X])
    (hP : imaginaryPart (C Complex.I * P) ≠ 0) :
    volume {x : ℝ | (P.eval (x : ℂ)).re = 0} = 0 := by
  have he : {x : ℝ | (P.eval (x : ℂ)).re = 0} =
      {x : ℝ | (imaginaryPart (C Complex.I * P)).IsRoot x} := by
    ext x
    simp [Polynomial.IsRoot, imaginaryPart_eval, Complex.mul_im]
  rw [he]
  exact (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
theorem polynomial_real_angle_integral (P : ℂ[X])
    (hnz : ∀ x : ℝ, P.eval (x : ℂ) ≠ 0)
    (hP : imaginaryPart (C Complex.I * P) ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      targetAngleCount (fun x : ℝ => P.eval (x : ℂ)) φ) =
        ∫⁻ x : ℝ, ENNReal.ofReal |(P.derivative.eval (x : ℂ) / P.eval (x : ℂ)).im| :=
  targetAngleCount_integral _ _ (polynomial_real_parameter_hasStrictDerivAt P)
    (P.derivative.continuous.comp Complex.continuous_ofReal).measurable hnz
    (polynomial_real_part_zero_null P hP)
def sourceLinePolynomial (P : ℂ[X]) (u : ℂ) (h : ℝ) : ℂ[X] :=
  P.comp (C u * X + C (u * (h : ℂ) * Complex.I))
theorem sourceLinePolynomial_eval (P : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (sourceLinePolynomial P u h).eval (x : ℂ) =
      P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
  simp only [sourceLinePolynomial, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  congr 1
  ring
theorem sourceLinePolynomial_derivative_eval (P : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (sourceLinePolynomial P u h).derivative.eval (x : ℂ) =
      u * P.derivative.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
  simp only [sourceLinePolynomial, derivative_comp, derivative_add,
    derivative_C_mul_X, derivative_C, add_zero, eval_mul, eval_C, eval_comp,
    eval_add, eval_mul, eval_C, eval_X]
  congr 1
  congr 1
  ring
theorem sourceLinePolynomial_chart_ne_zero (P : ℂ[X]) (u : ℂ) (h : ℝ)
    (hu : u ≠ 0) (hreal : (P.leadingCoeff * u ^ P.natDegree).re ≠ 0) :
    imaginaryPart (C Complex.I * sourceLinePolynomial P u h) ≠ 0 := by
  have he : (sourceLinePolynomial P u h).coeff P.natDegree =
      P.leadingCoeff * u ^ P.natDegree := by
    have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
    have hh := P.coeff_comp_degree_mul_degree
      (q := C u * X + C (u * (h : ℂ) * Complex.I)) (by rw [hl]; decide)
    simpa only [sourceLinePolynomial, hl, mul_one, leadingCoeff_linear hu] using hh
  intro hz
  have hh := congrArg (fun q : ℝ[X] => q.coeff P.natDegree) hz
  simp only [imaginaryPart_coeff, coeff_C_mul, he, coeff_zero, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hh
  exact hreal hh
theorem polynomial_sourceLine_angle_integral (P : ℂ[X]) (u : ℂ) (h : ℝ)
    (hu : u ≠ 0) (hreal : (P.leadingCoeff * u ^ P.natDegree).re ≠ 0)
    (hnz : ∀ x : ℝ, P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      targetAngleCount (fun x : ℝ => P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))) φ) =
        ∫⁻ x : ℝ, ENNReal.ofReal
          |(u * P.derivative.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) /
            P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im| := by
  have hh := polynomial_real_angle_integral (sourceLinePolynomial P u h)
    (by simpa only [sourceLinePolynomial_eval] using hnz)
    (sourceLinePolynomial_chart_ne_zero P u h hu hreal)
  simpa only [sourceLinePolynomial_eval, sourceLinePolynomial_derivative_eval] using hh
theorem ae_source_lines_miss_roots (P : ℂ[X]) (hP : P ≠ 0) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ 0 := by
  let Z : Set ℂ := {z | P.IsRoot z}
  have hZ : Z.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hae : ∀ᵐ h : ℝ, h ∉ normalProjection θ '' Z := by
    rw [ae_iff]
    convert (hZ.image (normalProjection θ)).measure_zero volume using 1
    congr 1
    ext a
    simp
  filter_upwards [hae] with h hh
  intro x hx
  exact hh ⟨_, hx, normalProjection_rotated_line θ h x⟩
theorem ae_polynomial_sourceLine_angle_integral (P : ℂ[X])
    (hn : 0 < P.natDegree) :
    ∀ᵐ θ : ℝ, ∀ᵐ h : ℝ,
      (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))) φ) =
      ∫⁻ x : ℝ, ENNReal.ofReal
        |(Complex.exp ((θ : ℂ) * Complex.I) *
          P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) /
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im| := by
  have hdeg : (C Complex.I * P).natDegree = P.natDegree :=
    natDegree_C_mul Complex.I_ne_zero
  filter_upwards [ae_realSlice_ne_zero_general (C Complex.I * P) (by simpa [hdeg] using hn)]
    with θ hθ
  filter_upwards [ae_source_lines_miss_roots P (ne_zero_of_natDegree_gt hn) θ] with h hh
  have hchart : imaginaryPart (C Complex.I *
      sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h) ≠ 0 := by
    have he : imaginaryPart (C Complex.I *
        sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h) =
        realSlice (C Complex.I * P) (Complex.exp ((θ : ℂ) * Complex.I)) h := by
      simp only [realSlice, sourceLinePolynomial, mul_comp, C_comp]
    rw [he]
    exact hθ h
  simpa only [sourceLinePolynomial_eval, sourceLinePolynomial_derivative_eval] using
    polynomial_real_angle_integral
      (sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h)
      (by simpa only [sourceLinePolynomial_eval] using hh) hchart
end EHP
