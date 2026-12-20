import Conjectures.Erdos.P114.M0420
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem realSlice_top_coeff_general (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (p.leadingCoeff * u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, leadingCoeff_linear hu] at hc
  exact congrArg Complex.im hc
theorem countable_sine_zero_directions (n : ℕ) (hn : 0 < n) (α : ℝ) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ + α) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * Real.pi - α) / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  refine ⟨k, (div_eq_iff hnz).mpr ?_⟩
  linarith
theorem ae_realSlice_ne_zero_general (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_sine_zero_directions p.natDegree hn p.leadingCoeff.arg).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (p.leadingCoeff * Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      ‖p.leadingCoeff‖ * Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.leadingCoeff]
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p.leadingCoeff.arg : ℂ) * Complex.I +
        (p.natDegree : ℂ) * ((θ : ℂ) * Complex.I) =
        (((p.natDegree : ℝ) * θ + p.leadingCoeff.arg : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_im, zero_mul, Complex.ofReal_re, add_zero,
      Complex.exp_ofReal_mul_I_im]
  intro h hz
  have H := realSlice_top_coeff_general p (Complex.exp_ne_zero ((θ : ℂ) * Complex.I)) h
  rw [he, hz, coeff_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hlead) hθ) H.symm
theorem ae_polynomial_intersection_bound_general (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_ne_zero_general p hn] with θ hθ
  intro h
  rw [polynomial_intersection_count_eq_root_card p θ h (hθ h)]
  exact_mod_cast sliceIntersection_count_le p (Complex.exp ((θ : ℂ) * Complex.I)) h
end EHP
