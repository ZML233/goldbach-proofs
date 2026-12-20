import Conjectures.Erdos.P114.M0443
import Mathlib.Probability.Distributions.Cauchy
import Conjectures.Erdos.P114.M0237
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
section
noncomputable section
open Polynomial MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace EHP
theorem absolute_inverse_im_eq_cauchy (a : ℂ) (x : ℝ) :
    |((1 : ℂ) / ((x : ℂ) - a)).im| =
      Real.pi * cauchyPDFReal a.re ⟨|a.im|, abs_nonneg _⟩ x := by
  have he : ((1 : ℂ) / ((x : ℂ) - a)).im =
      a.im / Complex.normSq ((x : ℂ) - a) := by
    simp
  rw [he, abs_div, abs_of_nonneg (Complex.normSq_nonneg _)]
  change |a.im| / Complex.normSq ((x : ℂ) - a) =
    Real.pi * (Real.pi⁻¹ * |a.im| * ((x - a.re) ^ 2 + |a.im| ^ 2)⁻¹)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, zero_sub, neg_mul_neg, sq_abs]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  simp only [div_eq_mul_inv, pow_two]
theorem integral_absolute_inverse_im (a : ℂ) (ha : a.im ≠ 0) :
    (∫ x : ℝ, |((1 : ℂ) / ((x : ℂ) - a)).im|) = Real.pi := by
  have hγ : (⟨|a.im|, abs_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro he
    have hh := congrArg (fun t : ℝ≥0 => (t : ℝ)) he
    change |a.im| = 0 at hh
    exact ha (abs_eq_zero.mp hh)
  simp_rw [absolute_inverse_im_eq_cauchy]
  rw [integral_const_mul, integral_cauchyPDFReal_eq_one _ hγ, mul_one]
theorem integrable_absolute_inverse_im (a : ℂ) :
    Integrable (fun x : ℝ => |((1 : ℂ) / ((x : ℂ) - a)).im|) := by
  simp_rw [absolute_inverse_im_eq_cauchy]
  exact (integrable_cauchyPDFReal a.re (γ := ⟨|a.im|, abs_nonneg _⟩)).const_mul _
theorem lintegral_absolute_inverse_im (a : ℂ) (ha : a.im ≠ 0) :
    (∫⁻ x : ℝ, ENNReal.ofReal |((1 : ℂ) / ((x : ℂ) - a)).im|) =
      ENNReal.ofReal Real.pi := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_absolute_inverse_im a)
    (Eventually.of_forall (fun _ => abs_nonneg _)), integral_absolute_inverse_im a ha]
theorem lintegral_root_argument (u ξ : ℂ) (h : ℝ) (hu : u ≠ 0)
    (hh : h ≠ (ξ / u).im) :
    (∫⁻ x : ℝ, ENNReal.ofReal
      |(u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ)).im|) =
        ENNReal.ofReal Real.pi := by
  let a : ℂ := ξ / u - (h : ℂ) * Complex.I
  have ha : a.im ≠ 0 := by
    dsimp [a]
    simpa [Complex.sub_im, Complex.mul_im] using sub_ne_zero.mpr hh.symm
  have he (x : ℝ) : u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ) =
      1 / ((x : ℂ) - a) := by
    have hd : u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ = u * ((x : ℂ) - a) := by
      dsimp [a]
      field_simp
      ring
    rw [hd, div_mul_eq_div_div, div_self hu]
  simp_rw [he]
  exact lintegral_absolute_inverse_im a ha
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def directionalRootDefect {m : ℕ} (ξ : Fin m → ℂ) (u z : ℂ) : ℝ :=
  (∑ j, |(u / (z - ξ j)).im|) - |(∑ j, u / (z - ξ j)).im|
theorem directionalRootDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (u z : ℂ) :
    0 ≤ directionalRootDefect ξ u z := by
  unfold directionalRootDefect
  rw [sub_nonneg, Complex.im_sum]
  exact Finset.abs_sum_le_sum_abs _ _
theorem measurable_directionalRootDefect {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (fun v : ℂ × ℂ => directionalRootDefect ξ v.1 v.2) := by
  unfold directionalRootDefect
  fun_prop
theorem lintegral_directionalRootDefect {m : ℕ} (ξ : Fin m → ℂ) (u : ℂ)
    (h : ℝ) (hu : u ≠ 0) (hh : ∀ j, h ≠ (ξ j / u).im) :
    (∫⁻ x : ℝ, ENNReal.ofReal
      (directionalRootDefect ξ u (u * ((x : ℂ) + (h : ℂ) * Complex.I)))) =
      (m : ℝ≥0∞) * ENNReal.ofReal Real.pi -
        ∫⁻ x : ℝ, ENNReal.ofReal
          |(∑ j, u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im| := by
  let A : ℝ → ℝ := fun x =>
    ∑ j, |(u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im|
  let B : ℝ → ℝ := fun x =>
    |(∑ j, u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im|
  have hB : Measurable (fun x => ENNReal.ofReal (B x)) := by dsimp [B]; fun_prop
  have hBA (x : ℝ) : B x ≤ A x := by
    rw [← sub_nonneg]
    exact directionalRootDefect_nonneg ξ u _
  have hA : (∫⁻ x : ℝ, ENNReal.ofReal (A x)) =
      (m : ℝ≥0∞) * ENNReal.ofReal Real.pi := by
    have he (x : ℝ) : ENNReal.ofReal (A x) =
        ∑ j, ENNReal.ofReal |(u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im| :=
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)
    simp_rw [he]
    rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
    simp only [lintegral_root_argument u _ h hu (hh _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfin : (∫⁻ x : ℝ, ENNReal.ofReal (B x)) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hBA x)))
    rw [hA]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) ENNReal.ofReal_lt_top
  change (∫⁻ x : ℝ, ENNReal.ofReal (A x - B x)) = _
  have hs (x : ℝ) : ENNReal.ofReal (A x - B x) =
      ENNReal.ofReal (A x) - ENNReal.ofReal (B x) :=
    ENNReal.ofReal_sub _ (abs_nonneg _)
  simp_rw [hs]
  rw [lintegral_sub hB hfin (Eventually.of_forall (fun x =>
    ENNReal.ofReal_le_ofReal (hBA x))), hA]
end EHP
end
end
