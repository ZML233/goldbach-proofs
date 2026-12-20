import Conjectures.Erdos.P114.M0006
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0510
section
noncomputable section
open Real MeasureTheory Set
open scoped Topology ENNReal
namespace EHP
def ellipticMap (z : ℂ) : ℂ := (1 + Complex.cosh z)/2
def ellipticStrip : Set ℂ := {z | 0 < z.re ∧ z.im ∈ Ioo (0 : ℝ) Real.pi}
theorem measurableSet_ellipticStrip : MeasurableSet ellipticStrip := by
  change MeasurableSet (Complex.re ⁻¹' Ioi (0 : ℝ) ∩ Complex.im ⁻¹' Ioo (0 : ℝ) Real.pi)
  exact (measurableSet_Ioi.preimage Complex.measurable_re).inter
    (measurableSet_Ioo.preimage Complex.measurable_im)
theorem ellipticMap_hasDerivAt (z : ℂ) :
    HasDerivAt ellipticMap (Complex.sinh z/2) z := by
  simpa only [ellipticMap] using! ((Complex.hasDerivAt_cosh z).const_add 1).div_const 2
theorem ellipticMap_coordinates (y θ : ℝ) :
    ellipticMap ((y : ℂ) + (θ : ℂ)*Complex.I) =
      (((1 + Real.cosh y * Real.cos θ)/2 : ℝ) : ℂ) +
        (((Real.sinh y * Real.sin θ)/2 : ℝ) : ℂ)*Complex.I := by
  unfold ellipticMap
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring
theorem ellipticMap_norms (y θ : ℝ) (hy : 0 < y) :
    ‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)‖ = (Real.cosh y + Real.cos θ)/2 ∧
    ‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I) - 1‖ = (Real.cosh y - Real.cos θ)/2 := by
  have hc : 1 < Real.cosh y := Real.one_lt_cosh.mpr hy.ne'
  have hr : 0 ≤ (Real.cosh y + Real.cos θ)/2 := by linarith [Real.neg_one_le_cos θ]
  have hq : 0 ≤ (Real.cosh y - Real.cos θ)/2 := by linarith [Real.cos_le_one θ]
  have hc2 := Real.cosh_sq_sub_sinh_sq y
  have hs2 := Real.sin_sq_add_cos_sq θ
  rw [ellipticMap_coordinates]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    linear_combination ((Real.cos θ)^2-1)/4 * hc2 + (Real.sinh y)^2/4 * hs2
  · apply (sq_eq_sq₀ (norm_nonneg _) hq).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    linear_combination ((Real.cos θ)^2-1)/4 * hc2 + (Real.sinh y)^2/4 * hs2
theorem ellipticMap_injOn : InjOn ellipticMap ellipticStrip := by
  intro z hz w hw he
  have hnz := ellipticMap_norms z.re z.im hz.1
  have hnw := ellipticMap_norms w.re w.im hw.1
  rw [Complex.re_add_im] at hnz hnw
  have hr : Real.cosh z.re = Real.cosh w.re := by rw [he] at hnz; linarith [hnz.1, hnz.2, hnw.1, hnw.2]
  have ht : Real.cos z.im = Real.cos w.im := by rw [he] at hnz; linarith [hnz.1, hnz.2, hnw.1, hnw.2]
  apply Complex.ext
  · exact Real.cosh_strictMonoOn.injOn hz.1.le hw.1.le hr
  · exact Real.strictAntiOn_cos.injOn ⟨hz.2.1.le, hz.2.2.le⟩
      ⟨hw.2.1.le, hw.2.2.le⟩ ht
theorem ellipticMap_im_pos {z : ℂ} (hz : z ∈ ellipticStrip) :
    0 < (ellipticMap z).im := by
  have he := congrArg Complex.im (ellipticMap_coordinates z.re z.im)
  rw [Complex.re_add_im] at he
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add] at he
  rw [he, add_zero]
  exact div_pos (mul_pos (Real.sinh_pos_iff.mpr hz.1)
    (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2)) (by norm_num : (0 : ℝ) < 2)
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Set
open scoped Topology ENNReal
namespace EHP
theorem elliptic_derivative_norm (y θ : ℝ) (hy : 0 < y) :
    ‖Complex.sinh ((y : ℂ)+(θ : ℂ)*Complex.I)/2‖^2 =
      ‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)‖ *
        ‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)-1‖ := by
  rw [(ellipticMap_norms y θ hy).1, (ellipticMap_norms y θ hy).2,
    Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, norm_div, div_pow]
  norm_num only [Complex.norm_ofNat]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  have hc := Real.cosh_sq_sub_sinh_sq y
  have hs := Real.sin_sq_add_cos_sq θ
  linear_combination -(Real.cos θ)^2/4*hc + (Real.cosh y)^2/4*hs
theorem two_root_weighted_density (t : ℝ) (z : ℂ) (hz : z ≠ 0) (hz1 : z-1 ≠ 0) :
    ‖z‖*‖z-1‖*weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z =
      ‖z‖+t*‖z-1‖-‖((t : ℂ)+1)*z-t‖ := by
  have he : z*(z-1)*((t : ℂ)/z+1/(z-1)) = ((t : ℂ)+1)*z-t := by
    field_simp
    ring
  have hn := congrArg norm he
  simp only [norm_mul] at hn
  simp only [weightedRootDefect, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, norm_div, norm_one,
    Complex.real_smul, mul_one_div, Complex.ofReal_one]
  rw [mul_sub, hn]
  have hnr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnq : ‖z-1‖ ≠ 0 := norm_ne_zero_iff.mpr hz1
  field_simp
  ring
theorem elliptic_weighted_norm_identity (t y θ : ℝ) (hy : 0 < y) :
    (‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)‖ +
        t*‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)-1‖)^2 -
      ‖((t : ℂ)+1)*ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)-t‖^2 =
        t*(Real.sin θ)^2 := by
  rw [(ellipticMap_norms y θ hy).1, (ellipticMap_norms y θ hy).2,
    ellipticMap_coordinates, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero]
  have hc := Real.cosh_sq_sub_sinh_sq y
  have hs := Real.sin_sq_add_cos_sq θ
  linear_combination -((t+1)^2)*((Real.cos θ)^2-1)/4*hc -
    (((t+1)^2)*(Real.sinh y)^2/4+t)*hs
theorem elliptic_weighted_density_lower (t y θ : ℝ) (ht : 0 < t)
    (hy : 0 < y) (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    t*(Real.sin θ)^2 / ((1+t)*Real.cosh y+(1-t)*Real.cos θ) ≤
      ‖Complex.sinh ((y : ℂ)+(θ : ℂ)*Complex.I)/2‖^2 *
        weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ)
          (ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)) := by
  let z := ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)
  have hzi : 0 < z.im := ellipticMap_im_pos (by simpa [ellipticStrip] using And.intro hy hθ)
  have hz : z ≠ 0 := by intro h; simp [h] at hzi
  have hz1 : z-1 ≠ 0 := by
    intro h
    have he : z = 1 := sub_eq_zero.mp h
    simp [he] at hzi
  let A : ℝ := ‖z‖+t*‖z-1‖
  let B : ℝ := ‖((t : ℂ)+1)*z-t‖
  have hA : 0 < A := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz) (by positivity)
  have hid : A^2-B^2 = t*(Real.sin θ)^2 := elliptic_weighted_norm_identity t y θ hy
  have hB : 0 ≤ B := norm_nonneg _
  have hAB : B ≤ A := by nlinarith [mul_nonneg ht.le (sq_nonneg (Real.sin θ))]
  have hden : (1+t)*Real.cosh y+(1-t)*Real.cos θ = 2*A := by
    dsimp [A,z]
    rw [(ellipticMap_norms y θ hy).1, (ellipticMap_norms y θ hy).2]
    ring
  rw [elliptic_derivative_norm y θ hy]
  change _ ≤ ‖z‖*‖z-1‖*weightedRootDefect _ _ z
  rw [two_root_weighted_density t z hz hz1, hden]
  change t*(Real.sin θ)^2/(2*A) ≤ A-B
  apply (div_le_iff₀ (by positivity : 0 < 2*A)).mpr
  nlinarith [sq_nonneg (A-B)]
end EHP
end
end
