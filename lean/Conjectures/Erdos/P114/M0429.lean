import Conjectures.Erdos.P114.M0419
import Conjectures.Erdos.P114.M0420
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def cubicSliceTest (E J : ℂ) (c h : ℝ) : ℝ :=
  (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
    h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 +
      4 * h ^ 2 * ((E * star J).re - h ^ 2))
theorem cubicSliceTest_discriminant (E J : ℂ) (c h : ℝ) (hE : ‖E‖ = 1) :
    (Cubic.mk E.im (3 * h * E.re) (J.im - 3 * h ^ 2 * E.im)
      (c + h * J.re - h ^ 3 * E.re)).discr = -27 * cubicSliceTest E J c h := by
  have hu : E.re ^ 2 + E.im ^ 2 = 1 := by
    have hh := Complex.sq_norm E
    rw [hE, Complex.normSq_apply] at hh
    nlinarith
  rw [cubic_slice_discriminant_identity E.re E.im J.re J.im c h hu]
  simp only [cubicSliceTest, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]
  ring
theorem intersection_bound_of_cubicSliceTest (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree) (L : ℝ) (A B : ℂ) (hL : L ≠ 0)
    (hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B))
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hpos : 0 < cubicSliceTest
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) *
        Complex.exp ((θ : ℂ) * Complex.I) ^ 3)
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * A *
        Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * B).im h) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let E := u ^ (p.natDegree - 3) * u ^ 3
  let J := u ^ (p.natDegree - 3) * A * u
  let c := (u ^ (p.natDegree - 3) * B).im
  let P : Cubic ℝ := ⟨E.im, 3 * h * E.re, J.im - 3 * h ^ 2 * E.im,
    c + h * J.re - h ^ 3 * E.re⟩
  have hE : ‖E‖ = 1 := by
    simp [E, u, norm_pow, Complex.norm_exp_ofReal_mul_I]
  have hd : P.discr < 0 := by
    rw [show P.discr = -27 * cubicSliceTest E J c h from cubicSliceTest_discriminant E J c h hE]
    exact mul_neg_of_neg_of_pos (by norm_num) hpos
  have hR := real_root_count_le_iterated_derivative (realSlice p u h) (p.natDegree - 3)
  have hpoly : derivative^[p.natDegree - 3] (realSlice p u h) = C L * P.toPoly :=
    realSlice_normalized_cubic_derivative p u h (p.natDegree - 3) L A B hder
  rw [hpoly, roots_C_mul _ hL] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  have hcard : (realSlice p u h).roots.toFinset.card ≤ p.natDegree - 2 := by omega
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast hcard
theorem lineDeficit_ge_expanded_cubic_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) (L : ℝ) (A B : ℂ) (hL : L ≠ 0)
    (hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B)) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicSliceTest
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ 3)
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * A *
          Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * B).im h
      then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (lineDeficit p) := by
  classical
  apply lineDeficit_ge_intersection_bound p hp (by omega) hc
  filter_upwards [ae_realSlice_ne_zero p hp (by omega)] with θ hθ
  intro h
  split_ifs with hh
  · simp only [mul_one]
    apply two_le_missing_of_count_bound p.natDegree (by omega)
    exact intersection_bound_of_cubicSliceTest p θ h hn L A B hL hder (hθ h) hh
  · simp
end EHP
