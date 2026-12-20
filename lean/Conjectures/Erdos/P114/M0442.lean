import Conjectures.Erdos.P114.M0425
import Conjectures.Erdos.P114.M0430
import Conjectures.Erdos.P114.M0429
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def affineLinePolynomial (p : ℂ[X]) (w₀ u : ℂ) : ℂ[X] := C u⁻¹ * (p - C w₀)
theorem affineLinePolynomial_natDegree (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    (affineLinePolynomial p w₀ u).natDegree = p.natDegree := by
  simp [affineLinePolynomial, natDegree_C_mul (inv_ne_zero hu), natDegree_sub_C]
theorem affineLinePolynomial_real_inverse (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    {z : ℂ | ((affineLinePolynomial p w₀ u).eval z).im = 0} = affineRealInverse p w₀ u := by
  ext z
  simp only [affineLinePolynomial, eval_mul, eval_C, eval_sub, Set.mem_ofPred_eq,
    affineRealInverse, Set.mem_preimage, affine_real_membership _ _ _ hu]
theorem affineLineDeficit_ge_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1) (B : ℝ → ℝ → ℝ≥0∞)
    (hB : ∀ᵐ θ : ℝ, ∀ h : ℝ, 2 * B θ h ≤ (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount (affineRealInverse p w₀ u) θ h) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤
      ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hh : (2 : ℝ≥0∞) * (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤
      ENNReal.ofReal (2 * affineLineDeficit p w₀ u) := by
    rw [affineLineDeficit_crofton p hp hn w₀ u hu]
    rw [← lintegral_const_mul' _ _ htwo]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hB] with θ hθ
    rw [← lintegral_const_mul' _ _ htwo]
    exact lintegral_mono hθ
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have hcancel := mul_le_mul_of_nonneg_left hh (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) htwo,
    one_mul] using hcancel
theorem affineLineDeficit_ge_cubic_discriminant_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if (sliceCubic (affineLinePolynomial p w₀ u) (Complex.exp ((θ : ℂ) * Complex.I)) h).discr < 0
        then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  classical
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hdeg := affineLinePolynomial_natDegree p w₀ u hu0
  apply affineLineDeficit_ge_intersection_bound p hp (by omega) w₀ u hu
  filter_upwards [ae_realSlice_ne_zero_general (affineLinePolynomial p w₀ u) (by omega)] with θ hθ
  intro h
  split_ifs with hd
  · simp only [mul_one]
    apply two_le_missing_of_count_bound p.natDegree (by omega)
    have H := sliceCubic_discr_neg_intersection_bound (affineLinePolynomial p w₀ u)
      θ h (by omega) (hθ h) hd
    simpa only [hdeg, affineLinePolynomial_real_inverse p w₀ u hu0] using H
  · simp
theorem realSlice_general_cubic_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ)
    (L : ℝ) (E J K : ℂ)
    (hder : derivative^[k] p = C (L : ℂ) * (C E * X ^ 3 + C J * X + C K)) :
    derivative^[k] (realSlice p u h) =
      C L * (Cubic.mk (u ^ k * E * u ^ 3).im (3 * h * (u ^ k * E * u ^ 3).re)
        ((u ^ k * J * u).im - 3 * h ^ 2 * (u ^ k * E * u ^ 3).im)
        ((u ^ k * K).im + h * (u ^ k * J * u).re -
          h ^ 3 * (u ^ k * E * u ^ 3).re)).toPoly := by
  rw [realSlice_iterated_derivative, hder]
  have heq : C (u ^ k) * (C (L : ℂ) * (C E * X ^ 3 + C J * X + C K)).comp
      (C u * X + C (u * (h : ℂ) * Complex.I)) =
      C (L : ℂ) * (C (u ^ k * E * u ^ 3) * (X + C ((h : ℂ) * Complex.I)) ^ 3 +
        C (u ^ k * J * u) * (X + C ((h : ℂ) * Complex.I)) + C (u ^ k * K)) := by
    simp only [mul_comp, add_comp, pow_comp, C_comp, X_comp, C_mul, C_pow]
    ring
  rw [heq, imaginaryPart_C_ofReal_mul, imaginaryPart_translated_cubic]
theorem intersection_bound_of_general_cubicSliceTest (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree) (L : ℝ) (E J K : ℂ) (hL : L ≠ 0) (hE : ‖E‖ = 1)
    (hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (C E * X ^ 3 + C J * X + C K))
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hpos : 0 < cubicSliceTest
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * E *
        Complex.exp ((θ : ℂ) * Complex.I) ^ 3)
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * J *
        Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * K).im h) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let e := u ^ (p.natDegree - 3) * E * u ^ 3
  let j := u ^ (p.natDegree - 3) * J * u
  let c := (u ^ (p.natDegree - 3) * K).im
  let P : Cubic ℝ := ⟨e.im, 3 * h * e.re, j.im - 3 * h ^ 2 * e.im,
    c + h * j.re - h ^ 3 * e.re⟩
  have he : ‖e‖ = 1 := by simp [e, u, norm_pow, Complex.norm_exp_ofReal_mul_I, hE]
  have hd : P.discr < 0 := by
    rw [show P.discr = -27 * cubicSliceTest e j c h from cubicSliceTest_discriminant e j c h he]
    exact mul_neg_of_neg_of_pos (by norm_num) hpos
  have hR := real_root_count_le_iterated_derivative (realSlice p u h) (p.natDegree - 3)
  have hpoly : derivative^[p.natDegree - 3] (realSlice p u h) = C L * P.toPoly :=
    realSlice_general_cubic_derivative p u h (p.natDegree - 3) L E J K hder
  rw [hpoly, roots_C_mul _ hL] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  have hcard : (realSlice p u h).roots.toFinset.card ≤ p.natDegree - 2 := by omega
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast hcard
theorem affineLineDeficit_ge_expanded_cubic_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 4 ≤ p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (L : ℝ) (A B : ℂ) (hL : L ≠ 0)
    (hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B)) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicSliceTest
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * u⁻¹ *
          Complex.exp ((θ : ℂ) * Complex.I) ^ 3)
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * (u⁻¹ * A) *
          Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * (u⁻¹ * B)).im h
      then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  classical
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hdeg := affineLinePolynomial_natDegree p w₀ u hu0
  have hnorm : ‖u⁻¹‖ = 1 := by simp [hu]
  have hd : derivative^[(affineLinePolynomial p w₀ u).natDegree - 3]
      (affineLinePolynomial p w₀ u) =
        C (L : ℂ) * (C u⁻¹ * X ^ 3 + C (u⁻¹ * A) * X + C (u⁻¹ * B)) := by
    rw [hdeg, affineLinePolynomial, iterate_derivative_C_mul, iterate_derivative_sub,
      iterate_derivative_C (by omega : 0 < p.natDegree - 3), sub_zero, hder]
    simp only [C_mul]
    ring
  apply affineLineDeficit_ge_intersection_bound p hp (by omega) w₀ u hu
  filter_upwards [ae_realSlice_ne_zero_general (affineLinePolynomial p w₀ u) (by omega)] with θ hθ
  intro h
  split_ifs with hh
  · simp only [mul_one]
    apply two_le_missing_of_count_bound p.natDegree (by omega)
    have H := intersection_bound_of_general_cubicSliceTest (affineLinePolynomial p w₀ u)
      θ h (by omega) L u⁻¹ (u⁻¹ * A) (u⁻¹ * B) hL hnorm hd (hθ h)
      (by simpa only [hdeg] using hh)
    simpa only [hdeg, affineLinePolynomial_real_inverse p w₀ u hu0] using H
  · simp
end EHP
