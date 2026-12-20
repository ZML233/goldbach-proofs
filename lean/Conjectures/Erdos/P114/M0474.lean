import Conjectures.Erdos.P114.M0442
import Conjectures.Erdos.P114.M0458
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
def sampledLineDeficit (G : ℂ[X]) (k : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
    (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h
theorem measurable_sampled_intersection_count (G : ℂ[X]) (k : ℕ) :
    Measurable (fun v : ℝ × (ℝ × ℝ) =>
      polynomialAngularCount G (v.1-(k : ℝ)*v.2.1) v.2.1 v.2.2) := by
  simpa only [Function.comp_def] using! (measurable_polynomialAngularCount G).comp
    (show Measurable (fun v : ℝ × (ℝ × ℝ) => (v.1-(k : ℝ)*v.2.1,v.2)) by fun_prop)
theorem angular_count_eq_slice_root_count (G : ℂ[X]) (φ θ h : ℝ)
    (hs : realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h ≠ 0) :
    polynomialAngularCount G φ θ h =
      ((realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
        (Complex.exp ((θ : ℂ)*Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomialAngularCount_eq_intersections,
    ← affineLinePolynomial_real_inverse G 0 _ (Complex.exp_ne_zero _),
    polynomial_intersection_count_eq_root_card _ θ h hs]
theorem angular_count_eq_top_of_zero_slice (G : ℂ[X]) (φ θ h : ℝ)
    (hs : realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h = 0) :
    polynomialAngularCount G φ θ h = ⊤ := by
  rw [polynomialAngularCount_eq_intersections,
    ← affineLinePolynomial_real_inverse G 0 _ (Complex.exp_ne_zero _),
    polynomial_intersection_count_eq]
  have he : sliceIntersectionParameters
      (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h = univ := by
    ext x
    simp only [sliceIntersectionParameters, mem_ofPred_eq, mem_univ, iff_true]
    rw [← realSlice_eval, hs, eval_zero]
  rw [he]
  simp
theorem realSlice_sampled_derivative (F G : ℂ[X]) (k : ℕ) (hk : 0 < k)
    (L : ℝ) (hder : derivative^[k] F = C (L : ℂ)*G) (w₀ : ℂ) (ψ θ h : ℝ) :
    derivative^[k] (realSlice (affineLinePolynomial F w₀
      (Complex.exp ((ψ : ℂ)*Complex.I))) (Complex.exp ((θ : ℂ)*Complex.I)) h) =
      C L * realSlice (affineLinePolynomial G 0
        (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)))
          (Complex.exp ((θ : ℂ)*Complex.I)) h := by
  have he : Complex.exp ((θ : ℂ)*Complex.I)^k *
      (Complex.exp ((ψ : ℂ)*Complex.I))⁻¹ =
        (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [realSlice_iterated_derivative]
  simp only [affineLinePolynomial, iterate_derivative_C_mul, iterate_derivative_sub,
    iterate_derivative_C hk, sub_zero, hder, mul_comp, C_comp]
  rw [show C (Complex.exp ((θ : ℂ)*Complex.I)^k) *
      (C (Complex.exp ((ψ : ℂ)*Complex.I))⁻¹ *
        (C (L : ℂ)*G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
          C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I)))) =
      C (L : ℂ)*(C ((Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))⁻¹)*
        G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
          C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I))) by
      calc
        _ = C (L : ℂ)*((C (Complex.exp ((θ : ℂ)*Complex.I)^k)*
            C ((Complex.exp ((ψ : ℂ)*Complex.I))⁻¹))*
            G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
              C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I))) := by ring
        _ = _ := by rw [← C_mul, he]]
  rw [imaginaryPart_C_ofReal_mul]
  simp only [realSlice, mul_comp, C_comp, C_0, sub_zero]
theorem sampled_missing_intersections_le (F G : ℂ[X])
    (_hF : F.Monic) (hn : 0 < F.natDegree) (k : ℕ) (hk : 0 < k)
    (L : ℝ) (hL : L ≠ 0) (hder : derivative^[k] F = C (L : ℂ)*G)
    (hdeg : G.natDegree+k = F.natDegree) (w₀ : ℂ) (ψ : ℝ) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h ≤
        (F.natDegree : ℝ≥0∞)-curveIntersectionCount
          (affineRealInverse F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))) θ h := by
  let A := affineLinePolynomial F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))
  have hAdeg : A.natDegree = F.natDegree :=
    affineLinePolynomial_natDegree F _ _ (Complex.exp_ne_zero _)
  filter_upwards [ae_realSlice_ne_zero_general A (by simpa [hAdeg] using hn)] with θ hθ
  intro h
  let B := affineLinePolynomial G 0 (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))
  let u := Complex.exp ((θ : ℂ)*Complex.I)
  by_cases hB : realSlice B u h = 0
  · rw [angular_count_eq_top_of_zero_slice G _ θ h hB]
    simp
  · rw [angular_count_eq_slice_root_count G _ θ h hB,
      ← affineLinePolynomial_real_inverse F w₀ _ (Complex.exp_ne_zero _),
      polynomial_intersection_count_eq_root_card A θ h (hθ h)]
    have hS := sliceIntersection_count_le A u h
    rw [hAdeg] at hS
    have hT := sliceIntersection_count_le B u h
    have hBdeg : B.natDegree = G.natDegree := affineLinePolynomial_natDegree G _ _ (Complex.exp_ne_zero _)
    rw [hBdeg] at hT
    have hr := real_root_count_le_iterated_derivative (realSlice A u h) k
    rw [realSlice_sampled_derivative F G k hk L hder w₀ ψ θ h,
      roots_C_mul _ hL] at hr
    change (realSlice A u h).roots.toFinset.card ≤
      (realSlice B u h).roots.toFinset.card+k at hr
    change (G.natDegree : ℝ≥0∞)-((realSlice B u h).roots.toFinset.card : ℝ≥0∞) ≤
      (F.natDegree : ℝ≥0∞)-((realSlice A u h).roots.toFinset.card : ℝ≥0∞)
    rw [← ENNReal.natCast_sub, ← ENNReal.natCast_sub]
    exact_mod_cast (by omega : G.natDegree-(realSlice B u h).roots.toFinset.card ≤
      F.natDegree-(realSlice A u h).roots.toFinset.card)
theorem sampledLineDeficit_le_affineLineDeficit (F G : ℂ[X])
    (hF : F.Monic) (hn : 0 < F.natDegree) (k : ℕ) (hk : 0 < k)
    (L : ℝ) (hL : L ≠ 0) (hder : derivative^[k] F = C (L : ℂ)*G)
    (hdeg : G.natDegree+k = F.natDegree) (w₀ : ℂ) (ψ : ℝ) :
    sampledLineDeficit G k ψ ≤
      ENNReal.ofReal (affineLineDeficit F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))) := by
  have h := sampled_missing_intersections_le F G hF hn k hk L hL hder hdeg w₀ ψ
  have hint : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h) ≤
      ENNReal.ofReal (2*affineLineDeficit F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))) := by
    rw [affineLineDeficit_crofton F hF hn _ _ (Complex.norm_exp_ofReal_mul_I ψ)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae h] with θ hθ
    exact lintegral_mono hθ
  have hscaled := mul_le_mul_of_nonneg_left hint (show (0 : ℝ≥0∞) ≤ 2⁻¹ from zero_le)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num), one_mul] at hscaled
  exact hscaled
theorem polynomialAngularCount_periodic (G : ℂ[X]) (θ h : ℝ) :
    Function.Periodic (fun φ => polynomialAngularCount G φ θ h) Real.pi := by
  intro φ
  have he : Complex.exp (-(((φ+Real.pi : ℝ) : ℂ)*Complex.I)) =
      -Complex.exp (-((φ : ℂ)*Complex.I)) := by
    rw [show -(((φ+Real.pi : ℝ) : ℂ)*Complex.I) =
      -((φ : ℂ)*Complex.I)-((Real.pi : ℂ)*Complex.I) by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    rw [div_neg, div_one]
  unfold polynomialAngularCount targetAngleCount
  simp only [he, neg_mul, Complex.neg_im, neg_eq_zero]
end EHP
