import Conjectures.Erdos.P114.M0412
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem ae_realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  intro h
  apply realSlice_ne_zero p hp (Complex.exp_ne_zero _) h
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  rwa [he]
theorem lineDeficit_ge_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (B : ℝ → ℝ → ℝ≥0∞)
    (hB : ∀ᵐ θ : ℝ, ∀ h : ℝ, 2 * B θ h ≤ (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤ ENNReal.ofReal (lineDeficit p) := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hh : (2 : ℝ≥0∞) * (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤
      ENNReal.ofReal (2 * lineDeficit p) := by
    rw [centered_lineDeficit_crofton p hp hn hcenter]
    rw [← lintegral_const_mul' _ _ htwo]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hB] with θ hθ
    rw [← lintegral_const_mul' _ _ htwo]
    exact lintegral_mono (hθ)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have hcancel := mul_le_mul_of_nonneg_left hh (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) htwo,
    one_mul] using hcancel
theorem two_le_missing_of_count_bound (n : ℕ) (hn : 2 ≤ n) (N : ℝ≥0∞)
    (hN : N ≤ (n - 2 : ℕ)) : (2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) - N := by
  apply ENNReal.le_sub_of_add_le_left (ne_of_lt (hN.trans_lt (ENNReal.natCast_lt_top _)))
  calc
    N + 2 ≤ ((n - 2 : ℕ) : ℝ≥0∞) + 2 := add_le_add hN le_rfl
    _ = (n : ℝ≥0∞) := by exact_mod_cast Nat.sub_add_cancel hn
theorem lineDeficit_ge_cubic_discriminant_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hcenter : IsCentered p) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr < 0
        then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (lineDeficit p) := by
  classical
  apply lineDeficit_ge_intersection_bound p hp (by omega) hcenter
  filter_upwards [ae_realSlice_ne_zero p hp (by omega)] with θ hθ
  intro h
  split_ifs with hd
  · simp only [mul_one]
    exact two_le_missing_of_count_bound p.natDegree (by omega) _
      (sliceCubic_discr_neg_intersection_bound p θ h hn (hθ h) hd)
  · simp
end EHP
