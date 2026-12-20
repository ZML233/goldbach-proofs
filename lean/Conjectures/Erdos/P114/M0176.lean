import Conjectures.Erdos.P114.M0168
noncomputable section
open Polynomial Filter Set
open scoped Topology
namespace EHP
theorem exists_positive_unit_coefficient_scale (n : ℕ) (a : Fin n → ℂ) (ha : a ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hex : ∃ j, a j ≠ 0 := by
    by_contra h
    apply ha
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  have haj : 0 < ‖a j‖ := norm_pos_iff.mpr hj
  let S : ℝ := max 1 (1 / ‖a j‖)
  have hS1 : 1 ≤ S := le_max_left _ _
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hpow : S ≤ S ^ (n - j.val) := by
    simpa only [pow_one] using pow_le_pow_right₀ hS1 (by omega : 1 ≤ n - j.val)
  have hbase : 1 ≤ S * ‖a j‖ := (div_le_iff₀ haj).mp (le_max_right 1 (1 / ‖a j‖))
  have hlarge : 1 ≤ ‖scaledCoefficients n S a‖ := by
    apply le_trans _ (norm_le_pi_norm (scaledCoefficients n S a) j)
    simp only [scaledCoefficients, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hS0]
    exact hbase.trans (mul_le_mul_of_nonneg_right hpow haj.le)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hS0.le
    ((continuous_scaledCoefficients n a).norm.continuousOn)
    (show (1 : ℝ) ∈ Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n S a‖) by
      exact ⟨by simp, hlarge⟩)
  have hspos : 0 < s := by
    apply lt_of_le_of_ne hs.1
    intro hz
    simp only [← hz, scaledCoefficients_zero, norm_zero, zero_ne_one] at he
  exact ⟨s, hspos, he⟩
end EHP
