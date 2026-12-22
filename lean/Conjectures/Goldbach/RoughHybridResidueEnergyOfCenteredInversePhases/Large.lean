import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Parse

noncomputable section
open Finset
open scoped Classical
namespace Hybrid

private lemma norm_w (L j : ℕ) (hj : j < L) (w : ℕ → ℂ) : ‖w j‖ ≤ V L w := by
  rw [show V L w = ‖w 0‖ + ∑ i ∈ range (L-1), ‖w (i+1)-w i‖ from rfl]
  calc
    ‖w j‖ = ‖w 0 + ∑ i ∈ range j, (w (i+1)-w i)‖ := congrArg norm (Finset.eq_sum_range_sub w j)
    _ ≤ ‖w 0‖ + ‖∑ i ∈ range j, (w (i+1)-w i)‖ := norm_add_le _ _
    _ ≤ ‖w 0‖ + ∑ i ∈ range j, ‖w (i+1)-w i‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (show j ≤ L-1 by omega))
        fun i _ _ => norm_nonneg _

theorem large (q t L : ℕ) (hq : 2 ≤ q) (hqt : q < t) (hL : L ≤ q) (w f : ℕ → ℂ)
    (hf : ∀ j, ‖f j‖ ≤ 2) :
    energy t L (fun j => w j * f j) ≤ 64 * ((q.divisors.card:ℝ)^4) * q * (1+Real.log q)^2 * V L w ^ 2 := by
  have hV : 0 ≤ V L w := by unfold V; positivity
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hc : 1 ≤ q.divisors.card := by
    apply Finset.card_pos.mpr
    exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
  have hc' : (1:ℝ) ≤ q.divisors.card := by exact_mod_cast hc
  have hc4 : (1:ℝ) ≤ (q.divisors.card:ℝ)^4 := one_le_pow₀ hc'
  have hl2 : 1 ≤ (1+Real.log q)^2 := by nlinarith
  have hp : 1 ≤ ((q.divisors.card:ℝ)^4)*(1+Real.log q)^2 := by
    simpa using mul_le_mul hc4 hl2 (by norm_num : (0:ℝ) ≤ 1) (by positivity)
  rw [short t L (by omega)]
  calc
    _ ≤ ∑ j ∈ range L, (2*V L w)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hb : ‖w j * f j‖ ≤ 2*V L w := by
        rw [norm_mul, mul_comm 2]
        exact mul_le_mul (norm_w L j (mem_range.mp hj) w) (hf j) (norm_nonneg _) hV
      exact pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = L * (2*V L w)^2 := by simp
    _ ≤ q * (2*V L w)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    _ = 4*q*V L w^2 := by ring
    _ ≤ 64 * ((q.divisors.card:ℝ)^4) * q * (1+Real.log q)^2 * V L w ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ 64 * (q:ℝ) * V L w^2 by positivity)
      nlinarith [sq_nonneg (V L w), show 0 ≤ (q:ℝ)*V L w^2 by positivity]

end Hybrid
