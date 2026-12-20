import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
open Filter
open scoped Topology BigOperators
namespace EHP
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem norm_sum_smul_sq_le (u : ℕ → V) (a : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ k ∈ s, a k • u k‖ ^ 2 ≤
      (∑ k ∈ s, ‖u k‖ ^ 2) * ∑ k ∈ s, ‖a k‖ ^ 2 := by
  have ht : ‖∑ k ∈ s, a k • u k‖ ≤ ∑ k ∈ s, ‖u k‖ * ‖a k‖ := by
    simpa only [norm_smul, mul_comm] using norm_sum_le s (fun k => a k • u k)
  have hp : (0 : ℝ) ≤ ∑ k ∈ s, ‖u k‖ * ‖a k‖ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hp |>.mpr ht).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun k => ‖u k‖) (fun k => ‖a k‖))
theorem norm_hasSum_smul_sq_le (u : ℕ → V) (a : ℕ → ℂ) (v : V)
    (hu : Summable (fun k => ‖u k‖ ^ 2))
    (ha : Summable (fun k => ‖a k‖ ^ 2))
    (hv : HasSum (fun k => a k • u k) v) :
    ‖v‖ ^ 2 ≤ (∑' k, ‖u k‖ ^ 2) * ∑' k, ‖a k‖ ^ 2 := by
  apply le_of_tendsto (hv.tendsto_sum_nat.norm.pow 2)
  apply Filter.Eventually.of_forall
  intro N
  refine (norm_sum_smul_sq_le u a (Finset.range N)).trans ?_
  exact mul_le_mul
    (hu.sum_le_tsum _ (fun k _ => sq_nonneg _))
    (ha.sum_le_tsum _ (fun k _ => sq_nonneg _))
    (Finset.sum_nonneg fun k _ => sq_nonneg _)
    (tsum_nonneg fun k => sq_nonneg _)
theorem norm_hasSum_power_smul_sq_le (u : ℕ → V) (z : ℂ) (v : V)
    (hz : ‖z‖ < 1) (hu : Summable (fun k => ‖u k‖ ^ 2))
    (hv : HasSum (fun k => z ^ k • u k) v) :
    ‖v‖ ^ 2 ≤ (∑' k, ‖u k‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have he (k : ℕ) : ‖z ^ k‖ ^ 2 = (‖z‖ ^ 2) ^ k := by
    rw [norm_pow, pow_right_comm]
  have hg := hasSum_geometric_of_lt_one (sq_nonneg ‖z‖) hz2
  have hg' : HasSum (fun k : ℕ => ‖z ^ k‖ ^ 2) (1 - ‖z‖ ^ 2)⁻¹ := by
    simpa only [he] using hg
  have h := norm_hasSum_smul_sq_le u (fun k => z ^ k) v hu hg'.summable hv
  simpa only [hg'.tsum_eq, div_eq_mul_inv] using h
omit [NormedSpace ℂ V] in
theorem norm_sq_change_le_of_energy (u v : V) (M e : ℝ)
    (he : 0 ≤ e) (hm : ‖u‖ ^ 2 ≤ M)
    (hchange : ‖v - u‖ ≤ e * Real.sqrt (M - ‖u‖ ^ 2)) :
    ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ M * (e + e ^ 2) := by
  have hM : 0 ≤ M := (sq_nonneg _).trans hm
  have hs := Real.sq_sqrt (sub_nonneg.mpr hm)
  have hs0 := Real.sqrt_nonneg (M - ‖u‖ ^ 2)
  have htri : ‖v‖ ≤ ‖u‖ + e * Real.sqrt (M - ‖u‖ ^ 2) := by
    calc
      ‖v‖ = ‖u + (v - u)‖ := by congr 1; abel
      _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) hchange
  have htri2 : ‖v‖ ^ 2 ≤ (‖u‖ + e * Real.sqrt (M - ‖u‖ ^ 2)) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hamgm : 2 * ‖u‖ * Real.sqrt (M - ‖u‖ ^ 2) ≤ M := by
    nlinarith [sq_nonneg (‖u‖ - Real.sqrt (M - ‖u‖ ^ 2))]
  have hcross := mul_le_mul_of_nonneg_left hamgm he
  have htail := mul_nonneg (sq_nonneg e) (sq_nonneg ‖u‖)
  nlinarith [sq_nonneg (e * Real.sqrt (M - ‖u‖ ^ 2))]
theorem norm_power_series_sub_constant_le (u : ℕ → V) (z : ℂ) (v : V) (M : ℝ)
    (hz : ‖z‖ < 1) (hu : Summable (fun k => ‖u k‖ ^ 2))
    (hM : (∑' k, ‖u k‖ ^ 2) ≤ M)
    (hv : HasSum (fun k => z ^ k • u k) v) :
    ‖v - u 0‖ ≤ ‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2) * Real.sqrt (M - ‖u 0‖ ^ 2) := by
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hd : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr hz2
  have hsplit := hu.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  have htail : (∑' k : ℕ, ‖u (k + 1)‖ ^ 2) ≤ M - ‖u 0‖ ^ 2 := by linarith
  have htail0 : 0 ≤ ∑' k : ℕ, ‖u (k + 1)‖ ^ 2 := tsum_nonneg fun k => sq_nonneg _
  have hm : 0 ≤ M - ‖u 0‖ ^ 2 := htail0.trans htail
  have hv' : HasSum (fun k : ℕ => z ^ (k + 1) • u (k + 1)) (v - u 0) := by
    simpa only [Finset.sum_range_one, pow_zero, one_smul] using
      (hasSum_nat_add_iff' 1).mpr hv
  have he (k : ℕ) : ‖z ^ (k + 1)‖ ^ 2 = ‖z‖ ^ 2 * (‖z‖ ^ 2) ^ k := by
    rw [norm_pow, pow_right_comm, pow_succ, mul_comm]
  have ha : HasSum (fun k : ℕ => ‖z ^ (k + 1)‖ ^ 2)
      (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2)⁻¹) := by
    simpa only [he] using
      (hasSum_geometric_of_lt_one (sq_nonneg ‖z‖) hz2).mul_left (‖z‖ ^ 2)
  have hsq := norm_hasSum_smul_sq_le (fun k => u (k + 1))
    (fun k => z ^ (k + 1)) (v - u 0) ((summable_nat_add_iff 1).mpr hu) ha.summable hv'
  rw [ha.tsum_eq] at hsq
  have hsq' : ‖v - u 0‖ ^ 2 ≤
      (M - ‖u 0‖ ^ 2) * (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2)⁻¹) :=
    hsq.trans (mul_le_mul_of_nonneg_right htail (by positivity))
  have hrhs : (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2) * Real.sqrt (M - ‖u 0‖ ^ 2)) ^ 2 =
      (M - ‖u 0‖ ^ 2) * (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2)⁻¹) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hm]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rwa [hrhs]
theorem norm_sq_change_of_power_series (u : ℕ → V) (z : ℂ) (v : V) (M : ℝ)
    (hz : ‖z‖ < 1) (hu : Summable (fun k => ‖u k‖ ^ 2))
    (hM : (∑' k, ‖u k‖ ^ 2) ≤ M)
    (hv : HasSum (fun k => z ^ k • u k) v) :
    ‖v‖ ^ 2 - ‖u 0‖ ^ 2 ≤ M *
      (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2) + (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2) := by
  apply norm_sq_change_le_of_energy (u 0) v M _ (by positivity)
  · exact (hu.le_tsum 0 (fun k _ => sq_nonneg _)).trans hM
  · exact norm_power_series_sub_constant_le u z v M hz hu hM hv
end EHP
