import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
open Filter Set
open scoped Topology BigOperators ENNReal
namespace EHP
theorem ennreal_nonnegative_series_boundary (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (L : ℝ → ℝ≥0∞) (b : ℝ≥0∞) (hlim : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 b))
    (heq : ∀ t : ℝ, 0 < t → t < 1 →
      L t = ∑' k : ℕ, ENNReal.ofReal (a k * t ^ (2 * k))) :
    b = ∑' k : ℕ, ENNReal.ofReal (a k) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  apply le_antisymm
  · apply le_of_tendsto hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    apply tsum_le_tsum
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (ha k) (pow_le_one₀ ht.le (show t ≤ 1 from ht1.le))
  · rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    have hs : Tendsto (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k)))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ S, ENNReal.ofReal (a k))) := by
      have hc : Continuous (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k))) :=
        continuous_finsetSum S (fun k _ =>
          ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow (2 * k))))
      simpa only [one_pow, mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hs hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    exact sum_le_tsum S
end EHP
