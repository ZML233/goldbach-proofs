import Conjectures.Erdos.P114.M1414
import Conjectures.Erdos.P114.M1422
namespace EHP
theorem parameterRanges_cover (rs : List (ℕ × ℕ))
    (hcover : ∀ j : Fin 128, ∃ r ∈ rs, r.1 ≤ j.val ∧ j.val + 1 ≤ r.2)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r ∈ rs, t ∈ Set.Icc ((r.1 : ℝ) / 128) ((r.2 : ℝ) / 128) := by
  obtain ⟨j, hj⟩ := unitInterval_partition 128 (by norm_num) t ht
  obtain ⟨r, hr, hlo, hhi⟩ := hcover j
  refine ⟨r, hr, ?_, ?_⟩
  · have H : (r.1 : ℝ) ≤ j.val := by exact_mod_cast hlo
    exact (div_le_div_of_nonneg_right H (by norm_num)).trans hj.1
  · have H : (j.val : ℝ) + 1 ≤ r.2 := by exact_mod_cast hhi
    exact hj.2.trans (div_le_div_of_nonneg_right H (by norm_num))
theorem quarticComparison_of_parameterRanges (sheet : Fin 4) (rs : List (ℕ × ℕ))
    (hcover : ∀ j : Fin 128, ∃ r ∈ rs, r.1 ≤ j.val ∧ j.val + 1 ≤ r.2)
    (hbounds : ∀ r ∈ rs, ∀ t ∈ Set.Icc ((r.1 : ℝ) / 128) ((r.2 : ℝ) / 128),
      quarticChartValue sheet t ≠ 0 → QuarticNormalizedComparison (quarticChartValue sheet t))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    QuarticNormalizedComparison (quarticChartValue sheet t) := by
  obtain ⟨r, hr, hrt⟩ := parameterRanges_cover rs hcover t ht
  exact hbounds r hr t hrt (quarticChartValue_ne_zero sheet t ht)
end EHP
