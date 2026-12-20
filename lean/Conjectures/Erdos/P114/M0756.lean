import Conjectures.Erdos.P114.M0022
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Basic
noncomputable section
namespace EHP
theorem pi_grid_center_error :
    |Real.pi / 256 - (314159265358979323846 : ℝ) / 25600000000000000000000| ≤
      1 / 10000000000000000000000 := by
  rw [abs_le]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
theorem sin_pi_div_256_enclosure :
    Real.sin (Real.pi / 256) ∈ Set.Icc
      ((14148120384212744 : ℝ) / 1152921504606846976)
      ((14148120384212745 : ℝ) / 1152921504606846976) := by
  apply sin_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [sinTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [sinTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [Nat.factorial]
  · exact pi_grid_center_error
theorem cos_pi_div_256_enclosure :
    Real.cos (Real.pi / 256) ∈ Set.Icc
      ((1152834691737939371 : ℝ) / 1152921504606846976)
      ((1152834691737939372 : ℝ) / 1152921504606846976) := by
  apply cos_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [cosTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [cosTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [Nat.factorial]
  · exact pi_grid_center_error
end EHP
