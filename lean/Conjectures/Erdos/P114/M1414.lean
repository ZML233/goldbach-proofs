import Conjectures.Erdos.P114.M1408
open Inclusion
namespace EHP
def quarticParameterRange (lo hi : ℕ) : Interval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((lo : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat ((hi : ℚ) / 128) 60).ub
theorem quarticParameterRange_correct (lo hi : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((lo : ℝ) / 128) ((hi : ℝ) / 128)) :
    t ∈ quarticParameterRange lo hi := by
  have hl := IntervalDyadicReal.ratCast_mem ((lo : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem ((hi : ℚ) / 128) 60
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hl hu
  exact Interval.mem_Icc_of_le hl ht.1 ht.2 hu
theorem quarticChartValue_ne_zero (sheet : Fin 4) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quarticChartValue sheet t ≠ 0 := by
  apply quartic_parameter_root_ne_zero (quarticNu t)
  apply (quartic_chart_roots t ht _).mpr
  fin_cases sheet <;> simp [quarticChartValue]
theorem quarticChartValue_conjugate (t : ℝ) :
    quarticChartValue 3 t = star (quarticChartValue 2 t) := by
  simp [quarticChartValue, sub_eq_add_neg]
end EHP
