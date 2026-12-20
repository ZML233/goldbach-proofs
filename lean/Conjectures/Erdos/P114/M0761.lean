import Conjectures.Erdos.P114.M0756
import Conjectures.Erdos.P114.M0747
open Inclusion
open Inclusion.IntervalDyadicReal
namespace EHP
def sineStepEnclosure : Interval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 14148120384212744 60)
    (Dyadic.ofIntWithPrec 14148120384212745 60)
def cosineStepEnclosure : Interval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 1152834691737939371 60)
    (Dyadic.ofIntWithPrec 1152834691737939372 60)
theorem sineStepEnclosure_correct : Real.sin (Real.pi / 256) ∈ sineStepEnclosure := by
  apply Interval.mem_map_Icc Dyadic.toReal
  · convert sin_pi_div_256_enclosure.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert sin_pi_div_256_enclosure.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
theorem cosineStepEnclosure_correct : Real.cos (Real.pi / 256) ∈ cosineStepEnclosure := by
  apply Interval.mem_map_Icc Dyadic.toReal
  · convert cos_pi_div_256_enclosure.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert cos_pi_div_256_enclosure.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
def trigGrid : ℕ → Interval Dyadic × Interval Dyadic
  | 0 => (.singleton 0, .singleton 1)
  | n + 1 =>
    let z := trigGrid n
    (roundDyadicInterval ((z.1.mul cosineStepEnclosure).add (z.2.mul sineStepEnclosure)) 60,
      roundDyadicInterval ((z.2.mul cosineStepEnclosure).sub (z.1.mul sineStepEnclosure)) 60)
theorem trigGrid_correct (n : ℕ) :
    Real.sin ((n : ℝ) * Real.pi / 256) ∈ (trigGrid n).1 ∧
    Real.cos ((n : ℝ) * Real.pi / 256) ∈ (trigGrid n).2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, Real.cos_zero, trigGrid]
    constructor
    · change (0 : ℝ) ∈ (Interval.singleton (0 : Dyadic)).map Dyadic.toReal
      convert Interval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1
      norm_num [Dyadic.toReal]
    · change (1 : ℝ) ∈ (Interval.singleton (1 : Dyadic)).map Dyadic.toReal
      convert Interval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
      change (1 : ℝ) = ((1 : ℚ) : ℝ)
      norm_num
  | succ n ih =>
    have heq : ((n + 1 : ℕ) : ℝ) * Real.pi / 256 =
        (n : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
    rw [heq, Real.sin_add, Real.cos_add]
    exact ⟨roundDyadicInterval_correct _ 60 _ (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem ih.1 cosineStepEnclosure_correct)
      (IntervalDyadicReal.mul_mem ih.2 sineStepEnclosure_correct)),
      roundDyadicInterval_correct _ 60 _ (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ih.2 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ih.1 sineStepEnclosure_correct))⟩
end EHP
