import Conjectures.Erdos.P114.M0959
import Conjectures.Erdos.P114.M1400
import Conjectures.Erdos.P114.M0021
open Inclusion
open Inclusion.IntervalDyadicReal
namespace EHP
def quarticRInterval (T : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  let S := (Interval.singleton 1).sub (T.pow 2)
  sqrtDyadicInterval (((Interval.singleton 1).add S).add (S.pow 2)) prec
def quarticUInterval (T : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  sqrtDyadicInterval
    ((((Interval.singleton 2).mul (quarticRInterval T prec)).add (Interval.singleton 3)).sub (T.pow 2)) prec
def quarticVInterval (T : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  ((sqrtDyadicInterval (Interval.singleton 3) prec).mul
    ((Interval.singleton 1).sub (T.pow 2))).mul
      (positiveInverseInterval (quarticUInterval T prec) prec)
theorem quarticRInterval_correct (T : Interval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticR t ∈ quarticRInterval T prec := by
  have h1 : (1 : ℝ) ∈ Interval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (Interval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert Interval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have hS := IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)
  exact sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.add_mem h1 hS) (IntervalDyadicReal.pow_mem 2 hS))
theorem quarticUInterval_correct (T : Interval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticU t ∈ quarticUInterval T prec := by
  have h2 : (2 : ℝ) ∈ Interval.singleton (2 : Dyadic) := IntervalDyadicReal.natCast_mem 2
  have h3 : (3 : ℝ) ∈ Interval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  exact sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.sub_mem
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem h2 (quarticRInterval_correct T prec t ht)) h3)
      (IntervalDyadicReal.pow_mem 2 ht))
theorem quarticVInterval_correct (T : Interval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticV t ∈ quarticVInterval T prec := by
  have h1 : (1 : ℝ) ∈ Interval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (Interval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert Interval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have h3 : (3 : ℝ) ∈ Interval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  have H := IntervalDyadicReal.mul_mem
    (IntervalDyadicReal.mul_mem (sqrtDyadicInterval_correct _ prec _ h3)
      (IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)))
    (positiveInverseInterval_correct _ prec _ (quarticUInterval_correct T prec t ht))
  simpa only [quarticV, div_eq_mul_inv, quarticVInterval] using H
noncomputable def quarticChartValue (sheet : Fin 4) (t : ℝ) : ℂ :=
  match sheet.val with
  | 0 => (t : ℂ) + quarticU t
  | 1 => (t : ℂ) - quarticU t
  | 2 => -(t : ℂ) + Complex.I * (quarticV t : ℂ)
  | _ => -(t : ℂ) - Complex.I * (quarticV t : ℂ)
def quarticChartBox (sheet : Fin 4) (T : Interval Dyadic) (prec : ℕ) : ComplexDyadicInterval :=
  match sheet.val with
  | 0 => ComplexDyadicInterval.real (T.add (quarticUInterval T prec))
  | 1 => ComplexDyadicInterval.real (T.sub (quarticUInterval T prec))
  | 2 => ⟨T.neg, quarticVInterval T prec⟩
  | _ => ⟨T.neg, (quarticVInterval T prec).neg⟩
theorem quarticChartBox_correct (sheet : Fin 4) (T : Interval Dyadic) (prec : ℕ)
    (t : ℝ) (ht : t ∈ T) : (quarticChartBox sheet T prec).Contains (quarticChartValue sheet t) := by
  have hu := quarticUInterval_correct T prec t ht
  have hv := quarticVInterval_correct T prec t ht
  fin_cases sheet
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_add] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.add_mem ht hu)
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_sub] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.sub_mem ht hu)
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (quarticV t) (IntervalDyadicReal.neg_mem ht) hv
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (-quarticV t)
        (IntervalDyadicReal.neg_mem ht) (IntervalDyadicReal.neg_mem hv)
def quarticParameterCell (j : ℕ) : Interval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((j : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat (((j : ℚ) + 1) / 128) 60).ub
theorem quarticParameterCell_correct (j : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((j : ℝ) / 128) (((j : ℝ) + 1) / 128)) : t ∈ quarticParameterCell j := by
  have hl := IntervalDyadicReal.ratCast_mem ((j : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem (((j : ℚ) + 1) / 128) 60
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] at hl hu
  exact Interval.mem_Icc_of_le hl ht.1 ht.2 hu
theorem quarticParameterCell_cover (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin 128, t ∈ quarticParameterCell j := by
  obtain ⟨j, hj⟩ := unitInterval_partition 128 (by norm_num) t ht
  exact ⟨j, quarticParameterCell_correct j t hj⟩
end EHP
