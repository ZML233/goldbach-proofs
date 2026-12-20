import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
open Inclusion
open Inclusion.IntervalDyadicReal
namespace EHP
def roundDyadicInterval (I : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat lo.toRat prec).lb
        (IntervalDyadicReal.rat hi.toRat prec).ub
  | _, _ => .univ _
theorem roundDyadicInterval_correct (I : Interval Dyadic) (prec : ℕ)
    (x : ℝ) (hx : x ∈ I) : x ∈ roundDyadicInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact Interval.mem_map_univ Dyadic.toReal x
  | coe lo =>
    cases hi with
    | top => exact Interval.mem_map_univ Dyadic.toReal x
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, Interval.mem_def, Interval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hlo : lo.toReal ∈ (IntervalDyadicReal.rat lo.toRat prec).map Dyadic.toReal :=
        IntervalDyadicReal.ratCast_mem lo.toRat prec
      have hhi : hi.toReal ∈ (IntervalDyadicReal.rat hi.toRat prec).map Dyadic.toReal :=
        IntervalDyadicReal.ratCast_mem hi.toRat prec
      exact Interval.mem_Icc_of_le hlo hb.1 hb.2 hhi
end EHP
