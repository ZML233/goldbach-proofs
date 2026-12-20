import Conjectures.Erdos.P114.M0747
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic
open Inclusion
open Inclusion.IntervalDyadicReal
namespace EHP
def positiveInverseInterval (I : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      if 0 < lo.toRat then
        .Icc (IntervalDyadicReal.rat hi.toRat⁻¹ prec).lb
          (IntervalDyadicReal.rat lo.toRat⁻¹ prec).ub
      else .univ _
  | _, _ => .univ _
theorem positiveInverseInterval_correct (I : Interval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : x⁻¹ ∈ positiveInverseInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact Interval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact Interval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, Interval.mem_def, Interval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      dsimp only [positiveInverseInterval]
      split_ifs with hpos
      · have hlo : 0 < lo.toReal := Rat.cast_pos.mpr hpos
        have hxpos : 0 < x := hlo.trans_le hb.1
        have hlow : ((hi.toRat⁻¹ : ℚ) : ℝ) ≤ x⁻¹ := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hxpos hb.2
        have hupp : x⁻¹ ≤ ((lo.toRat⁻¹ : ℚ) : ℝ) := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hlo hb.1
        exact Interval.mem_Icc_of_le
          (IntervalDyadicReal.ratCast_mem hi.toRat⁻¹ prec) hlow hupp
          (IntervalDyadicReal.ratCast_mem lo.toRat⁻¹ prec)
      · exact Interval.mem_map_univ Dyadic.toReal _
end EHP
