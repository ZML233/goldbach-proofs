import Conjectures.Erdos.P114.M0747
open Inclusion
open Inclusion.IntervalDyadicReal
namespace EHP
def dyadicUpperBound (I : Interval Dyadic) : ℚ :=
  match I.ub with
  | some hi => hi.toRat
  | none => 0
def dyadicLowerBound (I : Interval Dyadic) : ℚ :=
  match I.lb with
  | some lo => lo.toRat
  | none => 0
def hasFiniteUpperBound (I : Interval Dyadic) : Bool := I.ub.isSome
def hasFiniteLowerBound (I : Interval Dyadic) : Bool := I.lb.isSome
theorem dyadicUpperBound_correct (I : Interval Dyadic) (x : ℝ) (hx : x ∈ I)
    (hfinite : hasFiniteUpperBound I = true) : x ≤ (dyadicUpperBound I : ℝ) := by
  rcases I with ⟨lo, hi⟩
  cases hi with
  | top => exact False.elim (Bool.false_ne_true hfinite)
  | coe hi =>
    have H := (Interval.mem_def.mp ((IntervalDyadicReal.mem_iff_mem_map).mp hx)).2
    simpa only [Interval.map, WithTop.map_coe, WithTop.coe_le_coe,
      dyadicUpperBound, Dyadic.toReal] using H
theorem dyadicLowerBound_correct (I : Interval Dyadic) (x : ℝ) (hx : x ∈ I)
    (hfinite : hasFiniteLowerBound I = true) : (dyadicLowerBound I : ℝ) ≤ x := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact False.elim (Bool.false_ne_true hfinite)
  | coe lo =>
    have H := (Interval.mem_def.mp ((IntervalDyadicReal.mem_iff_mem_map).mp hx)).1
    simpa only [Interval.map, WithBot.map_coe, WithBot.coe_le_coe,
      dyadicLowerBound, Dyadic.toReal] using H
end EHP
