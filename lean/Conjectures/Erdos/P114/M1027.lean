import Conjectures.Erdos.P114.M0959
open Inclusion
open Inclusion.IntervalDyadicReal
namespace EHP
def dyadicEnclosureCheck (I : Interval Dyadic) (lo hi : Dyadic) : Bool :=
  match I.lb, I.ub with
  | some a, some b => decide (lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat)
  | _, _ => false
theorem dyadicEnclosureCheck_sound (I : Interval Dyadic) (lo hi : Dyadic)
    (hcheck : dyadicEnclosureCheck I lo hi = true) (x : ℝ) (hx : x ∈ I) :
    x ∈ (Interval.Icc lo hi : Interval Dyadic) := by
  rcases I with ⟨a, b⟩
  cases a with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe a =>
    cases b with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe b =>
      have hab : a.toReal ≤ x ∧ x ≤ b.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, Interval.mem_def, Interval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hc : lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat := of_decide_eq_true hcheck
      exact Interval.mem_map_Icc Dyadic.toReal
        ((Rat.cast_le.mpr hc.1).trans hab.1) (hab.2.trans (Rat.cast_le.mpr hc.2))
def complexEnclosureCheck (I : ComplexDyadicInterval) (a b c d : Dyadic) : Bool :=
  dyadicEnclosureCheck I.re a b && dyadicEnclosureCheck I.im c d
theorem complexEnclosureCheck_sound (I : ComplexDyadicInterval) (a b c d : Dyadic)
    (hcheck : complexEnclosureCheck I a b c d = true) (z : ℂ) (hz : I.Contains z) :
    (ComplexDyadicInterval.mk (.Icc a b) (.Icc c d)).Contains z := by
  simp only [complexEnclosureCheck, Bool.and_eq_true] at hcheck
  exact ⟨dyadicEnclosureCheck_sound I.re a b hcheck.1 z.re hz.1,
    dyadicEnclosureCheck_sound I.im c d hcheck.2 z.im hz.2⟩
def intervalEnclosureCheck (I J : Interval Dyadic) : Bool :=
  match J.lb, J.ub with
  | some lo, some hi => dyadicEnclosureCheck I lo hi
  | _, _ => false
theorem intervalEnclosureCheck_sound (I J : Interval Dyadic)
    (hcheck : intervalEnclosureCheck I J = true) (x : ℝ) (hx : x ∈ I) : x ∈ J := by
  rcases J with ⟨lo, hi⟩
  cases lo with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe lo =>
    cases hi with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe hi => exact dyadicEnclosureCheck_sound I lo hi hcheck x hx
end EHP
