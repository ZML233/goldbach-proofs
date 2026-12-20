import Conjectures.Erdos.P114.M0747
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
open Inclusion
open Inclusion.IntervalDyadicReal
namespace EHP
def rationalSqrtLower (x : ℚ) (prec : ℕ) : ℚ :=
  (Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) / (2 : ℚ) ^ prec
def rationalSqrtUpper (x : ℚ) (prec : ℕ) : ℚ :=
  ((Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) + 1) / (2 : ℚ) ^ prec
theorem rationalSqrt_bounds (x : ℚ) (hx : 0 ≤ x) (prec : ℕ) :
    (rationalSqrtLower x prec : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) ≤ (rationalSqrtUpper x prec : ℝ) := by
  let N := ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊
  let m := Nat.sqrt N
  let S : ℝ := (2 : ℝ) ^ prec
  have hS : 0 < S := by dsimp [S]; positivity
  have hN : (N : ℝ) ≤ (x : ℝ) * S ^ 2 := by
    have H : (N : ℚ) ≤ x * ((2 : ℚ) ^ prec) ^ 2 :=
      Nat.floor_le (mul_nonneg hx (sq_nonneg ((2 : ℚ) ^ prec)))
    have H' : ((N : ℚ) : ℝ) ≤ ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr H
    simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using H'
  have hN' : (x : ℝ) * S ^ 2 < (N : ℝ) + 1 := by
    have H : x * ((2 : ℚ) ^ prec) ^ 2 < (N : ℚ) + 1 :=
      Nat.lt_floor_add_one (x * ((2 : ℚ) ^ prec) ^ (2 : ℕ))
    have H' : ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) < (((N : ℚ) + 1 : ℚ) : ℝ) := Rat.cast_lt.mpr H
    simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_one] using H'
  have hm : (m : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hm' : (N : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.succ_le_succ_sqrt' N
  constructor
  · simp only [rationalSqrtLower, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    change (m : ℝ) / S ≤ Real.sqrt (x : ℝ)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
    exact hm.trans hN
  · simp only [rationalSqrtUpper, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    change Real.sqrt (x : ℝ) ≤ ((m : ℝ) + 1) / S
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
    exact hN'.le.trans hm'
def sqrtDyadicInterval (I : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat (rationalSqrtLower (max 0 lo.toRat) prec) prec).lb
        (IntervalDyadicReal.rat (rationalSqrtUpper (max 0 hi.toRat) prec) prec).ub
  | _, _ => .univ _
theorem sqrt_nonnegative_clamp (x : ℝ) : Real.sqrt (max 0 x) = Real.sqrt x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx), Real.sqrt_zero,
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
theorem sqrtDyadicInterval_correct (I : Interval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : Real.sqrt x ∈ sqrtDyadicInterval I prec := by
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
      have hlo := (rationalSqrt_bounds (max 0 lo.toRat) (le_max_left _ _) prec).1
      have hhi := (rationalSqrt_bounds (max 0 hi.toRat) (le_max_left _ _) prec).2
      have hmaxlo : Real.sqrt ((max 0 lo.toRat : ℚ) : ℝ) = Real.sqrt lo.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact sqrt_nonnegative_clamp _
      have hmaxhi : Real.sqrt ((max 0 hi.toRat : ℚ) : ℝ) = Real.sqrt hi.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact sqrt_nonnegative_clamp _
      rw [hmaxlo] at hlo
      rw [hmaxhi] at hhi
      have hl := hlo.trans (Real.sqrt_le_sqrt hb.1)
      have hh := (Real.sqrt_le_sqrt hb.2).trans hhi
      exact Interval.mem_Icc_of_le
        (IntervalDyadicReal.ratCast_mem (rationalSqrtLower (max 0 lo.toRat) prec) prec)
        hl hh
        (IntervalDyadicReal.ratCast_mem (rationalSqrtUpper (max 0 hi.toRat) prec) prec)
end EHP
