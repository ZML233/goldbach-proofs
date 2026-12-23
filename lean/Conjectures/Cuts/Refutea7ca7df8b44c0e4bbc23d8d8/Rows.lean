import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- SPDX-License-Identifier: Apache-2.0

/-!
# Binomial coefficients with the factor at two removed

Independent specialization for the prime 2 of the common-divisor method in
ZeHua Lu, *Prime divisors of quotients of consecutive products and a problem
of Erdős*, December 22, 2026. https://doi.org/10.5281/zenodo.25519038.
The two rows have the same length. Their odd parts agree and each omitted
cofactor has logarithm at most the logarithm of its row index.
-/

namespace Paired686

def removed (a k : ℕ) := 2 ^ (a.choose k).factorization 2
def core (a k : ℕ) := a.choose k / removed a k

theorem removed_pos (a k : ℕ) : 0 < removed a k :=
  Nat.pow_pos (by decide)

theorem removed_le {a k : ℕ} (hp : 0 < a) : removed a k ≤ a :=
  Nat.pow_factorization_choose_le hp

theorem removed_le_add (a k : ℕ) : removed a k ≤ a+1 := by
  by_cases h : 0 < a
  · exact (removed_le h).trans (Nat.le_succ _)
  obtain rfl : a = 0 := by omega
  cases k <;> simp [removed]

theorem split_core (a k : ℕ) : a.choose k = removed a k * core a k := by
  exact (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm

theorem core_pos {a k : ℕ} (h : k ≤ a) : 0 < core a k := by
  have he := Nat.choose_pos h
  rw [split_core] at he
  exact Nat.pos_of_mul_pos_left he

theorem core_mul_pow {a b k e : ℕ} (ha : k ≤ a)
    (he : b.choose k = 2^e * a.choose k) : core b k = core a k := by
  have hu : removed b k = 2^e * removed a k := by
    unfold removed
    rw [he, Nat.factorization_mul (by positivity) (Nat.choose_pos ha).ne',
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, pow_add]
  apply Nat.eq_of_mul_eq_mul_left (removed_pos b k)
  rw [← split_core, he, hu, mul_assoc, ← split_core]

noncomputable def rowCharge (k a b : ℕ) : ℝ :=
  (k:ℝ)*Real.log (2*k) + (Real.log (2+(a:ℝ)) + Real.log (2+(b:ℝ)))

theorem row_log {a l N : ℕ} (hl : 0 < l) (hN : 0 < N)
    (ha : 2*l ≤ a) (hc : core a l = N) :
    (l:ℝ)*Real.log (2+a) ≤ (l:ℝ)*Real.log (2*l) + Real.log (2+a) + Real.log N := by
  have h : (2+a)^l ≤ (2*l)^l*(2+a)*N := by
    have hi := Nat.pow_le_pow_left (by omega : 2+a ≤ 2*(a+1-l)) l
    rw [mul_pow] at hi
    rw [mul_pow,mul_assoc,mul_assoc]
    refine hi.trans (Nat.mul_le_mul_left _ ?_)
    have hh := Nat.pow_sub_le_descFactorial a l
    rw [Nat.descFactorial_eq_factorial_mul_choose, split_core, hc] at hh
    exact hh.trans (Nat.mul_le_mul (Nat.factorial_le_pow _)
      (Nat.mul_le_mul_right _ ((removed_le_add _ _).trans (by omega))))
  have h' : (2+(a:ℝ))^l ≤ (2*l)^l*(2+a)*(N:ℝ) := by exact_mod_cast h
  have hh := Real.log_le_log (by positivity) h'
  rwa [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh

end Paired686
