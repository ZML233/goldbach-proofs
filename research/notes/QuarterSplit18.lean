import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuarterFifth.Split18
open Finset

lemma product_floor (r : ℕ) (l : List ℕ) (h : ∀ p ∈ l, r < p) :
    (r+1)^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ, Nat.mul_comm, List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem ranks {m r : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (h : ∀ p ∈ m.primeFactorsList, r < p) (hu : m < (r+1)^5) :
    m.primeFactorsList.length = 2 ∨ m.primeFactorsList.length = 3 ∨
    m.primeFactorsList.length = 4 := by
  have hp := Nat.prod_primeFactorsList (n := m) (by omega)
  have lo : 2 ≤ m.primeFactorsList.length := by
    cases he : m.primeFactorsList with
    | nil => simp [he] at hp; omega
    | cons p l =>
      have hh := Nat.prime_of_mem_primeFactorsList (n := m) (p := p) (by simp [he])
      cases l with
      | nil => simp [he] at hp; exact (hc (hp ▸ hh)).elim
      | cons => simp
  have b := product_floor r _ h
  rw [hp] at b
  have hi : m.primeFactorsList.length < 5 := by
    by_contra! hn
    exact (not_le_of_gt hu) ((Nat.pow_le_pow_right (by omega : 0 < r+1) hn).trans b)
  omega

theorem signed_split (I : Finset ℕ) (r : ℕ) (w H : ℕ → ℝ)
    (hr : ∀ m ∈ I, r < m.minFac →
      m.primeFactorsList.length = 2 ∨ m.primeFactorsList.length = 3 ∨
      m.primeFactorsList.length = 4)
    (hh : ∀ m ∈ I, r < m.minFac → H m = 1) :
    (∑ m ∈ I, w m * H m) =
    (∑ m ∈ I, if m.minFac ≤ r then w m * H m else 0) +
    ∑ k ∈ ({2,3,4} : Finset ℕ), ∑ m ∈ I,
      if r < m.minFac ∧ m.primeFactorsList.length = k then w m else 0 := by
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  by_cases h : m.minFac ≤ r
  · simp [h, not_lt.mpr h]
  have t := lt_of_not_ge h
  rcases hr m hm t with e|e|e <;> simp [e, hh m hm t, h, t]

theorem support_cap (k : ℕ) (h : (410000001 : ℕ) + 60000000*k < 1000000000) :
    k + 4 ≤ 13 := by omega

theorem four_budget :
    (220 : ℝ)*0.004^3/(144*0.249^4*0.06*2.8) < 0.000152 := by norm_num

theorem gate {mid two three fourR fourP : ℝ}
    (h : mid + two + three ≤ 0.139478)
    (hr : fourR ≤ 0.000152) (hp : 0 ≤ fourP) :
    mid + two + three + (fourR-fourP) ≤ 0.13963 := by linarith

#print axioms product_floor
#print axioms ranks
#print axioms signed_split
#print axioms support_cap
#print axioms four_budget
#print axioms gate
end QuarterFifth.Split18
