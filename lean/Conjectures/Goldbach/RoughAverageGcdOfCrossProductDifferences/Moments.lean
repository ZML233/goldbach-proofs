import Conjectures.Goldbach.Ms01PiltzPowerSubmultAndDivisorMoment
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Finset
noncomputable section
namespace BoxGcd
abbrev Pt := ℕ × ℕ × ℕ
def box (X B H : ℕ) := (Icc 1 X).product ((Icc 1 B).product (Icc 1 H))
def val (u : Pt) := u.1 * u.2.1 * u.2.2
def mult (U : Finset Pt) (k : ℕ) : ℝ := ((U.filter (fun u => val u = k)).card : ℝ)
def lg (P : ℕ) := 1 + Real.log (P : ℝ)

lemma counts (U : Finset Pt) (hu : ∀ u ∈ U, 1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2) (k : ℕ) :
    mult U k ≤ EP.D 3 k := by
  unfold mult
  rw [EP.count_tuples]
  let V := U.filter fun u => val u = k
  have inp (u : ↥V) := hu u.val (mem_filter.mp u.property).1
  have h (u : ↥V) : u.val.1 * u.val.2.1 * u.val.2.2 = k := (mem_filter.mp u.property).2
  have bd (u : ↥V) : u.val.1 ≤ k ∧ u.val.2.1 ≤ k ∧ u.val.2.2 ≤ k := by
    obtain ⟨a,b,c⟩ := inp u
    have t := Nat.mul_le_mul_left (u.val.1 * u.val.2.1) c
    have t1 := Nat.mul_le_mul_left u.val.1 b
    have t2 := Nat.mul_le_mul_right u.val.2.1 a
    have t3 := Nat.mul_le_mul_right u.val.2.2 (Nat.mul_le_mul a b)
    rw [h] at t t3
    simp only [one_mul,mul_one] at *
    omega
  let f (u : ↥V) : EP.Tuples 3 k :=
    ⟨![⟨u.val.1,mem_Icc.mpr ⟨(inp u).1,(bd u).1⟩⟩,
       ⟨u.val.2.1,mem_Icc.mpr ⟨(inp u).2.1,(bd u).2.1⟩⟩,
       ⟨u.val.2.2,mem_Icc.mpr ⟨(inp u).2.2,(bd u).2.2⟩⟩],
     by rw [Fin.prod_univ_three];exact h u⟩
  have inj : Function.Injective f := by
    intro x y e
    have E (i : Fin 3) := congrArg (fun a : EP.Tuples 3 k => (a.val i : ℕ)) e
    exact Subtype.ext (Prod.ext (E 0) (Prod.ext (E 1) (E 2)))
  have H := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at H
  exact_mod_cast H

lemma divisor (k : ℕ) : (k.divisors.card : ℝ) ≤ EP.D 2 k := by
  rw [EP.count_tuples]
  have h (u : ↥k.divisors) := Nat.mem_divisors.mp u.property
  have lo (u : ↥k.divisors) : 1 ≤ u.val :=
    Nat.pos_of_dvd_of_pos (h u).1 (Nat.pos_of_ne_zero (h u).2)
  have hi (u : ↥k.divisors) : u.val ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero (h u).2) (h u).1
  let f (u : ↥k.divisors) : EP.Tuples 2 k :=
    ⟨![⟨u.val,mem_Icc.mpr ⟨lo u,hi u⟩⟩,⟨k/u.val,mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le (lo u)).mpr (by simpa using hi u),
        Nat.div_le_self _ _⟩⟩],
      by rw [Fin.prod_univ_two];exact Nat.mul_div_cancel' (h u).1⟩
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (congrArg (fun a : EP.Tuples 2 k => (a.val 0 : ℕ)) e)
  have H := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at H
  exact_mod_cast H

lemma moment (P k : ℕ) (hp : 1 ≤ P) (hk : 1 ≤ k) :
    ∑ x ∈ Icc 1 P, (EP.D k x : ℝ)^2 ≤ (P:ℝ) * lg P ^ (k^2-1) := by
  refine le_trans ?_ (EP.sum_bound (k^2) P (by rw [pow_two];exact Nat.mul_le_mul hk hk) hp)
  apply sum_le_sum
  intro x hx
  exact_mod_cast EP.power k 2 x hk (by decide) (mem_Icc.mp hx).1
end BoxGcd
