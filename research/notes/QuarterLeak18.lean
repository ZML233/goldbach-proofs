import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QuarterFifth.Leak18
open Finset
noncomputable section

theorem markCost (k : ℕ) :
    4*k*3^k ≤ 12*(2^k)^2 := by
  have aux (n : ℕ) : n*3^n + 3*3^n ≤ 3*4^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, pow_succ]
      nlinarith [Nat.zero_le (n*3^n)]
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  norm_num
  nlinarith [aux k, Nat.zero_le (3^k)]

theorem unionCost (I J : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i)
    (hit : ∀ i ∈ I, ∃ p ∈ J, p ∣ i) :
    ∑ i ∈ I, f i ≤ ∑ p ∈ J, ∑ i ∈ I, if p ∣ i then f i else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨p,hp,hd⟩ := hit i hi
  have h := single_le_sum (s := J) (f := fun q => if q ∣ i then f i else 0)
    (fun q _ => by split; exact hf i hi; exact le_rfl) hp
  simpa [hd] using h

theorem leakRate {C W e : ℝ} (hw : W ≤ 0.07712)
    (he : e ≤ 0.000001)
    (hc : C ≤ (0.001 / 0.249^2)*W + e) :
    C ≤ 0.001245 := by
  norm_num at hc
  linarith

theorem roughGate {smallR smallP roughR roughP badR badP : ℝ}
    (hs : smallR ≤ 0.001245) (hp : 0 ≤ smallP)
    (hb : badR ≤ 0.000005) (hq : 0 ≤ badP)
    (hr : roughR - roughP ≤ 0.13963) :
    (smallR+badR+roughR)-(smallP+badP+roughP) ≤ 0.14088 := by
  linarith

#print axioms markCost
#print axioms unionCost
#print axioms leakRate
#print axioms roughGate
end
end QuarterFifth.Leak18


