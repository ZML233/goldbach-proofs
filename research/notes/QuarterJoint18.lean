import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QuarterFifth.Joint18
open Finset

theorem joint {M D₂ D₃ D₄ small bad B extra C : ℝ}
    (hc : C = small+bad+M+D₂+D₃+D₄) (hb : B = D₃+extra) :
    C-B = M+D₂-extra+small+bad+D₄ := by linarith

theorem centered {X G d C B K u v : ℝ}
    (hx : X = G-d/0.249+C+u) (hb : B = K*d+v) :
    X-(G-d) = (C-B)-(1/0.249-K-1)*d+u+v := by
  rw [hx,hb]
  ring

theorem fixedGate {U d K c e : ℝ} (hu : U ≤ 0.05507)
    (hd : 0.044787 ≤ d) (hk : K ≤ 1.94803)
    (hc : c ≤ 0.000119) (he : e ≤ 0.00001) :
    c+U-(1/0.249-K-1)*d+e < 0.00736699 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ d by linarith)]

theorem rowBound (s : Finset ℕ) (k : ℕ → ℕ → ℝ) (D T : ℝ)
    (hd : ∀ i ∈ s, k i i ≤ D)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → k i j ≤ T) (hp : 0 ≤ T) :
    ∑ i ∈ s, ∑ j ∈ s, k i j ≤ (s.card : ℝ)*(D+s.card*T) := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i = j then D else 0) + T) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases h : i = j
      · subst j
        simp only
        exact (hd i hi).trans (le_add_of_nonneg_right hp)
      · simpa [h] using ht i hi j hj h
    _ = ∑ _i ∈ s, (D+s.card*T) := by
      apply sum_congr rfl
      intro i hi
      simp [sum_add_distrib, hi]
    _ = _ := by simp

theorem absorb {m c D T : ℝ} (hm : 0 < m) (hc : 0 < c)
    (ht : T ≤ c/2) (h : c*m^2 ≤ m*(D+m*T)) :
    m ≤ 2*D/c := by
  apply (le_div_iff₀ hc).2
  have hh : c*m ≤ D+m*T := by
    apply le_of_mul_le_mul_left _ hm
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ht hm.le]

theorem balance : (1:ℝ)/2+1/3 = 5/6 ∧ 1-1/3/2 = (5:ℝ)/6 ∧
    2*(5/6 : ℝ)-1 = 2/3 ∧ (2:ℝ)/3 < 71/75 := by norm_num

#print axioms joint
#print axioms centered
#print axioms fixedGate
#print axioms rowBound
#print axioms absorb
#print axioms balance
end QuarterFifth.Joint18

