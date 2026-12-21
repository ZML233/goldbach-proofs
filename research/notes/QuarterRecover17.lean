import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace QuarterFifth.Recover17
open Finset
noncomputable section

theorem squareError {ι : Type} (I : Finset ι) (u r : ι → ℝ)
    (S M : ℝ) (hs : S = M + ∑ i ∈ I, u i * r i)
    (hu : ∀ i ∈ I, |u i| ≤ 1) :
    |S-M| ≤ ∑ i ∈ I, |r i| := by
  rw [hs,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu i hi)

theorem innerCover (I : Finset ℕ) (n w : ℕ → ℝ) (m E A X h : ℝ)
    (hm : 0 ≤ m) (hc : A ≤ (∑ i ∈ I, n i) + h)
    (hs : (∑ i ∈ I, w i) ≤ X)
    (hr : ∀ i ∈ I, |w i - m*n i| ≤ E) :
    m*A - (I.card*E + m*h) ≤ X := by
  have ht : (∑ i ∈ I, (m*n i-w i)) ≤ ∑ _i ∈ I, E :=
    sum_le_sum fun i hi => by linarith only [(abs_le.mp (hr i hi)).1]
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ht
  linarith [mul_le_mul_of_nonneg_left hc hm]

theorem fourParts (a s c p w g : ℝ) (hs : s = a+c+p) :
    4*w-a = (4-1/g)*w + (w/g-s) + c + p := by
  rw [hs]
  simp only [div_eq_mul_inv]
  ring

theorem signedRecovery (G d Spos Sneg Cpos Cneg Lpos Lneg g : ℝ) :
    G+(Spos-Cpos-Lpos)-(Sneg-Cneg-Lneg) =
      G-d/g+(Cneg-Cpos)+(Lneg-Lpos)+(Spos-Sneg+d/g) := by ring

theorem gate {G d C e : ℝ} (hg : G ≤ 0.04634) (hd : 0.044787 ≤ d)
    (hc : C ≤ 0.14088) (he : e ≤ 0.00001) :
    G-d/0.249+C+e < 0.00736699 := by
  have hdv : 0.179867 < d/0.249 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<0.249)]
    linarith
  linarith only [hg, hdv, hc, he]

#print axioms squareError
#print axioms innerCover
#print axioms fourParts
#print axioms signedRecovery
#print axioms gate
end
end QuarterFifth.Recover17


