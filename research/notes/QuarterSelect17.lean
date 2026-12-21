import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuarterFifth.Select17
open Finset
noncomputable section

-- The selected interval and its positive-part switch may depend on the row.
theorem selectRows {ι : Type} (B : Finset ℕ) (allowed : ℕ → ι → Prop)
    (D : ℕ → ι → ℝ) (best : ℕ → ι)
    (valid : ∀ b ∈ B, allowed b (best b))
    (maximal : ∀ b ∈ B, ∀ i, allowed b i → D b i ≤ D b (best b))
    (E : ℝ)
    (upper : ∀ f : ℕ → ι, (∀ b ∈ B, allowed b (f b)) →
      ∀ c : ℕ → ℝ, (∀ b ∈ B, 0 ≤ c b ∧ c b ≤ 1) →
        (∑ b ∈ B, c b * D b (f b)) ≤ E)
    (W : ℕ → ι → ℝ) (J : ℕ → Finset ι)
    (supp : ∀ b ∈ B, ∀ i ∈ J b, allowed b i)
    (pos : ∀ b ∈ B, ∀ i ∈ J b, 0 ≤ W b i)
    (K : ℝ) (mass : ∀ b ∈ B, (∑ i ∈ J b, W b i) ≤ K) (hk : 0 ≤ K) :
    (∑ b ∈ B, ∑ i ∈ J b, W b i * max 0 (D b i)) ≤ K*E := by
  let c := fun b => if 0 ≤ D b (best b) then (1 : ℝ) else 0
  have hc : ∀ b ∈ B, 0 ≤ c b ∧ c b ≤ 1 := by
    intro b _
    unfold c
    split <;> norm_num
  have h := upper best valid c hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hk)
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  have he : c b * D b (best b) = max 0 (D b (best b)) := by
    unfold c
    split
    next ht => rw [one_mul, max_eq_right ht]
    next ht => rw [zero_mul, max_eq_left (le_of_not_ge ht)]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass b hb) (le_max_left _ _))
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (maximal b hb i (supp b hb i hi))) (pos b hb i hi)

theorem rankGap (k r : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) :
    ¬ (k+r = 2 ∨ k+r = 3) := by omega

theorem recovery {x y main3 main4 debit3 debit4 e u v : ℝ}
    (h3 : x + debit3 ≤ main3 + e)
    (h4 : main4 - e ≤ y + debit4) :
    v-u+x-y ≤ v-u+main3-main4+(debit4-debit3)+2*e := by linarith

-- g is the model gap, d the difference in unweighted masses scaled by S/b1.
theorem debitGate {g d lp lr e X : ℝ}
    (hg : g ≤ 0.04634) (hd : 0.044787 ≤ d)
    (hx : X ≤ g-4*d+(lr-lp)+e)
    (he : e ≤ 0.00001) (hl : lr-lp ≤ 0.14016) :
    X < 0.00736699 := by linarith

theorem debitZero {g d τ : ℝ} (h : τ < g) :
    τ < g-4*d+4*d := by linarith

#print axioms debitGate
#print axioms debitZero
#print axioms selectRows
#print axioms rankGap
#print axioms recovery
end
end QuarterFifth.Select17

