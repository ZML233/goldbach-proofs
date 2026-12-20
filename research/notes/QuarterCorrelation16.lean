import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

namespace QuarterFifth.Correlation16
open Finset
noncomputable section

def diag (I : Finset ℕ) (v : ℕ → ℝ) := ∑ a ∈ I, (v a)^2
def cross (I : Finset ℕ) (v : ℕ → ℝ) :=
  ∑ a ∈ I, ∑ c ∈ I.erase a, v a * v c

theorem splitRow (I : Finset ℕ) (v : ℕ → ℝ) :
    (∑ a ∈ I, v a)^2 = diag I v + cross I v := by
  unfold diag cross
  rw [← sum_add_distrib, pow_two, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum, pow_two]
  exact (add_sum_erase I (fun c => v a * v c) ha).symm

theorem diagonalBound (I : Finset ℕ) (v : ℕ → ℝ) (m : ℝ)
    (hi : 0 < (I.card : ℝ)) (hv : ∀ i ∈ I, (v i)^2 ≤ m) :
    diag I v / I.card ≤ m := by
  rw [div_le_iff₀ hi, mul_comm]
  simpa [diag] using (sum_le_sum hv : (∑ i ∈ I, (v i)^2) ≤ ∑ _i ∈ I, m)

theorem weighted (B : Finset ℕ) (h r : ℕ → ℝ)
    (hp : ∀ b ∈ B, 0 < h b) (ht : 0 < ∑ b ∈ B, h b) :
    (∑ b ∈ B, r b)^2 ≤ (∑ b ∈ B, h b) * ∑ b ∈ B, (r b)^2 / h b := by
  let H := ∑ b ∈ B, h b
  let Z := ∑ b ∈ B, r b
  have aux (b : ℕ) (hb : b ∈ B) :
      2*H*Z*r b - Z^2*h b ≤ H^2*((r b)^2/h b) := by
    have ph := hp b hb
    rw [← mul_div_assoc, le_div_iff₀ ph]
    nlinarith only [sq_nonneg (H*r b-Z*h b)]
  have s := sum_le_sum aux
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at s
  change 2*H*Z*Z - Z^2*H ≤ H^2 * _ at s
  apply le_of_mul_le_mul_left _ ht
  change H*Z^2 ≤ H*(H*_)
  linarith only [s]

theorem gate (B : Finset ℕ) (I : ℕ → Finset ℕ) (v : ℕ → ℕ → ℝ)
    (h : ℕ → ℝ) (hp : ∀ b ∈ B, 0 < h b) (ht : 0 < ∑ b ∈ B, h b)
    (T : ℝ) (hT : 0 < T)
    (budget : (∑ b ∈ B, h b) * ((∑ b ∈ B, diag (I b) (v b) / h b) +
      ∑ b ∈ B, cross (I b) (v b) / h b) < T^2) :
    |∑ b ∈ B, ∑ a ∈ I b, v b a| < T := by
  have hz := weighted B h (fun b => ∑ a ∈ I b, v b a) hp ht
  rw [← sum_add_distrib] at budget
  simp only [← add_div, ← splitRow] at budget
  have hh := hz.trans_lt budget
  rw [abs_lt]
  constructor <;> nlinarith

theorem floorBound (B : Finset ℕ) (I : ℕ → Finset ℕ) (v : ℕ → ℕ → ℝ)
    (h : ℕ → ℝ) (m : ℝ) (hm : 0 < m) (hp : ∀ b ∈ B, m ≤ h b) :
    (∑ b ∈ B, diag (I b) (v b) / h b) ≤ (∑ b ∈ B, diag (I b) (v b)) / m := by
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro b hb
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _) hm (hp b hb)

#print axioms floorBound
#print axioms splitRow
#print axioms diagonalBound
#print axioms weighted
#print axioms gate
end
end QuarterFifth.Correlation16
