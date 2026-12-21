import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.ArxivProblems.MpBalancedVariance : (∀ j : ℕ, 1 ≤ j → ∀ z : ℝ, 0 ≤ z →
let I := Finset.range (j + 1)
let w := fun k : ℕ => (Nat.choose j k : ℝ) ^ 2 * Nat.factorial k * (z / (2 * j)) ^ k
let E := fun f : ℝ → ℝ => (∑ k ∈ I, w k * f k) / (∑ k ∈ I, w k)
let M := E id
2 * j * M = z * E (fun k => (j - k) ^ 2) ∧
  j * E (fun k => k * (k - 1)) ≤ ((j : ℝ) - 1) * M ^ 2 ∧
  E (fun k => (k - M) ^ 2) ≤ M * (1 - M / j)) := by
  intro j hj z hz I w E M
  have jp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  let t := z / (2*j)
  have ht : 0 ≤ t := by unfold t; positivity
  have hw (k : ℕ) : 0 ≤ w k := by unfold w; positivity
  let A := ∑ k ∈ I, w k
  let D := ∑ k ∈ I, w k * (k:ℝ)
  let F := ∑ k ∈ I, w k * ((k:ℝ)*(k-1))
  let P := ∑ k ∈ I, w k * ((j:ℝ)-k)^2
  let H := ∑ k ∈ I, w k * (((j:ℝ)-k)^2*k)
  have ha : 0 < A := Finset.sum_pos' (fun k _ => hw k)
    ⟨0, by simp [I], by simp [w]⟩
  have recu (f : ℝ → ℝ) :
      (∑ k ∈ I, w k * ((k:ℝ)* f (k-1))) =
      t * ∑ k ∈ I, w k * (((j:ℝ)-k)^2 * f k) := by
    unfold I
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k => w k * (((j:ℝ)-k)^2 * f k))]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_self,zero_pow (by decide : 2 ≠ 0),
      Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have h : (j.choose (k+1) : ℝ) * ((k:ℝ)+1) = j.choose k * ((j:ℝ)-k) := by
      rw [← Nat.cast_sub (Finset.mem_range.mp hk).le]
      exact_mod_cast Nat.choose_succ_right_eq j k
    unfold w t
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ (z / (2 * j)) k]
    linear_combination ((k.factorial:ℝ) * (z/(2*j))^k * (z/(2*j)) * f k) * (congrArg (fun t : ℝ => t^2) h)
  have hD : D = t * P := by simpa only [mul_one] using recu (fun _ => 1)
  have hF : F = t * H := recu id
  have cov : H * ((j:ℝ)*A-D) ≤ ((j:ℝ)*D - F - D) * P := by
    have h : 0 ≤ ∑ k ∈ I, ∑ l ∈ I,
        w k * w l * ((j:ℝ)-k) * ((j:ℝ)-l) * ((k:ℝ)-l)^2 := by
      apply Finset.sum_nonneg
      intro k hk
      apply Finset.sum_nonneg
      intro l hl
      have ge (i : ℕ) (hi : i ∈ I) : 0 ≤ (j:ℝ)-i :=
        sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (ge _ hk))
        (ge _ hl)) (sq_nonneg _)
    have e : (∑ k ∈ I, ∑ l ∈ I, w k * w l * ((j:ℝ)-k) * ((j:ℝ)-l) * ((k:ℝ)-l)^2) =
        ((j:ℝ)*D - F - D) * P - H * ((j:ℝ)*A-D) +
        (P * ((j:ℝ)*D - F - D) - ((j:ℝ)*A-D) * H) := by
      unfold A D F P H
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [e] at h
    linarith
  have moment : (j:ℝ)*F*A ≤ (j-1)*D^2 := by
    have h1 := mul_le_mul_of_nonneg_left cov ht
    rw [← mul_assoc, ← hF, mul_left_comm t, ← hD] at h1
    linarith
  have mm : M = D / A := rfl
  rw [mm]
  refine ⟨?_,?_,?_⟩
  · change 2*j*(D/A) = z * (P/A)
    rw [hD]
    unfold t
    field_simp
  · change (j:ℝ)*(F/A) ≤ (j-1)*(D/A)^2
    field_simp
    nlinarith
  · have v : (∑ k ∈ I, w k * ((k:ℝ)-D/A)^2) = F + D - 2*(D/A)*D + (D/A)^2*A := by
      conv => rhs; arg 1; arg 1; unfold F D
      rw [show 2*(D/A)*D = ∑ k ∈ I, 2*(D/A)*(w k * (k:ℝ)) from Finset.mul_sum _ _ _,
        show (D/A)^2*A = ∑ k ∈ I, (D/A)^2*w k from Finset.mul_sum _ _ _]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    unfold E
    rw [v]
    change (F + D - 2*(D/A)*D + (D/A)^2*A) / A ≤ _
    field_simp
    nlinarith

