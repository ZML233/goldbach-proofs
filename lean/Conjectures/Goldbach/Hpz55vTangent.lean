import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz55vTangent : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (m w : ℕ → ℕ) (A : ℕ → Finset ℕ) (L B r : ℕ),
      (∀ i ∈ I, 0 < m i) →
      (∀ x ∈ X, L ≤ ∑ i ∈ I.filter (fun i => x % m i ∈ A i), w i) →
      (∀ x ∈ X, ∀ y ∈ X, x < y →
        (∑ i ∈ I.filter (fun i => x % m i = y % m i), w i) ≤ B) →
      r * L * X.card ≤ B * X.card.choose 2 +
        (r+1).choose 2 * ∑ i ∈ I, w i * (A i).card) := by
  classical
  intro X I m w A L B r hp lo hi
  have lists : ∀ (X I : Finset ℕ) (m w : ℕ → ℕ) (A : ℕ → Finset ℕ),
      (∀ i ∈ I, 0 < m i) →
      (∑ i ∈ I, w i * ∑ a ∈ A i, ((X.filter (fun x => x % m i = a)).card.choose 2)) =
        ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y),
          ∑ i ∈ I.filter (fun i => x % m i = y % m i ∧ x % m i ∈ A i), w i := by
    intro X I m w A _
    have pairs (T : Finset ℕ) : T.card.choose 2 =
        ∑ x ∈ T, ∑ y ∈ T, if x < y then 1 else 0 := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T h ih =>
        rw [Finset.card_insert_of_notMem h, Nat.choose_succ_succ, show T.card.choose 1 = T.card by simp, ih,
          Finset.sum_insert h, Finset.sum_insert h]
        simp only [lt_self_iff_false,ite_false,zero_add,Finset.sum_insert h,Finset.sum_add_distrib]
        have e : (∑ y ∈ T, if a < y then 1 else 0) + (∑ y ∈ T, if y < a then 1 else 0) = T.card := by
          rw [← Finset.sum_add_distrib]
          calc
            _ = ∑ _y ∈ T, 1 := by
              apply Finset.sum_congr rfl
              intro y hy
              have ne : a ≠ y := by rintro rfl; contradiction
              split_ifs <;> omega
            _ = _ := by simp
        omega
    have per (i) : w i * (∑ a ∈ A i, ((X.filter (fun x => x % m i = a)).card.choose 2)) =
        ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y),
          if x % m i = y % m i ∧ x % m i ∈ A i then w i else 0 := by
      simp only [pairs,Finset.sum_filter,Finset.ite_sum_zero,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq]
      split_ifs <;> grind
    rw [Finset.sum_congr rfl (fun i _ => per i),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.sum_filter _ _).symm
  have pairs (T : Finset ℕ) : T.card.choose 2 =
      ∑ x ∈ T, ∑ y ∈ T, if x < y then 1 else 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T h ih =>
      rw [Finset.card_insert_of_notMem h, Nat.choose_succ_succ, show T.card.choose 1 = T.card by simp, ih,
        Finset.sum_insert h, Finset.sum_insert h]
      simp only [lt_self_iff_false,ite_false,zero_add,Finset.sum_insert h,Finset.sum_add_distrib]
      have e : (∑ y ∈ T, if a < y then 1 else 0) + (∑ y ∈ T, if y < a then 1 else 0) = T.card := by
        rw [← Finset.sum_add_distrib]
        calc
          _ = ∑ _y ∈ T, 1 := by
            apply Finset.sum_congr rfl
            intro y hy
            have ne : a ≠ y := by rintro rfl; contradiction
            split_ifs <;> omega
          _ = _ := by simp
      omega
  have tang (u v : ℕ) : u*v ≤ v.choose 2 + (u+1).choose 2 := by
    induction u generalizing v with
    | zero => simp
    | succ u ih =>
      cases v with
      | zero => simp
      | succ v =>
        rw [Nat.choose_succ_succ v 1,Nat.choose_succ_succ (u+1) 1]
        simp only [show v.choose 1 = v by simp,show (u+1).choose 1 = u+1 by simp]
        rw [show (u+1)*(v+1) = u*v+v+(u+1) by ring]
        simp only [show Nat.succ 1 = 2 by rfl]
        have := ih v
        omega
  let N := fun i a => (X.filter (fun x => x % m i = a)).card
  have freq : L * X.card ≤ ∑ i ∈ I, w i * ∑ a ∈ A i, N i a := by
    have u := Finset.sum_le_sum lo
    rw [Finset.sum_const] at u
    rw [mul_comm L]
    refine le_trans u (le_of_eq ?_)
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold N
    simp only [Finset.card_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [Finset.sum_ite_eq]
  have ub : (∑ i ∈ I, w i * ∑ a ∈ A i, (N i a).choose 2) ≤ B * X.card.choose 2 := by
    unfold N
    rw [lists X I m w A hp,pairs,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    by_cases h : x < y
    · rw [ite_eq_left h,ite_eq_left h,mul_one]
      refine le_trans (Finset.sum_le_sum_of_subset ?_) (hi x hx y hy h)
      intro i m'
      obtain ⟨a,b⟩ := Finset.mem_filter.mp m'
      exact Finset.mem_filter.mpr ⟨a,b.1⟩
    · simp [h]
  rw [mul_assoc]
  refine le_trans (Nat.mul_le_mul_left r freq) (le_trans ?_ (Nat.add_le_add_right ub _))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e := Finset.sum_le_sum (s := A i) (fun a _ => tang r (N i a))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const] at e
  rw [mul_left_comm r, mul_left_comm ((r+1).choose 2),← mul_add]
  apply Nat.mul_le_mul_left
  rw [mul_comm ((r+1).choose 2)]
  exact e
