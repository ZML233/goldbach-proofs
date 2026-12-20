import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz76vContrast : (by
  classical
  exact
    ∀ (I : Finset ℕ) (F : ℕ → Finset ℕ) (u : ℕ → ℝ),
      let X := fun (i p : ℕ) => if p ∈ F i then -(u p) else 1
      let Y := fun i (A : Finset ℕ) => ∏ p ∈ A, X i p
      let M := fun A => ∑ i ∈ I, Y i A
      let K := fun A B : Finset ℕ =>
        ∑ T ∈ (A ∩ B).powerset, (∏ p ∈ T, (1-u p)) *
          (∏ p ∈ (A ∩ B).filter (fun p => p ∉ T), u p) *
          M (T ∪ (A.filter fun p => p ∉ B) ∪ (B.filter fun p => p ∉ A))
      ∀ A B : Finset ℕ, (∑ i ∈ I, Y i A * Y i B) = K A B) := by
  classical
  intro I F u X Y M K A B
  unfold K M
  simp only [mul_sum]
  rw [sum_comm (s := (A ∩ B).powerset)]
  apply sum_congr rfl
  intro i _
  let C := A ∩ B
  let L := A.filter fun p => p ∉ B
  let R := B.filter fun p => p ∉ A
  have aux (T : Finset ℕ) (ht : T ⊆ C) :
      Y i (T ∪ L ∪ R) = Y i T * Y i L * Y i R := by
    have dl : Disjoint T L := disjoint_left.mpr fun p hp hl =>
      (mem_filter.mp hl).2 (mem_inter.mp (ht hp)).2
    have dr : Disjoint (T ∪ L) R := by
      apply disjoint_left.mpr
      intro p hp hr
      exact (mem_filter.mp hr).2 ((mem_union.mp hp).elim
        (fun h => (mem_inter.mp (ht h)).1) (fun h => (mem_filter.mp h).1))
    unfold Y
    rw [prod_union dr,prod_union dl]
  have hA : Y i A = Y i C * Y i L := by
    simpa [C,L,filter_mem_eq_inter] using (prod_filter_mul_prod_filter_not A (· ∈ B) (X i)).symm
  have hB : Y i B = Y i C * Y i R := by
    simpa [C,R,filter_mem_eq_inter,inter_comm] using (prod_filter_mul_prod_filter_not B (· ∈ A) (X i)).symm
  have hc : Y i C * Y i C = ∏ p ∈ C, ((1-u p)*X i p + u p) := by
    unfold Y
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    unfold X
    split <;> ring
  rw [hA,hB,show Y i C * Y i L * (Y i C * Y i R) = Y i C * Y i C * (Y i L * Y i R) by ring,
    hc,prod_add,sum_mul]
  apply sum_congr rfl
  intro T ht
  rw [aux T (mem_powerset.mp ht),prod_mul_distrib]
  have he : C \ T = (A ∩ B).filter (fun p => p ∉ T) := by ext; simp [C]
  rw [he]
  unfold Y
  ring


