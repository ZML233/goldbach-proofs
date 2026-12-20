import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz45aDipole : (by
  classical
  exact
    ∀ (I : Finset ℕ) (p : ℕ → ℤ) (d : ℕ → ℕ) (a : ℕ → ℚ) (H : ℕ),
      let A := fun i => Finset.Ico (p i) (p i + H)
      let B := fun i => Finset.Ico (p i + d i) (p i + d i + H)
      let U := fun i => A i ∪ B i
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (U i) (U j)) →
      (∑ t ∈ I.biUnion U, max 0 (∑ i ∈ I,
        ((if t ∈ B i then a i else 0) - (if t ∈ A i then a i else 0)))) =
      ∑ i ∈ I, |a i| * (min (d i) H : ℚ)) := by
  classical
  intro I p d a H A B U hd
  have hdis : (I : Set ℕ).PairwiseDisjoint U := fun _ hi _ hj ne => hd _ hi _ hj ne
  rw [Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro i hi
  have x : U i ∩ (B i \ A i) = B i \ A i :=
    Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans Finset.subset_union_right)
  have y : U i ∩ (A i \ B i) = A i \ B i :=
    Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans Finset.subset_union_left)
  have l : A i \ B i = Finset.Ico (p i) (min (p i + H) (p i + d i)) := by
    ext t; simp only [A,B,Finset.mem_sdiff,Finset.mem_Ico]; omega
  have r : B i \ A i = Finset.Ico (max (p i + H) (p i + d i)) (p i + d i + H) := by
    ext t; simp only [A,B,Finset.mem_sdiff,Finset.mem_Ico]; omega
  have t : (A i \ B i).card = min (d i) H := by rw [l,Int.card_Ico]; omega
  have s : (B i \ A i).card = min (d i) H := by rw [r,Int.card_Ico]; omega
  trans ∑ z ∈ U i, ((if z ∈ B i \ A i then max 0 (a i) else 0) +
    (if z ∈ A i \ B i then max 0 (-a i) else 0))
  · apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases ha : z ∈ A i <;> by_cases hb : z ∈ B i <;> simp [ha,hb]
    · intro j hj ne
      have z' : z ∉ U j := fun h => Finset.disjoint_left.mp (hd i hi j hj ne.symm) hz h
      simp only [U,Finset.mem_union,not_or] at z'
      simp [z'.1,z'.2]
  · have fi (S : Finset ℤ) : (U i).filter (fun t => t ∈ S) = U i ∩ S := by ext; simp
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
      fi,fi,x,y,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,s,t,← mul_add,mul_comm]
    congr 1
    rw [abs_eq_max_neg,max_def,max_def,max_def]
    split_ifs <;> linarith
    simp
