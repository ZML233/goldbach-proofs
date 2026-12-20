import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

theorem Conjectures.Goldbach.Hpz44sCohabit : (by
  classical
  exact
    ∀ (I J : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ → ℕ) (a : ℕ → ℚ),
      (∀ j ∈ J, P j ⊆ I) →
      (∑ j ∈ J, ∑ m ∈ I.image n, (∑ i ∈ (P j).filter (fun i => n i = m), a i)^2) =
        ∑ i ∈ I, ∑ k ∈ I.filter (fun k => n k = n i),
          a i * a k * ((J.filter (fun j => i ∈ P j ∧ k ∈ P j)).card : ℚ)) := by
  classical
  intro I J P n a hs
  let B := fun j i k => if i ∈ P j ∧ k ∈ P j then a i * a k else (0 : ℚ)
  have eq (j) (hj : j ∈ J) :
      (∑ m ∈ I.image n, (∑ i ∈ (P j).filter (fun i => n i = m), a i)^2) =
        ∑ i ∈ I, ∑ k ∈ I.filter (fun k => n k = n i), B j i k := by
    have hmap : (I : Set ℕ).MapsTo n (I.image n) := fun i hi => Finset.mem_image_of_mem n hi
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl
    intro m _
    let S := I.filter (fun i => n i = m)
    have e : (P j).filter (fun i => n i = m) = S.filter (fun i => i ∈ P j) := by
      ext i
      simp only [S,Finset.mem_filter]
      have h : i ∈ P j → i ∈ I := fun h => hs j hj h
      grind
    rw [e,sq,Finset.sum_filter,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases a' : i ∈ P j <;> by_cases b' : k ∈ P j <;> simp [B,a',b']
  rw [Finset.sum_congr rfl eq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold B
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
