import Mathlib

theorem Conjectures.Goldbach.Hpz42aLoad : (by
  classical
  exact
    ∀ (T D : Finset ℕ) (A : ℕ → Finset ℕ) (b h : ℕ),
      (∀ i ∈ T, A i ⊆ D) →
      (∀ i ∈ T, ∀ j ∈ T.erase i, (A i ∩ A j).card ≤ b+h) →
      let E := ∑ i ∈ T, (A i).card
      let d := fun i => ((T.erase i).filter (fun j => b < (A i ∩ A j).card)).card
      E^2 ≤ D.card * (E + T.card * (T.card-1) * b + h * ∑ i ∈ T, d i)) := by
  classical
  intro T D A b h sub cap E d
  let g := fun x => ∑ i ∈ T, if x ∈ A i then (1 : ℕ) else 0
  have count (U : Finset ℕ) :
      (∑ x ∈ U, g x) = ∑ i ∈ T, (U ∩ A i).card := by
    unfold g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : U.filter (fun x => x ∈ A i) = U ∩ A i := by ext; simp
    rw [← Finset.sum_filter, e, Finset.sum_const, smul_eq_mul, mul_one]
  have total : (∑ x ∈ D, g x) = E := by
    rw [count]
    exact Finset.sum_congr rfl fun i hi => by rw [Finset.inter_eq_right.mpr (sub i hi)]
  have second : (∑ x ∈ D, g x ^ 2) = ∑ i ∈ T, ∑ j ∈ T, (A i ∩ A j).card := by
    calc
      _ = ∑ x ∈ D, ∑ i ∈ T, if x ∈ A i then g x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sq]
        conv => lhs; lhs; unfold g
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        have e : D.filter (fun x => x ∈ A i) = A i := by
          ext x
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun u => ⟨sub i hi u,u⟩⟩
        rw [← Finset.sum_filter,e,count]
  have row (i : ℕ) (hi : i ∈ T) :
      (∑ j ∈ T, (A i ∩ A j).card) ≤ (A i).card + (T.card-1)*b + h*d i := by
    rw [← Finset.add_sum_erase T _ hi, Finset.inter_self, add_assoc]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ j ∈ T.erase i, (b + if b < (A i ∩ A j).card then h else 0) :=
        Finset.sum_le_sum fun j hj => by have ht := cap i hi j hj; split <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          Finset.card_erase_of_mem hi, smul_eq_mul, smul_eq_mul, mul_comm _ h]
  have en := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← mul_assoc, ← Finset.mul_sum] at en
  have cs := sq_sum_le_card_mul_sum_sq (s := D) (f := g)
  rw [total,second] at cs
  exact cs.trans (Nat.mul_le_mul_left _ en)
