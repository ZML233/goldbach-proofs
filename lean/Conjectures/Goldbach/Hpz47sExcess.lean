import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem Conjectures.Goldbach.Hpz47sExcess : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (A : ℕ → Finset ℕ) (d : ℕ),
      let R := ∑ y ∈ Q, ((P.filter (fun x => y ∈ A x)).card - d)
      ∃ U : Finset ℕ, U ⊆ Q ∧
        (∑ x ∈ P, (A x ∩ U).card) = d * U.card + R ∧
        ∀ V : Finset ℕ, V ⊆ Q → (∑ x ∈ P, (A x ∩ V).card) ≤ d * V.card + R) := by
  classical
  intro P Q A d R
  let c := fun y => (P.filter (fun x => y ∈ A x)).card
  have eq (V : Finset ℕ) : (∑ x ∈ P, (A x ∩ V).card) = ∑ y ∈ V, c y := by
    have a (x) : (A x ∩ V).card = ∑ y ∈ V, if y ∈ A x then 1 else 0 := by
      rw [Finset.sum_boole,Nat.cast_id]
      congr 1
      ext; simp; grind
    simp only [a]
    rw [Finset.sum_comm]
    simp only [Finset.sum_boole,Nat.cast_id,c]
  let U := Q.filter (fun y => d < c y)
  refine ⟨U,Finset.filter_subset _ _,?_,?_⟩
  · have e : R = ∑ y ∈ U, (c y - d) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hn
      have a : ¬d < c y := fun h => hn (Finset.mem_filter.mpr ⟨hy,h⟩)
      exact Nat.sub_eq_zero_of_le (le_of_not_gt a)
    rw [eq,e,mul_comm d,← Nat.nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y hy => (Nat.add_sub_of_le (Finset.mem_filter.mp hy).2.le).symm
  · intro V hv
    rw [eq]
    have e : (∑ y ∈ V, (c y - d)) ≤ R := Finset.sum_le_sum_of_subset_of_nonneg hv
      (fun _ _ _ => Nat.zero_le _)
    refine le_trans ?_ (Nat.add_le_add_left e _)
    rw [mul_comm d,← Nat.nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    omega
