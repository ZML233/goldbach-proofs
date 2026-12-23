import Mathlib

theorem Conjectures.CenterManuscripts.QueryDegreeBudget : (by
  classical
  exact ∀ (I : Finset ℕ) (d s : ℕ → ℕ) (D : ℕ), (∑ i ∈ I, d i) ≤ D → (∀ i ∈ I, s i ≤ (d i - 1).choose 2 + 15) → (∑ i ∈ I, d i * (1 + s i)) ≤ D * (16 + (D - 1).choose 2)) := by
  intro I d s D hsum hs
  have hdi_bound : ∀ i ∈ I, d i ≤ D := by
    intro i hi
    exact (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi).trans hsum
  have hchoose_mono : ∀ i ∈ I, (d i - 1).choose 2 ≤ (D - 1).choose 2 := by
    intro i hi
    apply Nat.choose_le_choose 2
    exact Nat.sub_le_sub_right (hdi_bound i hi) 1
  have hs_bound : ∀ i ∈ I, s i ≤ (D - 1).choose 2 + 15 := fun i hi => (hs i hi).trans (Nat.add_le_add_right (hchoose_mono i hi) 15)
  have hsum_s : (∑ i ∈ I, s i) ≤ ∑ i ∈ I, ((D - 1).choose 2 + 15) := Finset.sum_le_sum fun i hi => hs_bound i hi
  have hsum_one : (∑ i ∈ I, d i * (1 + s i)) ≤ ∑ i ∈ I, d i * (1 + ((D - 1).choose 2 + 15)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact Nat.mul_le_mul_left (d i) (Nat.add_le_add_left (hs_bound i hi) 1)
  have heq : (∑ i ∈ I, d i * (1 + ((D - 1).choose 2 + 15))) = (∑ i ∈ I, d i) * (16 + (D - 1).choose 2) := by
    rw [← Finset.sum_mul]
    congr 1
    ring
  rw [heq] at hsum_one
  exact hsum_one.trans (Nat.mul_le_mul_right _ hsum)
