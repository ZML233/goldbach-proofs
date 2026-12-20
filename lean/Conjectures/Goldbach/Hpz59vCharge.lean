import Mathlib

theorem Conjectures.Goldbach.Hpz59vCharge : (by
  classical
  exact
    ∀ (X : Finset ℕ) (C : ℕ → Finset ℕ) (r : ℕ → ℕ) (h : ℕ),
      (∀ x ∈ X, (C x).card ≤ 4) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (C x) (C y)) →
      4 * (∑ x ∈ X, (h - r x)) ≤
        (∑ y ∈ X.biUnion C, (h - r y)) +
        ∑ x ∈ X, ((4 - (C x).card) * (h - r x) +
          ∑ y ∈ C x, (min h (r y) - min h (r x)))) := by
  intro X C r h hcard hdisj
  have hbi : (∑ y ∈ X.biUnion C, (h - r y)) = ∑ x ∈ X, ∑ y ∈ C x, (h - r y) := by
    refine Finset.sum_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)
  rw [hbi, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x hx => ?_)
  have hcx : (C x).card ≤ 4 := hcard x hx
  have hsplit : 4 * (h - r x) = (C x).card * (h - r x) + (4 - (C x).card) * (h - r x) := by
    rw [← add_mul, Nat.add_sub_of_le hcx]
  have hsum_const : (C x).card * (h - r x) = ∑ _y ∈ C x, (h - r x) := by
    rw [Finset.sum_const, smul_eq_mul]
  have hpoint : ∑ _y ∈ C x, (h - r x) ≤ (∑ y ∈ C x, (h - r y)) + ∑ y ∈ C x, (min h (r y) - min h (r x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun y _ => ?_)
    omega
  omega
