import Mathlib

theorem Conjectures.Goldbach.Hpp18vRepairAverage : (by
  classical
  exact
    ∀ (X A B : Finset ℤ) (E : Finset (ℤ × ℤ)) (c : ℤ → ℤ) (w : ℤ × ℤ → ℤ)
      (k : ℕ), E ⊆ X ×ˢ X →
      let D := fun x : ℤ => A.filter (fun a => x-a ∈ B)
      let H := fun T : Finset ℤ => X.filter (fun x => Disjoint T (D x))
      let N := fun U : Finset ℤ => (Nat.choose (A \ U).card k : ℤ)
      (∑ T ∈ A.powersetCard k, ((∑ x ∈ H T, c x) -
        ∑ e ∈ E.filter (fun e => e.1 ∈ H T ∧ e.2 ∈ H T), w e)) =
        (∑ x ∈ X, c x * N (D x)) - ∑ e ∈ E, w e * N (D e.1 ∪ D e.2)) := by
  classical
  intro X A B E c w k hE D H N
  have count (U : Finset ℤ) (v : ℤ) :
      (∑ T ∈ A.powersetCard k, if Disjoint T U then v else 0) = v * N U := by
    have hFilter : (A.powersetCard k).filter (fun T => Disjoint T U) =
        (A \ U).powersetCard k := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
      tauto
    rw [← Finset.sum_filter, hFilter]
    simp [N, Finset.card_powersetCard, mul_comm]
  have points : (∑ T ∈ A.powersetCard k, ∑ x ∈ H T, c x) =
      ∑ x ∈ X, c x * N (D x) := by
    change (∑ T ∈ A.powersetCard k, ∑ x ∈ X.filter (fun x => Disjoint T (D x)), c x) = _
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => count (D x) (c x))
  have edges : (∑ T ∈ A.powersetCard k, ∑ e ∈ E.filter (fun e => e.1 ∈ H T ∧ e.2 ∈ H T), w e) =
      ∑ e ∈ E, w e * N (D e.1 ∪ D e.2) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨he₁,he₂⟩ := Finset.mem_product.mp (hE he)
    have hpair (T : Finset ℤ) : (e.1 ∈ H T ∧ e.2 ∈ H T) ↔ Disjoint T (D e.1 ∪ D e.2) := by
      simp [H, he₁, he₂]
    simp_rw [hpair]
    exact count (D e.1 ∪ D e.2) (w e)
  rw [Finset.sum_sub_distrib, points, edges]
