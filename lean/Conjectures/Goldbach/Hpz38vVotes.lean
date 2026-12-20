import Mathlib

theorem Conjectures.Goldbach.Hpz38vVotes : (by
  classical
  exact
    ∀ (P Q M : Finset ℕ) (t b r : ℕ), 0 < b → r ≤ M.card →
      (∀ m ∈ M, 0 < m ∧ b ∣ m) →
      (∀ x ∈ P, ∀ y ∈ Q, x+y ≠ t →
        (M.filter (fun m => (x+y) % m = t % m)).card ≤ r) →
      let H := fun m : ℕ => ((P ×ˢ Q).filter (fun z => (z.1 + z.2) % m = t % m)).card
      (∑ m ∈ M, H m) ≤ r * H b + (M.card - r) *
        ((P ×ˢ Q).filter (fun z => z.1 + z.2 = t)).card) := by
  classical
  intro P Q M t b r _ hr hm ha H
  let S := P ×ˢ Q
  have bound (z : ℕ × ℕ) (hz : z ∈ S) :
      (M.filter (fun m => (z.1+z.2) % m = t % m)).card ≤
      (if (z.1+z.2) % b = t % b then r else 0) +
        (if z.1+z.2 = t then M.card-r else 0) := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    by_cases e : z.1+z.2 = t
    · simp [e, Nat.add_sub_of_le hr]
    by_cases h : (z.1+z.2) % b = t % b
    · simpa [h,e] using ha _ hx _ hy e
    have em : M.filter (fun m => (z.1+z.2) % m = t % m) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro m hu
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
      apply h
      simpa only [Nat.mod_mod_of_dvd _ (hm m hu).2] using congrArg (fun x => x  %  b) he
    simp [em]
  have w := Finset.sum_le_sum bound
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at w
  have eq : (∑ m ∈ M, H m) = ∑ z ∈ S, (M.filter (fun m => (z.1+z.2) % m = t % m)).card := by
    unfold H S
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [eq]
  simpa only [H, S, mul_comm] using w
