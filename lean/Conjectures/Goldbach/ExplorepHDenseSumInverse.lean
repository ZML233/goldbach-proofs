import Mathlib

theorem Conjectures.Goldbach.ExplorepHDenseSumInverse : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let G := (Finset.range N).filter (fun x => 3 < x ∧ 2*x < N ∧ x.Prime ∧ (N-x).Prime)
    ∀ S : Finset ℕ, ∀ k : ℕ, 0 < k →
    (∀ a ∈ G, ∀ b ∈ G, k ≤ (G.filter (fun x => a+x ∈ S ∧ b+x ∈ S)).card) →
    let diff := fun T : Finset ℕ => (T.product T).image (fun p => (p.1 : ℤ) - p.2)
    k * (diff G).card ≤ S.card ^ 2) := by
  classical
  intro N _ _ G S k _ h diff
  let delta := fun p : ℕ × ℕ => (p.1:ℤ) - p.2
  calc
    _ = ∑ _d ∈ diff G, k := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ diff G, ((S ×ˢ S).filter (fun p => delta p = d)).card := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      refine (h a ha b hb).trans ?_
      apply Finset.card_le_card_of_injOn (fun x => (a+x,b+x))
      · intro x hx
        obtain ⟨_,ha',hb'⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha',hb'⟩,?_⟩
        simp [delta]
      · intro x _ y _ he
        exact Nat.add_left_cancel (congrArg Prod.fst he : a+x=a+y)
    _ ≤ _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      apply (Finset.card_filter_le _ _).trans
      simp [sq]
