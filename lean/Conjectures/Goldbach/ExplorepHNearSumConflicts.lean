import Mathlib

theorem Conjectures.Goldbach.ExplorepHNearSumConflicts : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let W := (Finset.range N).filter (fun x => 3 < x ∧ 2*x < N)
    let A := W.filter (fun x => x.Prime)
    let B := W.filter (fun x => (N-x).Prime)
    ∀ S : Finset ℕ, S ⊆ A → ∀ f : ℕ → ℕ,
    (∀ x ∈ S, f x ∈ B) → Set.InjOn f (↑S : Set ℕ) →
    ∀ k : ℕ, (∀ T ⊆ S, Disjoint T (T.image f) → T.card ≤ k) →
    S.card ≤ k + (A ∩ B).card) := by
  classical
  intro N _ _ W A B S hs f hf _ k hk
  have hd : Disjoint (S \ B) ((S \ B).image f) := by
    rw [Finset.disjoint_left]
    intro y hy hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_sdiff.mp hy).2 (hf x (Finset.mem_sdiff.mp hx).1)
  have h1 := hk (S \ B) Finset.sdiff_subset hd
  have h2 : (S ∩ B).card ≤ (A ∩ B).card := Finset.card_le_card (by
    intro x hx
    exact Finset.mem_inter.mpr ⟨hs (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
  have h3 := Finset.card_sdiff_add_card_inter S B
  omega
