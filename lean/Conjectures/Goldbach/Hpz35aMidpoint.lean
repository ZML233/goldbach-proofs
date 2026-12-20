import Mathlib

theorem Conjectures.Goldbach.Hpz35aMidpoint : (by
  classical
  exact
    ∀ (F G : Finset (Finset ℕ)) (H D E X Y : Finset ℕ) (a b c d n : ℕ),
      D ⊆ H → E ⊆ H → (∀ S ∈ F, ∀ T ∈ G, S ∩ T ⊆ H) →
      (∀ S ∈ F, a ≤ (S \ D).card ∧ b ≤ (S \ E).card) →
      (∀ T ∈ G, c ≤ (T \ (H \ D)).card ∧ d ≤ (T \ (H \ E)).card) →
      a+c = n → b+d = n →
      Disjoint (F.filter (fun S => (S \ D).card = a)) (F.filter (fun S => (S \ E).card = b)) →
      X ∈ F → Y ∈ G → (X ∪ Y).card = n+1 →
      ∀ S ∈ F, ∀ T ∈ G, (X ∪ Y).card ≤ (S ∪ T).card) := by
  classical
  intro F G H D E X Y a b c d n _hDH _hEH hST hF hG hac hbd hdisj _hXF _hYG hXY S hSF T hTG
  have hcharge : ∀ W : Finset ℕ, (S \ W).card + (T \ (H \ W)).card ≤ (S ∪ T).card := by
    intro W
    have hdj : Disjoint (S \ W) (T \ (H \ W)) := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      have hx1 : x ∈ S := (Finset.mem_sdiff.mp hxS).1
      have hx2 : x ∉ W := (Finset.mem_sdiff.mp hxS).2
      have hx3 : x ∈ T := (Finset.mem_sdiff.mp hxT).1
      have hx4 : x ∉ H \ W := (Finset.mem_sdiff.mp hxT).2
      have hxH : x ∈ H := hST S hSF T hTG (Finset.mem_inter.mpr ⟨hx1, hx3⟩)
      exact hx4 (Finset.mem_sdiff.mpr ⟨hxH, hx2⟩)
    have hsub : (S \ W) ∪ (T \ (H \ W)) ⊆ S ∪ T :=
      Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_left)
        (Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_right)
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  have h1 := hcharge D
  have h2 := hcharge E
  have hFa := (hF S hSF).1
  have hFb := (hF S hSF).2
  have hGc := (hG T hTG).1
  have hGd := (hG T hTG).2
  have hnotboth : ¬ ((S \ D).card = a ∧ (S \ E).card = b) := by
    rintro ⟨hSD, hSE⟩
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hSF, hSD⟩)
      (Finset.mem_filter.mpr ⟨hSF, hSE⟩)
  omega
