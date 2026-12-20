import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz35sOutside : (by
  classical
  exact
    ∀ (M N X Y : Finset ℕ) (A : ℕ → Finset ℕ),
      let ok := fun (T Z : Finset ℕ) => ∀ t ∈ T, (Z ∩ A t).Nonempty
      Y ⊆ X → ok M Y → ok (M ∪ N) X → (∀ Z ⊆ X, ok (M ∪ N) Z → Z = X) →
      let R := N.filter (fun t => Disjoint Y (A t))
      (X \ Y).card ≤ R.card ∧ ∃ f : ℕ → ℕ, Set.InjOn f (↑(X \ Y) : Set ℕ) ∧
        ∀ x ∈ X \ Y, f x ∈ R ∧ X ∩ A (f x) = {x}) := by
  classical
  intro M N X Y A ok hYX hM hX hmin R
  have hex : ∀ x ∈ X \ Y, ∃ i ∈ R, X ∩ A i = {x} := by
    intro x hx
    obtain ⟨hxx,hxy⟩ := mem_sdiff.mp hx
    have hbad : ¬ok (M ∪ N) (X.erase x) := by
      intro h
      have he := hmin _ (erase_subset _ _) h
      exact notMem_erase x X (he.symm ▸ hxx)
    have ht : ∃ i ∈ M ∪ N, ¬ ((X.erase x) ∩ A i).Nonempty := by
      by_contra! h
      exact hbad h
    obtain ⟨i,hi,hn⟩ := ht
    have he : ∀ y ∈ X, y ∈ A i → y = x := by
      intro y hy hai
      by_contra h
      have hp : ((X.erase x) ∩ A i).Nonempty :=
        ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨h,hy⟩,hai⟩⟩
      exact hn hp
    have hsub : X ∩ A i ⊆ {x} := by
      intro y hy
      exact mem_singleton.mpr (he y (mem_inter.mp hy).1 (mem_inter.mp hy).2)
    have hdis : Disjoint Y (A i) := by
      refine disjoint_left.mpr ?_
      intro y hy hai
      exact hxy (he y (hYX hy) hai ▸ hy)
    have hnM : i ∉ M := fun h => (hM i h).ne_empty (disjoint_iff_inter_eq_empty.mp hdis)
    refine ⟨i,mem_filter.mpr ⟨(mem_union.mp hi).resolve_left hnM,hdis⟩,?_⟩
    obtain ⟨z,hz⟩ := hX i hi
    have hez := mem_singleton.mp (hsub hz)
    exact Subset.antisymm hsub (singleton_subset_iff.mpr (hez ▸ hz))
  choose! f hf he using hex
  have hinj : Set.InjOn f (↑(X \ Y) : Set ℕ) := by
    intro x hx y hy h
    exact singleton_inj.mp ((he x hx).symm.trans (by rw [h,he y hy]))
  exact ⟨card_le_card_of_injOn f (fun x hx => hf x hx) hinj,
    f,hinj,fun x hx => ⟨hf x hx,he x hx⟩⟩
