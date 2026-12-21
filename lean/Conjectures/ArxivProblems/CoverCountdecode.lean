import Mathlib

open Finset

theorem Conjectures.ArxivProblems.CoverCountdecode : (∀ n : ℕ,
letI := Classical.propDecidable
∀ (m : ℕ) (R : Fin m → Finset (Fin n)) (b : Fin m → ℕ),
∃ f g : Finset (Fin n) → Finset (Fin n), ∀ I,
 f I ⊆ I ∧ I ⊆ g (f I) ∧ (f I).card ≤ ∑ j, b j ∧
 ∀ j, min (b j) ((g (f I) ∩ R j).card) = min (b j) ((I ∩ R j).card)) := by
  intro n
  letI := Classical.propDecidable
  intro m R b
  classical
  have pick (I : Finset (Fin n)) (j : Fin m) :=
    exists_subset_card_eq (min_le_right (b j) (I ∩ R j).card)
  let A (I : Finset (Fin n)) (j : Fin m) := Classical.choose (pick I j)
  have sub (I : Finset (Fin n)) (j : Fin m) : A I j ⊆ I ∩ R j :=
    (Classical.choose_spec (pick I j)).1
  have sz (I : Finset (Fin n)) (j : Fin m) :
      (A I j).card = min (b j) (I ∩ R j).card :=
    (Classical.choose_spec (pick I j)).2
  let f (I : Finset (Fin n)) := univ.biUnion (A I)
  let g (S : Finset (Fin n)) := univ.filter fun x =>
    ∀ j, x ∈ R j → (S ∩ R j).card < b j → x ∈ S
  refine ⟨f, g, ?_⟩
  intro I
  have hf : f I ⊆ I := by
    intro x hx
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp (sub I j hj)).1
  have ha (j : Fin m) : A I j ⊆ f I ∩ R j := by
    intro x hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j, mem_univ _, hx⟩, (mem_inter.mp (sub I j hx)).2⟩
  have hg : I ⊆ g (f I) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj hlt
    have hle := card_le_card (ha j)
    have he : A I j = I ∩ R j := eq_of_subset_of_card_le (sub I j) (by
      have hlt' := lt_of_le_of_lt hle hlt
      have hle' : (I ∩ R j).card ≤ b j := by
        by_contra hh
        exact hlt'.ne ((sz I j).trans (min_eq_left (le_of_not_ge hh)))
      exact ((sz I j).trans (min_eq_right hle')).ge)
    have hx' : x ∈ A I j := he.symm ▸ mem_inter.mpr ⟨hx, hj⟩
    exact (mem_inter.mp (ha j hx')).1
  refine ⟨hf, hg, card_biUnion_le.trans (sum_le_sum fun j _ =>
    (sz I j).le.trans (min_le_left _ _)), ?_⟩
  intro j
  have hil : I ∩ R j ⊆ g (f I) ∩ R j := by
    intro x hx
    exact mem_inter.mpr ⟨hg (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  by_cases h : (f I ∩ R j).card < b j
  · have hr : g (f I) ∩ R j ⊆ I ∩ R j := by
      intro x hx
      obtain ⟨hxg, hxr⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hf ((mem_filter.mp hxg).2 j hxr h), hxr⟩
    rw [Subset.antisymm hr hil]
  · have hfi : f I ∩ R j ⊆ I ∩ R j := by
      intro x hx
      exact mem_inter.mpr ⟨hf (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    have hi := card_le_card hfi
    have hh := card_le_card hil
    have hb := (le_of_not_gt h).trans hi
    exact (min_eq_left (hb.trans hh)).trans (min_eq_left hb).symm
