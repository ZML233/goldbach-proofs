import Mathlib

theorem Conjectures.Goldbach.Hpz33sSparse : (by
  classical
  exact
    ∀ (J I P : Finset ℕ) (A : ℕ → Finset ℕ) (e : ℕ → ℕ → ℕ) (b : ℕ → ℕ),
      let ok := fun c : ℕ → ℕ => ∀ p ∈ P, ∃ i ∈ I, i ∈ A p ∧ ∀ j ∈ J, e i j ≤ c j
      ok b → ∃ S : Finset ℕ, S ⊆ I ∧ S.card ≤ J.card ∧
        (∀ j ∈ J, S.sup (fun i => e i j) ≤ b j) ∧ ok (fun j => S.sup (fun i => e i j))) := by
  classical
  intro J I P A e b ok h
  let T := I.filter (fun i => ∀ j ∈ J, e i j ≤ b j)
  by_cases hn : T.Nonempty
  · have hh : ∀ j : ℕ, ∃ i ∈ T, ∀ t ∈ T, e t j ≤ e i j :=
      fun j => Finset.exists_max_image T (fun i => e i j) hn
    choose f hf hmax using hh
    refine ⟨J.image f,?_, Finset.card_image_le,?_,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp (hf j)).1
    · intro j hj
      apply Finset.sup_le
      intro i hi
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp (hf u)).2 j hj
    · intro p hp
      obtain ⟨i,hi,ha,he⟩ := h p hp
      refine ⟨i,hi,ha,?_⟩
      intro j hj
      exact (hmax j i (Finset.mem_filter.mpr ⟨hi,he⟩)).trans
        (Finset.le_sup (f := fun i => e i j) (Finset.mem_image_of_mem f hj))
  · refine ⟨∅,Finset.empty_subset _,by simp,by simp,?_⟩
    intro p hp
    obtain ⟨i,hi,_,he⟩ := h p hp
    exact (hn ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩).elim
