import Mathlib

theorem Conjectures.Goldbach.Hpz35sAssign : (by
  classical
  exact
    ∀ (G : Finset (Finset ℕ)) (I : Finset ℕ) (C : ℕ → Finset ℕ),
      (∀ X ∈ G, ∃ i ∈ I, C i ⊆ X) →
      G.card = ∑ i ∈ I, (G.filter (fun X : Finset ℕ =>
        C i ⊆ X ∧ ∀ j ∈ I, j < i → (C j \ X).Nonempty)).card) := by
  classical
  intro G I C hcover
  let T : ℕ → Finset (Finset ℕ) := fun i => G.filter (fun X =>
    C i ⊆ X ∧ ∀ j ∈ I, j < i → (C j \ X).Nonempty)
  change G.card = ∑ i ∈ I, (T i).card
  have hT_disj (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (hij : i ≠ j) :
      Disjoint (T i) (T j) := by
    rw [Finset.disjoint_left]
    intro X hXi hXj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hCisub : C i ⊆ X := (Finset.mem_filter.mp hXi).2.1
      have hCjnot : ∀ k ∈ I, k < j → (C k \ X).Nonempty :=
        (Finset.mem_filter.mp hXj).2.2
      rcases hCjnot i hi hlt with ⟨x, hx⟩
      have hx' := Finset.mem_sdiff.mp hx
      exact hx'.2 (hCisub hx'.1)
    · have hCjsub : C j ⊆ X := (Finset.mem_filter.mp hXj).2.1
      have hCinot : ∀ k ∈ I, k < i → (C k \ X).Nonempty :=
        (Finset.mem_filter.mp hXi).2.2
      rcases hCinot j hj hgt with ⟨x, hx⟩
      have hx' := Finset.mem_sdiff.mp hx
      exact hx'.2 (hCjsub hx'.1)
  have hpair : (I : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hij
    exact hT_disj i hi j hj hij
  have hT_union : I.biUnion T = G := by
    apply Finset.Subset.antisymm
    · intro X hX
      rcases Finset.mem_biUnion.mp hX with ⟨i, hi, hXT⟩
      exact (Finset.mem_filter.mp hXT).1
    · intro X hX
      have hSne : (I.filter (fun i => C i ⊆ X)).Nonempty := by
        rcases hcover X hX with ⟨i, hi, hsub⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hsub⟩⟩
      let i0 : ℕ := (I.filter (fun i => C i ⊆ X)).min' hSne
      have hi0_mem : i0 ∈ I.filter (fun i => C i ⊆ X) :=
        Finset.min'_mem _ hSne
      have hi0I : i0 ∈ I := (Finset.mem_filter.mp hi0_mem).1
      have hC0sub : C i0 ⊆ X := (Finset.mem_filter.mp hi0_mem).2
      have hX_T : X ∈ T i0 := by
        refine Finset.mem_filter.mpr ⟨hX, hC0sub, ?_⟩
        intro j hj hji0
        have hnot_sub : ¬ C j ⊆ X := by
          intro hsub
          have hjS : j ∈ I.filter (fun i => C i ⊆ X) :=
            Finset.mem_filter.mpr ⟨hj, hsub⟩
          have hle : i0 ≤ j := Finset.min'_le _ j hjS
          omega
        have hex : ∃ x, x ∈ C j ∧ x ∉ X := by
          by_contra hno
          push_neg at hno
          exact hnot_sub (fun x hx => hno x hx)
        rcases hex with ⟨x, hx, hxX⟩
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxX⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i0, hi0I, hX_T⟩
  rw [← hT_union]
  exact Finset.card_biUnion (s := I) (t := T) hpair
