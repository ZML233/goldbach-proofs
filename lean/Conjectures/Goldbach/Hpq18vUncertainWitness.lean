import Mathlib

open Finset
set_option maxHeartbeats 900000 in
theorem Conjectures.Goldbach.Hpq18vUncertainWitness : (by
  classical
  exact
    ∀ (I : Finset ℕ) (D : ℕ → Finset ℕ),
      let d := fun H S : Finset ℕ => (S.card : ℤ) - ((S.biUnion D \ H).card : ℤ)
      let W := fun H => (I.powerset.filter (fun S => ∀ T ⊆ I, d H T ≤ d H S)).biUnion id
      let v := fun H => d H (W H)
      (∀ H, W H ⊆ I ∧ ∀ S ⊆ I, d H S ≤ v H) ∧
      (∀ H K, H ⊆ K → W H ⊆ W K) ∧
      ∀ H K, v H + v K ≤ v (H ∩ K) + v (H ∪ K)) := by

  classical
  intro I D d W v
  let B := fun H S : Finset ℕ => S.biUnion D \ H
  have lattice (H K S T : Finset ℕ) :
      d H S + d K T ≤ d (H ∩ K) (S ∩ T) + d (H ∪ K) (S ∪ T) := by
    have hu : B (H ∩ K) (S ∩ T) ∪ B (H ∪ K) (S ∪ T) ⊆ B H S ∪ B K T := by
      intro z hz
      rcases mem_union.mp hz with a|a
      · obtain ⟨h,g⟩ := mem_sdiff.mp a
        obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
        by_cases h' : z ∈ H
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,he⟩,
            fun h'' => g (mem_inter.mpr ⟨h',h''⟩)⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,he⟩,h'⟩)
      · obtain ⟨h,g⟩ := mem_sdiff.mp a
        obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
        rcases mem_union.mp hi with hi|hi
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,he⟩,
            fun h' => g (mem_union_left _ h')⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,he⟩,
            fun h' => g (mem_union_right _ h')⟩)
    have hi : B (H ∩ K) (S ∩ T) ∩ B (H ∪ K) (S ∪ T) ⊆ B H S ∩ B K T := by
      intro z hz
      obtain ⟨a,b⟩ := mem_inter.mp hz
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp (mem_sdiff.mp a).1
      have g := (mem_sdiff.mp b).2
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,he⟩,
        fun h' => g (mem_union_left _ h')⟩, mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,he⟩,
        fun h' => g (mem_union_right _ h')⟩⟩
    have e := Nat.add_le_add (card_le_card hu) (card_le_card hi)
    rw [card_union_add_card_inter,card_union_add_card_inter] at e
    have f := card_union_add_card_inter S T
    unfold B at e
    unfold d
    omega
  let P := fun H => I.powerset.filter (fun S => ∀ T ⊆ I, d H T ≤ d H S)
  have biggest (H : Finset ℕ) : W H ∈ P H := by
    obtain ⟨Z,hz,ez⟩ := I.powerset.exists_max_image (d H) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    have pz : Z ∈ P H := mem_filter.mpr ⟨hz, fun t ht => ez t (mem_powerset.mpr ht)⟩
    obtain ⟨T,ht,et⟩ := (P H).exists_max_image card ⟨Z,pz⟩
    have subT := mem_powerset.mp (mem_filter.mp ht).1
    have eq : W H = T := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨S,hs,hx⟩ := mem_biUnion.mp hx
        have subS := mem_powerset.mp (mem_filter.mp hs).1
        have l := lattice H H S T
        rw [inter_self,union_self] at l
        have a := (mem_filter.mp hs).2 (S ∩ T) (inter_subset_left.trans subS)
        have p : S ∪ T ∈ P H := by
          refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset subS subT),?_⟩
          exact fun z h => ((mem_filter.mp ht).2 z h).trans (by omega)
        have he : T = S ∪ T := eq_of_subset_of_card_le subset_union_right (et _ p)
        rw [he]
        exact mem_union_left _ hx
      · exact fun x hx => mem_biUnion.mpr ⟨T,ht,hx⟩
    rw [eq]
    exact ht
  have sub (H) := mem_powerset.mp (mem_filter.mp (biggest H)).1
  have mx (H) := (mem_filter.mp (biggest H)).2
  refine ⟨fun H => ⟨sub H,mx H⟩,?_,?_⟩
  · intro H K s
    have l := lattice H K (W H) (W K)
    rw [inter_eq_left.mpr s,union_eq_right.mpr s] at l
    have a := mx H (W H ∩ W K) (inter_subset_left.trans (sub H))
    have p : W H ∪ W K ∈ P K := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (sub H) (sub K)),?_⟩
      exact fun t ht => (mx K t ht).trans (by omega)
    exact fun x hx => mem_biUnion.mpr ⟨_,p,mem_union_left _ hx⟩
  · intro H K
    exact (lattice H K (W H) (W K)).trans (add_le_add
      (mx _ _ (inter_subset_left.trans (sub H))) (mx _ _ (union_subset (sub H) (sub K))))
