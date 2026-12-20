import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz35vSplit : (by
  classical
  exact
    ∀ (I D Z : Finset ℕ) (A : ℕ → Finset ℕ), Disjoint D Z →
      let bad := fun (J X : Finset ℕ) => ∀ i ∈ J, ¬ X ⊆ A i
      let low := fun (J X : Finset ℕ) => bad J X ∧
        ∀ Y : Finset ℕ, Y ⊆ X → bad J Y → X = Y
      (low I (D ∪ Z) ↔ low (I.filter fun i => Z ⊆ A i) D ∧
        low (I.filter fun i => D ⊆ A i) Z)) := by
  intro I D Z A hd bad low
  have left (X Y : Finset ℕ) :
      bad (I.filter fun i => Y ⊆ A i) X ↔ bad I (X ∪ Y) := by
    simp only [bad,mem_filter,union_subset_iff]
    grind
  have half (X Y : Finset ℕ) (h : Disjoint X Y) (hl : low I (X ∪ Y)) :
      low (I.filter fun i => Y ⊆ A i) X := by
    refine ⟨(left X Y).mpr hl.1, ?_⟩
    intro E he hb
    have hu := hl.2 (E ∪ Y) (union_subset_union he Subset.rfl) ((left E Y).mp hb)
    refine Subset.antisymm ?_ he
    intro x hx
    have hx' : x ∈ E ∪ Y := hu ▸ (mem_union_left Y hx)
    exact (mem_union.mp hx').resolve_right (disjoint_left.mp h hx)
  constructor
  · intro h
    exact ⟨half D Z hd h,half Z D hd.symm (by rwa [union_comm])⟩
  · rintro ⟨hD,hZ⟩
    refine ⟨(left D Z).mp hD.1,?_⟩
    intro Y hy hb
    have part (X W : Finset ℕ) (hx : Y ⊆ X ∪ W)
        (hl : low (I.filter fun i => W ⊆ A i) X) : X ⊆ Y := by
      have he := hl.2 (Y ∩ X) inter_subset_right ((left _ _).mpr (by
        intro i hi hsub
        apply hb i hi
        intro y h
        rcases mem_union.mp (hx h) with hm | hm
        · exact hsub (mem_union_left _ (mem_inter.mpr ⟨h,hm⟩))
        · exact hsub (mem_union_right _ hm)))
      exact he.symm ▸ (show Y ∩ X ⊆ Y from inter_subset_left)
    exact Subset.antisymm (union_subset (part D Z hy hD) (part Z D (by rwa [union_comm]) hZ)) hy
