import Mathlib

theorem Conjectures.Goldbach.Hpz32mMerge : (by
  classical
  exact
    ∀ (T : Finset ℕ) (F G : Finset (Finset ℕ)),
      (∀ P ∈ F ∪ G, P ⊆ T) →
      let low := fun A : Finset (Finset ℕ) =>
        A.filter (fun X : Finset ℕ => ∀ Y ∈ A, Y ⊆ X → X = Y)
      let b := fun A : Finset (Finset ℕ) =>
        low (T.powerset.filter (fun X : Finset ℕ => ∀ P ∈ A, (X ∩ P).Nonempty))
      b (F ∪ G) = low (((b F) ×ˢ (b G)).image (fun z => z.1 ∪ z.2))) := by
  classical
  intro T F G _ low b
  let hit := fun (A : Finset (Finset ℕ)) (X : Finset ℕ) =>
    X ⊆ T ∧ ∀ P ∈ A, (X ∩ P).Nonempty
  have mem (A : Finset (Finset ℕ)) (X : Finset ℕ) :
      X ∈ b A ↔ hit A X ∧ ∀ Y, hit A Y → Y ⊆ X → X = Y := by
    simp only [b, low, hit, Finset.mem_filter, Finset.mem_powerset]
  have sub (A : Finset (Finset ℕ)) (X : Finset ℕ) (hx : hit A X) :
      ∃ Y ∈ b A, Y ⊆ X := by
    let W := X.powerset.filter (fun Z => hit A Z)
    have hw : W.Nonempty :=
      ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hx⟩⟩
    obtain ⟨Y,hY,hmin⟩ := Finset.exists_min_image W Finset.card hw
    obtain ⟨hy,hh⟩ := Finset.mem_filter.mp hY
    have ys := Finset.mem_powerset.mp hy
    refine ⟨Y,(mem A Y).mpr ⟨hh,?_⟩,ys⟩
    intro Z hz hzy
    exact (Finset.eq_of_subset_of_card_le hzy (hmin Z
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hzy.trans ys),hz⟩))).symm
  let C := ((b F) ×ˢ (b G)).image (fun z => z.1 ∪ z.2)
  have hc (X : Finset ℕ) (hx : X ∈ C) : hit (F ∪ G) X := by
    obtain ⟨⟨U,V⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    have a := ((mem F U).mp hu).1
    have c := ((mem G V).mp hv).1
    change hit (F ∪ G) (U ∪ V)
    refine ⟨Finset.union_subset a.1 c.1,?_⟩
    intro P hp
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨x,hx⟩ := a.2 P h
      obtain ⟨u,p⟩ := Finset.mem_inter.mp hx
      exact ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl u),p⟩⟩
    · obtain ⟨x,hx⟩ := c.2 P h
      obtain ⟨v,p⟩ := Finset.mem_inter.mp hx
      exact ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr v),p⟩⟩
  have hs (X : Finset ℕ) (hx : hit (F ∪ G) X) : ∃ Y ∈ C, Y ⊆ X := by
    obtain ⟨U,hu,su⟩ := sub F X ⟨hx.1,fun P h => hx.2 P (Finset.mem_union.mpr (Or.inl h))⟩
    obtain ⟨V,hv,sv⟩ := sub G X ⟨hx.1,fun P h => hx.2 P (Finset.mem_union.mpr (Or.inr h))⟩
    refine ⟨U ∪ V,?_, Finset.union_subset su sv⟩
    exact Finset.mem_image.mpr ⟨(U,V),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩
  change b (F ∪ G) = low C
  ext X
  rw [mem]
  change _ ↔ X ∈ C.filter _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx,hm⟩
    obtain ⟨Y,hY,hsu⟩ := hs X hx
    exact ⟨(hm Y (hc Y hY) hsu).symm ▸ hY,fun Z hz => hm Z (hc Z hz)⟩
  · rintro ⟨hx,hm⟩
    refine ⟨hc X hx,?_⟩
    intro Y hy sy
    obtain ⟨Z,hz,sz⟩ := hs Y hy
    exact Finset.Subset.antisymm (by rw [hm Z hz (sz.trans sy)]; exact sz) sy
