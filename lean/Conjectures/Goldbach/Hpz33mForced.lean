import Mathlib

theorem Conjectures.Goldbach.Hpz33mForced : (by
  classical
  exact
    ∀ (L R W X Y : Finset ℕ), X ⊆ L → Y ⊆ R →
      let S := fun A B : Finset ℕ => (A ×ˢ B).image (fun z => z.1 + z.2)
      (W \ S L R).card + (∑ x ∈ L \ X, ((W ∩ S L R) \ S (L.erase x) R).card) ≤
        (W \ S X Y).card) := by
  classical
  intro L R W X Y hx hy S
  let bad := fun x => (W ∩ S L R) \ S (L.erase x) R
  have uniq (x y : ℕ) (hne : x ≠ y) : Disjoint (bad x) (bad y) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨⟨p,q⟩,hpq,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp a).2
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    have hpx : p = x := by
      by_contra h
      exact b (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h,hp⟩,hq⟩,eq⟩)
    exact (Finset.mem_sdiff.mp hw').2 (Finset.mem_image.mpr
      ⟨(p,q),Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨fun e => hne (hpx.symm.trans e),hp⟩,hq⟩,eq⟩)
  have hd : Disjoint (W \ S L R) ((L \ X).biUnion bad) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw h
    obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
  have sum : ((L \ X).biUnion bad).card = ∑ x ∈ L \ X, (bad x).card :=
    Finset.card_biUnion (fun x _ y _ h => uniq x y h)
  change _ + (∑ x ∈ L \ X, (bad x).card) ≤ _
  rw [← sum, ← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro w hw
  rcases Finset.mem_union.mp hw with h|h
  · obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp h
    refine Finset.mem_sdiff.mpr ⟨hw,?_⟩
    intro hxy
    obtain ⟨⟨p,q⟩,hpq,eq⟩ := Finset.mem_image.mp hxy
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    exact hn (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hx hp,hy hq⟩,eq⟩)
  · obtain ⟨x,hx',hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,hn⟩ := Finset.mem_sdiff.mp hw
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp a).1,?_⟩
    intro hxy
    obtain ⟨⟨p,q⟩,hpq,eq⟩ := Finset.mem_image.mp hxy
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    have hp0 : p ∈ X := hp
    have hne : p ≠ x := fun e => (Finset.mem_sdiff.mp hx').2 (e ▸ hp0)
    exact hn (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hne,hx hp⟩,hy hq⟩,eq⟩)
