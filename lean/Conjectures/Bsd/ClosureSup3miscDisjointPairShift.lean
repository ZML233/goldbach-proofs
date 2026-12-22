import Mathlib

theorem Conjectures.Bsd.ClosureSup3miscDisjointPairShift : (by classical exact ∀ {U : Type} [Finite U] (A B L R : Finset U), (∀ i, i ∈ A → i ∉ B) → (∀ i, i ∈ L → i ∉ R) → A.card = L.card → B.card = R.card → ∃ p : Equiv.Perm U, A.map p.toEmbedding = L ∧ B.map p.toEmbedding = R ∧ (∀ i, i ∉ A → i ∉ B → i ∉ L → i ∉ R → p i = i)) := by
  classical
  intro U _ A B L R ab lr al br
  let X := A ∪ B ∪ (L ∪ R)
  let C := X \ (A ∪ B)
  let D := X \ (L ∪ R)
  have eq : C.card = D.card := by
    unfold C D X
    rw [Finset.card_sdiff_of_subset Finset.subset_union_left,
      Finset.card_sdiff_of_subset Finset.subset_union_right,
      Finset.card_union_of_disjoint (show Disjoint A B from Finset.disjoint_left.mpr (fun i => ab _)),
      Finset.card_union_of_disjoint (show Disjoint L R from Finset.disjoint_left.mpr (fun i => lr _)),al,br]
  let a := Finset.equivOfCardEq al
  let b := Finset.equivOfCardEq br
  let c := Finset.equivOfCardEq eq
  let f : U → U := fun i => if h : i ∈ A then (a ⟨i,h⟩).val else
    if h : i ∈ B then (b ⟨i,h⟩).val else if h : i ∈ C then (c ⟨i,h⟩).val else i
  have fa (i : A) : f i = a i := by simp [f]
  have fb (i : B) : f i = b i := by
    have n : i.val ∉ A := fun h => ab _ h i.property
    simp [f,n]
  have fc (i : C) : f i = c i := by
    have h := (Finset.mem_sdiff.mp i.property).2
    simp only [Finset.mem_union,not_or] at h
    simp [f,h]
  have fixed (i) (hi : i ∉ X) : f i = i := by
    simp only [X,Finset.mem_union,not_or] at hi
    simp [f,C,X,hi]
  have sur : Function.Surjective f := by
    intro j
    by_cases jx : j ∈ X
    · by_cases ju : j ∈ L ∪ R
      · rcases Finset.mem_union.mp ju with jl|jr
        · obtain ⟨i,he⟩ := a.surjective ⟨j,jl⟩
          exact ⟨i,(fa i).trans (congrArg Subtype.val he)⟩
        · obtain ⟨i,he⟩ := b.surjective ⟨j,jr⟩
          exact ⟨i,(fb i).trans (congrArg Subtype.val he)⟩
      obtain ⟨i,he⟩ := c.surjective ⟨j,Finset.mem_sdiff.mpr ⟨jx,ju⟩⟩
      exact ⟨i,(fc i).trans (congrArg Subtype.val he)⟩
    exact ⟨j,fixed j jx⟩
  let p := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  refine ⟨p, Finset.eq_of_subset_of_card_le ?_ (by simp [al]),
    Finset.eq_of_subset_of_card_le ?_ (by simp [br]),?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    change f i ∈ L
    rw [show f i = _ from fa ⟨i,hi⟩]
    exact (a _).property
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    change f i ∈ R
    rw [show f i = _ from fb ⟨i,hi⟩]
    exact (b _).property
  · intro i na nb nl nr
    exact fixed i (by simp [X,na,nb,nl,nr])
