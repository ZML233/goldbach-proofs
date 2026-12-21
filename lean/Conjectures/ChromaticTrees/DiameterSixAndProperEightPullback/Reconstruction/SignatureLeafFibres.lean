module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SignatureMixed
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SignatureParents

section

public section


namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings Geometry BareComparison
open Graph
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

private def centerLeafEquiv : CenterLeaf s ≃
    {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inl none)} := by
  let f (a : CenterLeaf s) := (⟨⟨V₁ a.val,(leaf_first s a.val).mpr a.property⟩, by
    apply Subtype.ext
    exact ((leaf_first s a.val).mpr a.property).unique
      ((leaf_first s a.val).mpr a.property).exists.choose_spec (Or.inl rfl)⟩ :
    {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inl none)})
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b e
    exact Subtype.ext (Sum.inl.inj (Sum.inr.inj (congrArg (fun z => z.val.val) e)))
  · rintro ⟨l,hl⟩
    have h := l.property.exists.choose_spec
    change s.graph.Adj l.val (levelParent s hd l).val at h
    rw [hl] at h
    obtain ⟨a,ha⟩ := (adj_root s l.val).mp h.symm
    refine ⟨⟨a,(leaf_first s a).mp (ha ▸ l.property)⟩,Subtype.ext (Subtype.ext ha.symm)⟩

private def wingLeafEquiv (i : Wing s) : WingLeaf s (wing s i).val ≃
    {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inl (some i))} := by
  let f (b : WingLeaf s (wing s i).val) := (⟨⟨V₂ b.val,(leaf_second s b.val).mpr b.property.2⟩,by
    apply Subtype.ext
    apply ((leaf_second s b.val).mpr b.property.2).unique
      ((leaf_second s b.val).mpr b.property.2).exists.choose_spec
    exact ((adj_first s _ _).mpr (.inr ⟨b.val,b.property.1,rfl⟩)).symm⟩ :
    {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inl (some i))})
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro b c e
    exact Subtype.ext (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg (fun z => z.val.val) e))))
  · rintro ⟨l,hl⟩
    have h := l.property.exists.choose_spec
    change s.graph.Adj l.val (levelParent s hd l).val at h
    rw [hl] at h
    obtain hroot | ⟨b,hb,hv⟩ := (adj_first s _ l.val).mp h.symm
    · exact False.elim (root_not_leaf s hd (hroot ▸ l.property))
    · refine ⟨⟨b,hb,(leaf_second s b).mp (hv ▸ l.property)⟩,Subtype.ext (Subtype.ext hv.symm)⟩

theorem center_leafCount : countAt s hd (.inl none) = Fintype.card (CenterLeaf s) := by
  rw [countAt_eq_original,Fintype.card_congr (centerLeafEquiv s hd),Fintype.card_subtype,
    CoreTypesGraph.leafCount]
  apply congrArg Finset.card
  ext l
  simp

theorem wing_leafCount (i : Wing s) :
    countAt s hd (.inl (some i)) = Fintype.card (WingLeaf s (wing s i).val) := by
  rw [countAt_eq_original,Fintype.card_congr (wingLeafEquiv s hd i),Fintype.card_subtype,
    CoreTypesGraph.leafCount]
  apply congrArg Finset.card
  ext l
  simp

abbrev bareEquiv : BareIndex s hd ≃ BareWing s :=
  (Fintype.equivFin (DeepWing s)).symm.subtypeEquiv (fun i => by
    rw [wing_leafCount s hd i]
    change _ = 0 ↔ ¬0 < Fintype.card (WingLeaf s (wing s i).val)
    omega)

abbrev leafyEquiv : LeafyIndex s hd ≃ LeafyWing s :=
  (Fintype.equivFin (DeepWing s)).symm.subtypeEquiv (fun i => by
    rw [wing_leafCount s hd i]; exact Nat.pos_iff_ne_zero.symm)

end
end DiameterSix.LeafySource
end
end
