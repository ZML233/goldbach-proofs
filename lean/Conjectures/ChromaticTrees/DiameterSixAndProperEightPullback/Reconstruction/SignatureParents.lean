module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.GeometryBase

section

public section


namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings Geometry Graph
noncomputable section

abbrev liftIso {V W L : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : L → W) :
    attachLeaves G (fun l => e.symm (p l)) ≃g attachLeaves H p where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl L)
  map_rel_iff' := by
    rintro (v|l) (w|m)
    · exact e.map_adj_iff
    · exact e.toEquiv.apply_eq_iff_eq_symm_apply
    · exact e.toEquiv.apply_eq_iff_eq_symm_apply
    · rfl

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)


abbrev parentInCore (l : OriginalLeaves s.graph) : Geometry.K s :=
  (coreIso s hd).symm (originalParent s.graph (levels_is_tree s).connected (card_gt_two s hd) l)

abbrev countAt (u : Geometry.K s) := CoreTypesGraph.leafCount (parentInCore s hd) u

abbrev BareIndex := {i : Wing s // countAt s hd (.inl (some i)) = 0}
abbrev LeafyIndex := {i : Wing s // ¬countAt s hd (.inl (some i)) = 0}

theorem countAt_eq_original (v : Geometry.K s) :
    countAt s hd v = CoreTypesGraph.leafCount (levelParent s hd) (coreEquiv s hd v) := by
  unfold countAt CoreTypesGraph.leafCount
  congr 1
  ext l
  simp only [mem_filter,mem_univ,true_and]
  exact (coreIso s hd).toEquiv.symm_apply_eq

theorem cluster_count_pos (c : Cluster s) : 0 < countAt s hd (.inr c) := by
  obtain ⟨v,hv,he⟩ := c.property
  let l : Leaf s c := ⟨v,hv,he⟩
  let orig : OriginalLeaves s.graph := ⟨v,eligible_originalLeaf s hv⟩
  have hpar : parentInCore s hd orig = .inr c := by
    apply (coreIso s hd).injective
    change (coreIso s hd) ((coreIso s hd).symm _) = _
    rw [RelIso.apply_symm_apply]
    apply Subtype.ext
    exact orig.property.unique orig.property.exists.choose_spec (leaf_at_cluster s c l)
  unfold countAt CoreTypesGraph.leafCount
  rw [card_pos]
  exact ⟨orig,by simp [hpar]⟩

end
end DiameterSix.LeafySource
end
end
