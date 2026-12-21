module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SignatureParents
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.ThreeSource

section

public section


namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings Geometry
open Graph ThreeSpin
noncomputable section

abbrev optionSite (I : Type*) : Unit ⊕ I ≃ Option I where
  toFun := Sum.elim (fun _ => none) some
  invFun := Option.elim' (.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩|i) <;> rfl
  right_inv := by rintro (_|i) <;> rfl

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)


abbrev wingIndexEquiv : BareIndex s hd ⊕ LeafyIndex s hd ≃ Wing s :=
  Equiv.sumCompl _

abbrev siteEquiv : Unit ⊕ (BareIndex s hd ⊕ LeafyIndex s hd) ≃ Site s :=
  (Equiv.sumCongr (Equiv.refl _) (wingIndexEquiv s hd)).trans (optionSite (Wing s))

abbrev trunkIso : centralStar (BareIndex s hd ⊕ LeafyIndex s hd) ≃g Cuts.trunk (Wing s) where
  toEquiv := siteEquiv s hd
  map_rel_iff' := by
    rintro (⟨⟩|i) (⟨⟩|j) <;>
      simp [siteEquiv,optionSite,Cuts.trunk,centralStar,attachLeaves]

abbrev clusterParent (c : Cluster s) : Unit ⊕ (BareIndex s hd ⊕ LeafyIndex s hd) :=
  (siteEquiv s hd).symm (site s c)

abbrev numberedCore :
    attachLeaves (centralStar (BareIndex s hd ⊕ LeafyIndex s hd)) (clusterParent s hd) ≃g
      Cuts.core (site s) :=
  liftIso (trunkIso s hd) (site s)


abbrev leafParent (l : OriginalLeaves s.graph) :
    ThreeSpin.CoreVertices (BareIndex s hd) (LeafyIndex s hd) (Cluster s) :=
  (numberedCore s hd).symm (parentInCore s hd l)


abbrev presentedIso :
    presentedTree (clusterParent s hd) (leafParent s hd) ≃g s.graph :=
  (liftIso (numberedCore s hd) (parentInCore s hd)).trans
    ((liftIso (coreIso s hd)
      (originalParent s.graph (levels_is_tree s).connected (card_gt_two s hd))).trans
      (pruningIso s.graph (levels_is_tree s).connected (card_gt_two s hd)))

theorem count_leafParent (v : ThreeSpin.CoreVertices (BareIndex s hd) (LeafyIndex s hd) (Cluster s)) :
    ThreeSpin.leafCount (leafParent s hd) v = countAt s hd (numberedCore s hd v) := by
  unfold countAt CoreTypesGraph.leafCount ThreeSpin.leafCount leafParent
  congr 1
  ext l
  simp only [mem_filter,mem_univ,true_and]
  exact (numberedCore s hd).toEquiv.symm_apply_eq

theorem center_count : ThreeSpin.leafCount (leafParent s hd) (.inl (.inl ())) =
    countAt s hd (.inl none) := count_leafParent s hd _

theorem bare_count (i : BareIndex s hd) :
    ThreeSpin.leafCount (leafParent s hd) (.inl (.inr (.inl i))) = 0 := by
  rw [count_leafParent]
  exact i.property

theorem leafy_count (j : LeafyIndex s hd) :
    ThreeSpin.leafCount (leafParent s hd) (.inl (.inr (.inr j))) =
      countAt s hd (.inl (some j.val)) := count_leafParent s hd _

theorem cluster_count (c : Cluster s) :
    ThreeSpin.leafCount (leafParent s hd) (.inr c) = countAt s hd (.inr c) :=
  count_leafParent s hd _


end
end DiameterSix.LeafySource
end
end
