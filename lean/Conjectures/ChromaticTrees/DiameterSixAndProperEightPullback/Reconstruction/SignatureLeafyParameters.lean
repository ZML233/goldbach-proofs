module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SignatureLeafFibres
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SignatureLeafyRows

section

public section


namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings Geometry BareComparison
open Graph ThreeSpin
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

theorem wing_orders (k : BareIndex s hd ⊕ LeafyIndex s hd) :
    terminalPool (clusterParent s hd) (order s hd) (.inr k) =
      (wingPool s (wing s (k.elim Subtype.val Subtype.val)).val).map (·+2) := by
  rw [site_orders]
  change (sitePool s _).map _ = _
  have e : (Fintype.equivFin (DeepWing s)) (wing s (k.elim Subtype.val Subtype.val)) =
      k.elim Subtype.val Subtype.val := wingIndex_wing s _
  rw [←sitePool_eq_wingPool s, e]
  cases k <;> rfl

theorem bare_parent_pools :
    univ.val.map (fun i : BareIndex s hd =>
      terminalPool (clusterParent s hd) (order s hd) (.inr (.inl i))) =
      (bareWingPools s).map (fun H => H.map (·+2)) := by
  simp only [wing_orders,bareWingPools,Multiset.map_map,Function.comp_def,Sum.elim_inl]
  have eq := bag_reindex (bareEquiv s hd) (fun a : BareWing s => (wingPool s a.val.val).map (·+2))
  simp only [wingPool, Multiset.map_map, Function.comp_def, bareEquiv] at eq
  convert! eq using 1 <;> congr 3

theorem leafy_parent_parameters :
    univ.val.map (fun j : LeafyIndex s hd =>
      (weight s hd j,terminalPool (clusterParent s hd) (order s hd) (.inr (.inr j)))) =
      (leafyWings s).map (fun w => (w.directLeaves + 1,w.clusters.map (·+2))) := by
  simp only [weight,wing_leafCount,wing_orders,leafyWings,Multiset.map_map,Function.comp_def,Sum.elim_inr]
  have eq := bag_reindex (leafyEquiv s hd) (fun a : LeafyWing s =>
    (Fintype.card (WingLeaf s a.val.val)+1,(wingPool s a.val.val).map (·+2)))
  simp only [wingPool, Multiset.map_map, Function.comp_def, leafyEquiv] at eq
  convert! eq using 1 <;> congr 3

theorem bare_orders_from_pools (hc : 0 < countAt s hd (.inl none)) :
    (actualModel s hd hc).bare = (bareWingPools s).map (fun H => H.map (·+2)) :=
  bare_parent_pools s hd

theorem leafy_orders_from_parameters (hc : 0 < countAt s hd (.inl none)) :
    (actualModel s hd hc).leafy =
      (leafyWings s).map (fun w => (w.directLeaves + 1,w.clusters.map (·+2))) :=
  leafy_parent_parameters s hd

end
end DiameterSix.LeafySource
end
end
