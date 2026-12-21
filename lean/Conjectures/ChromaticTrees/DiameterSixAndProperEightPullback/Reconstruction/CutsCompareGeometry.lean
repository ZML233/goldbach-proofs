module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.CutsCompare
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.GeometryPosition

section

public section


namespace DiameterSix.Cuts
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings
open StarBlocks CoreStarCuts CoreTypesGraph Geometry LeafySource BareComparison
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

theorem hub_zero_iff (o : Site s) : hubLeaves s hd o = 0 ↔ BareAt s hd o := by
  rw [hubLeaves,countAt_eq_original]

abbrev geometricBareEquiv : {i : Wing s // BareAt s hd (some i)} ≃ BareRoot s hd :=
  Equiv.subtypeEquivRight fun i => by
    change BareAt s hd (some i) ↔ i ∉ positiveWings (hubLeaves s hd)
    rw [← hub_zero_iff]
    simp only [positiveWings, mem_filter, mem_univ, true_and]
    omega

end
end DiameterSix.Cuts
end
end
