module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.GeometryPosition
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.ProperRecognition
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.GeometrySoleRecovery
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.GeometrySole
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.CutsAllExcess
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.CutsLeafyRecovery
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.BareSlope

section

public section


namespace DiameterSix
open Classical SimpleGraph Graph Assembly LevelsSteiner Geometry
noncomputable section
variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

theorem nonproper_signature_on_levels (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (hn : ¬AllLeafy s.graph)
    (hx : OrdinaryCSFEq s.graph t.graph) : s.signature = t.signature := by
  have he := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) hx).symm.trans hd
  have nz := (allLeafy_iff_bareCount_zero s hd).not.mp hn
  by_cases hs : BareAt s hd none
  · have ht := (centreBare_iff_of_csf s t hd he hx).mp hs
    have ex := Cuts.bareExcess_of_csf s t hd he hx hs ht
    exact Cuts.signature_bare_center_after_leafy s t hd he hx hs ht
      (Slope.leafyWings_of_bare_excess s t hd he hx hs ht ex)
  · by_cases one : bareCount s hd = 1
    · exact sole_leafy_signature s t hd he hx one hs
    · exact Cuts.signature_leafy_many s t hd hx hs (by omega)

end
end DiameterSix
end
end
