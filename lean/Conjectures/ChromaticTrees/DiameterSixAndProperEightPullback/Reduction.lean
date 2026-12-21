module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.ReductionBase
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.ProperRecognition
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.ProperReconstruction

section

public section

namespace DiameterSix
open SimpleGraph Assembly Graph
noncomputable section
universe u v


theorem diameterSix_of_bare_signature_recovery
    (recover : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
      (d : G.diam = 6) (e : H.diam = 6), ¬ AllLeafy G → ¬ AllLeafy H → OrdinaryCSFEq G H →
      centralSignature G g d = centralSignature H h e) : DiameterSixReconstruction.{u,v} := by
  classical
  intro V W _ _ G H g h d hX
  by_cases proper : AllLeafy G
  · exact ProperSpin.proper_against_arbitrary G H g h d proper hX
  · have bareH := (allLeafy_iff_of_diameterSix G g h d hX).not.mp proper
    have e := (diam_eq_of_ordinaryCSFEq g h hX).symm.trans d
    exact iso_of_centralSignature_eq G H g h d e (recover G H g h d e proper bareH hX)

end
end DiameterSix
end
end
