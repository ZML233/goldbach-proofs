module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reduction
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.BareReconstruction
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.ShellCases

section

public section


namespace DiameterSix
open Classical SimpleGraph Graph Assembly LevelsSteiner Geometry
noncomputable section
universe u v

theorem nonproper_centralSignature_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (d : G.diam = 6) (e : H.diam = 6) (hn : ¬AllLeafy G) (hx : OrdinaryCSFEq G H) :
    centralSignature G g d = centralSignature H h e := by
  let i := levelsIso G g d
  let j := levelsIso H h e
  have bare := (allLeafy_iff_iso i).not.mpr hn
  exact nonproper_signature_on_levels _ _ (levels_diameter G g d) bare
    (fun n => (ordinaryCSFEq_of_iso i n).trans ((hx n).trans (ordinaryCSFEq_of_iso j n).symm))


theorem diameterSix_reconstruction : DiameterSixReconstruction.{u,v} :=
  diameterSix_of_bare_signature_recovery fun G H g h d e hn _ hx =>
    nonproper_centralSignature_eq G H g h d e hn hx


theorem diameterSix_against_arbitrary {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (d : G.diam = 6) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) :=
  diameterSix_reconstruction G H g h d hx

end
end DiameterSix
end
end
