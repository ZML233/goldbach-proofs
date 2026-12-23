import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part19
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part21
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part24
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part55
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part58

/- FinalAssembly -/
namespace LeafSplit.Atlas
open Lens SimpleGraph

theorem finish_five {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Five}
    (v : Five.Pairing G H x y) : Nonempty (G ≃g H) := by
  have s : Chime.Band.ThinPair := by
    intro n G H x y t a b c d e f h
    exact Gleam.Special.reject t a b c d e f h
  exact assemble Panel.path Gleam.Fork.fixed Sun.star Chime.Band.slanted
    (Chime.Band.curved Panel.path Gleam.Fork.fixed s) v

end LeafSplit.Atlas
