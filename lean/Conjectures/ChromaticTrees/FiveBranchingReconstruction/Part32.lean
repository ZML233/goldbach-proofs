import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part31

/- TrialArm -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Dial

variable {L M A₁ A₂ B₁ B₂ : Block} {j d : ℕ}


open Coin

lemma sample_single (m : 0 < j) :
    Jet.lift (1+C (-rho j)*X) = arm Gleam.Probe.V (Gleam.Probe.near 1) j := by
  rw [map_add,map_one,map_mul]
  change 1 + Jet.dot (-rho j)*pin FieldU = (1-(Jet.dot 1 + pin FieldU)*Jet.dot U^j)/(1-Jet.dot U^j)
  have r : 1-Jet.dot U^j ≠ 0 := dot_free pin_free _ m
  simp only [rho,map_neg,map_mul,map_inv₀,map_sub,map_one,map_pow]
  exact trial_fraction (Jet.dot U ^ j) (pin FieldU) r

end Dial


end Atlas
end LeafSplit
end
