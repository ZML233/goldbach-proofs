import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part32

/- Trial -/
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

lemma lift_samples (m : TwigTree.good L) : Jet.lift (samples L) = trial L := by
  induction L using Multiset.induction_on with
  | empty => simp [samples,trial,road]
  | cons j L ih =>
    have b := ih (fun i z => m i (Multiset.mem_cons_of_mem z))
    rw [samples,Multiset.map_cons,Multiset.prod_cons,map_mul,sample_single (m j (by simp))]
    simp only [trial,road,samples,Multiset.map_cons,Multiset.prod_cons] at b ⊢
    rw [b]

lemma lift_weighted (m : TwigTree.good L) :
    Jet.lift (C (speed L) * samples L) = massTrial L :=
  by rw [map_mul,lift_samples m]; rfl
end Dial


end Atlas
end LeafSplit
end
