import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part17

/- TrialSpeed -/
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

lemma speed_unique (m : TwigTree.good L) (n : TwigTree.good M)
    (e : speed L = speed M) : L = M := by
  by_contra h
  obtain ⟨j,p⟩ := first_of_ne h
  have a := (derivative_tip n).mul (base_tip n).unit_inv
  change Tip (base M * speed M * (base M)⁻¹) 0 _ at a
  rw [mul_right_comm,mul_inv_cancel₀ (base_ne n),one_mul,zero_mul] at a
  have b := (base_delta m n p.prev).mul a
  rw [mul_zero,sub_mul,← e] at b
  rw [e] at b
  have z := velocity.delta m n p.prev
  change Tip (base L*speed L - base M*speed M) _ _ at z
  rw [e] at z
  exact p.coef (z.unique b)

end Dial


end Atlas
end LeafSplit
end
