import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part26

/- WeaveRatio -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Weave
open Jet Multiset

lemma link_ratio {K : Type} [Field K] {a b c d e f : K} (ac : a≠c) (ec : e≠c)
    (nb : b≠0) (na : 1-a≠0) (mb : 1-b≠0) (nc : 1-c≠0)
    (nd : 1-d≠0) (ne : 1-e≠0) (nf : 1-f≠0)
    (ab : a*b=d*e) (bc : b*c=e*f)
    (s : (1-a)⁻¹*(1-b)⁻¹ + (1-c)⁻¹*(1-d)⁻¹ + (1-e)⁻¹*(1-f)⁻¹ =
      (1-b)⁻¹*(1-c)⁻¹ + (1-d)⁻¹*(1-e)⁻¹ + (1-f)⁻¹*(1-a)⁻¹) :
    (1-a)*(1-b)=(1-d)*(1-e) := by
  have z : (a-c)*(b-f)*((1-d)*(1-e))=(e-c)*(d-f)*((1-a)*(1-b)) := by
    field_simp at s
    linear_combination s
  have w : (a-c)*(b-f)*e=(e-c)*(d-f)*e := by
    linear_combination (e-c)*ab + (a-e)*bc
  have u : (a-c)*(b-f)*e≠0 := by
    have p : (a-c)*(b-f)*e=(a-c)*b*(e-c) := by linear_combination (a-c)*bc
    rw [p]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ac) nb) (sub_ne_zero.mpr ec)
  apply mul_left_cancel₀ u
  rw [w]
  linear_combination -(e*z) + ((1-d)*(1-e))*w

end Weave

end LeafSplit.Atlas.Gleam
end
